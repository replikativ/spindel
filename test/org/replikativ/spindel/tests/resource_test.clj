(ns org.replikativ.spindel.tests.resource-test
  "Resources (T15, T17, T18): offload and timers, and their join on cancel."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await offload sleep]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv])
  (:import [java.util.concurrent CompletableFuture CountDownLatch TimeUnit]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- census [w]
  (let [fr (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r rw/TYPE)) (vals (aget ^objects w rw/W-REG)))))]
    {:runs (get fr rw/T-RUN 0) :res (get fr rw/T-RES 0) :edges (get fr rw/T-EDGE 0)}))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 500) false :else (do (Thread/sleep 5) (recur (inc n))))))

(deftest offload-returns
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (inc (offload #(+ 1 2))))]
         (is (= 4 (core/value t 5000 ::timeout)))
         (is (wait-until #(zero? (:res (census w)))))
         (is (zero? (:runs (census w)))))))))

(deftest offload-error-propagates
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (offload #(throw (ex-info "boom" {:x 1}))))]
         (is (= {:x 1} (try (core/value t 5000 ::timeout) (catch Exception e (ex-data e))))))))))

(deftest sleep-and-continue
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (sleep 20) :woke)]
         (is (= :woke (core/value t 5000 ::timeout))))))))

(deftest cancel-waits-for-the-offload-to-join
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [started (promise)
             release (CompletableFuture.)
             t (task (offload #(do (deliver started true)
                                   (.join (.orTimeout release 15 TimeUnit/SECONDS)))))]
         (try
           (is (true? (deref started 5000 false)) "the worker entered before cancellation")
           (core/cancel-task! t)
           (is (core/cancelled? (try (core/value t 1000 ::timeout) (catch Exception e e))))
           (is (= 1 (:runs (census w))) "the run stays in cleanup until the resource joins")
           (finally (.complete release :late)))
         (is (true? (core/await-joined t 5000 ::timeout)) "then it retires")
         (is (zero? (:res (census w)))))))))

(deftest cancel-interrupts-blocking-offload
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [started (promise)
             interrupted (promise)
             gate (CountDownLatch. 1)
             t (task (offload #(do (deliver started true)
                                   (try (.await gate 15 TimeUnit/SECONDS)
                                        (catch InterruptedException _
                                          (deliver interrupted true))))))]
         (try
           (is (true? (deref started 5000 false)) "the worker entered before cancellation")
           (core/cancel-task! t)
           (is (true? (deref interrupted 5000 false)) "cancellation interrupted the worker")
           (finally (.countDown gate)))
         (is (true? (core/await-joined t 5000 ::timeout)) "the interrupted function returned and joined"))))))

(deftest cancel-between-start-claim-and-thread-publication-interrupts
  ;; the controller publishes the worker thread atomically with its start
  ;; claim: a cancellation that lands right after the claim still
  ;; interrupts the function. Fault injection: the worker pauses where the
  ;; earlier controller published the thread (a vreset! of the worker).
  (let [pool (java.util.concurrent.Executors/newSingleThreadExecutor)
        worker (let [p (promise)] (.execute pool #(deliver p (Thread/currentThread))) (deref p 2000 nil))
        in-gap (promise) leave-gap (promise)
        real vreset!
        started (promise) outcome (promise)
        w (core/world)]
    (try
      (with-redefs [vreset! (fn [vol v]
                              (when (and (identical? (Thread/currentThread) worker) (identical? v worker))
                                (deliver in-gap true)
                                (deref leave-gap 2000 nil))
                              (real vol v))]
        (binding [core/*world* w]
          (let [t (task (offload (fn [] (deliver started true)
                                   (deliver outcome (try (Thread/sleep 5000) :not-interrupted
                                                         (catch InterruptedException _ :interrupted))))
                                 {:pool pool}))]
            (loop [n 0] (when-not (or (realized? in-gap) (realized? started) (> n 2000)) (Thread/sleep 1) (recur (inc n))))
            (core/cancel-task! t)
            (deliver leave-gap true)
            (is (= :interrupted (deref outcome 8000 ::timeout)))
            (is (true? (core/await-joined t 5000 ::timeout))))))
      (finally (.shutdownNow pool)))))

(deftest an-interrupt-never-reaches-the-pools-next-job
  ;; cancellation that read the worker thread interrupts it before the
  ;; worker retires; the worker clears the status, so the pool's next job on
  ;; that thread starts clean. Fault injection: the worker thread's
  ;; interrupt() pauses after cancellation read the thread.
  (let [pause? (atom true)
        in-interrupt (promise) release-interrupt (promise)
        factory (reify java.util.concurrent.ThreadFactory
                  (newThread [_ r]
                    (doto (proxy [Thread] [^Runnable r]
                            (interrupt []
                              (when (compare-and-set! pause? true false)
                                (deliver in-interrupt true)
                                (deref release-interrupt 2000 nil))
                              (proxy-super interrupt)))
                      (.setDaemon true))))
        pool (java.util.concurrent.Executors/newSingleThreadExecutor factory)
        w (core/world)
        started (promise) f-go (promise)
        next-started (promise) next-go (promise) next-interrupted (promise)]
    (try
      (binding [core/*world* w]
        (let [t (task (offload (fn [] (deliver started true) (deref f-go 2000 nil) :done) {:pool pool}))]
          (is (true? (deref started 2000 false)))
          (let [canceller (future (core/cancel-task! t))]
            (is (true? (deref in-interrupt 2000 false)) "cancellation read the worker thread")
            (deliver f-go true)                   ; the function returns on its own
            (.execute pool (fn [] (deliver next-started true)
                             (deliver next-interrupted
                                      (try (deref next-go) false
                                           (catch InterruptedException _ true)))))
            ;; the earlier controller let the next job start here
            (deref next-started 300 nil)
            (deliver release-interrupt true)
            (deref canceller 2000 nil)
            (deliver next-go true)
            (is (false? (deref next-interrupted 2000 ::timeout)) "the next job is not interrupted")
            (is (true? (core/await-joined t 5000 ::timeout))))))
      (finally (.shutdownNow pool)))))

(deftest retirement-keeps-an-interrupt-the-controller-did-not-send
  ;; a direct executor runs an uncancelled offload on an interrupted caller:
  ;; the caller's own interrupt survives the offload's retirement
  (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))
        w (core/world)]
    (binding [core/*world* w]
      (let [caller (Thread/currentThread)]
        (try
          (.interrupt caller)
          (let [t (task (offload (fn [] :ran) {:pool inline}))]
            (is (.isInterrupted caller) "still interrupted after the offload retired")
            (Thread/interrupted)
            (is (= :ran (core/value t 2000 ::timeout))))
          (finally (Thread/interrupted)))))))

(deftest an-inline-offload-does-not-strand-queued-ingress
  ;; budget boundary: the task queues an item of its own world, then offloads
  ;; onto a direct executor. The next drain is scheduled before the offload
  ;; starts on (and blocks) the thread that left the gate.
  (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))
        w (core/world {:budget 1})
        go (promise)]
    (binding [core/*world* w]
      (let [t (task (core/send-world! w #(deliver go :ran))
                    (offload (fn [] (deref go 2000 :stranded)) {:pool inline}))]
        (is (= :ran (core/value t 5000 ::timeout)))))))

(deftest offload-runs-outside-the-gate-on-an-inline-executor
  ;; §4.3: offload runs outside every world. An executor that runs it in the
  ;; caller (as :pool, or as the world's executor) is submitted after the
  ;; gate, as await-op's start.
  (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))]
    (doseq [[label w opts] [[:pool (core/world) {:pool inline}]
                            [:world-executor (core/world {:executor inline}) {}]]]
      (testing (name label)
        (let [held (promise)]
          (binding [core/*world* w]
            (is (= :ok (core/value (task (offload (fn [] (deliver held (.isHeldByCurrentThread
                                                                        ^java.util.concurrent.locks.ReentrantLock
                                                                        (aget ^objects w rw/W-LOCK)))
                                                    :ok)
                                                  opts))
                                   2000 ::timeout)))
            (is (false? (deref held 1000 ::timeout)) "f ran without the world's gate")))))))

(deftest cancel-unschedules-a-timer
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [t (task (sleep 60000) :never)]
         (core/cancel-task! t)
         (is (zero? (:runs (census w))))
         (is (zero? (:res (census w)))))))))

(deftest computation-offload
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [x (core/signal 2)
             c (spin (let [v (iv/get-new (track x))] (offload #(* v v))))
             seen (atom [])
             u (core/observe! c (fn [v _] (swap! seen conj v)))]
         (is (wait-until #(= [4] @seen)))
         (core/write! x 3)
         (is (wait-until #(= [4 9] @seen)))
         (u))))))

(defn- reg-size [w] (count (aget ^objects w rw/W-REG)))

(deftest finalizers-act-after-release
  ;; Z#56: a cleanup slice of a released world may still deliver (Z#40)
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [d (core/deferred) d2 (core/deferred) ran (atom nil)
             _ (task (try (await d) (finally (core/deliver! d2 :from-finally) (reset! ran :done))))]
         (core/value (core/signal 0) 100 nil)
         (let [left (core/release-world! w)]
           (is (wait-until #(= :done @ran)) "the finalizer ran to its end")
           (is (wait-until #(zero? (left))))))))))

(deftest offload-joins-after-release
  ;; Z#56: an offload running at release completes into the released world,
  ;; joins, and its run retires
  (checked
   (let [w (vworld)]
     (binding [core/*world* w]
       (let [started (promise)
             release (CompletableFuture.)
             _ (task (offload #(do (deliver started true)
                                   (.join (.orTimeout release 15 TimeUnit/SECONDS)))))]
         (let [left (try
                      (is (true? (deref started 5000 false)) "the worker entered before release")
                      (let [left (core/release-world! w)]
                        (is (pos? (left)) "the offload is outstanding")
                        left)
                      (finally (.complete release :done)))]
           (is (true? (core/await-complete w 5000 ::timeout)))
           (is (zero? (left)) "no rows left once the offload returned")
           (is (= 1 (reg-size w)) "only the root scope")))))))
