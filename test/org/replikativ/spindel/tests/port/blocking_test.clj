(ns org.replikativ.spindel.tests.port.blocking-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture outcome wait-until]]))

(use-fixtures :each checked-fixture)

(import '[java.util.concurrent Executors RejectedExecutionException SynchronousQueue
          ThreadPoolExecutor ThreadPoolExecutor$AbortPolicy ThreadPoolExecutor$CallerRunsPolicy TimeUnit])

(def ^:dynamic *conveyed* nil)

(defn- busy-pool ^ThreadPoolExecutor [gate]
  (let [pool (Executors/newFixedThreadPool 1)]
    (.submit pool ^Runnable (fn [] @gate))
    pool))

(deftest the-value-of-f-on-a-worker-thread
  (let [host-thread (Thread/currentThread)
        worker (promise)
        s (spin (inc (await (comb/blocking (fn []
                                             (deliver worker (Thread/currentThread))
                                             41)))))]
    (is (= 42 (core/value s 5000 ::timeout)))
    (let [thread (deref worker 5000 nil)]
      (is (some? thread))
      (is (not= host-thread thread) "f runs on a worker thread"))))

(deftest a-throw-rejects
  (do
    (let [s (spin (try (await (comb/blocking #(throw (ex-info "boom" {:code 7}))))
                       (catch Exception e (:code (ex-data e)))))]
      (is (= 7 (core/value s 5000 ::timeout))))))

(deftest every-call-is-fresh-work
  (do
    (let [n (atom 0)
          f #(swap! n inc)
          s (spin [(await (comb/blocking f)) (await (comb/blocking f))])]
      (is (= [1 2] (core/value s 5000 ::timeout)) "two calls of the same f run twice"))))

(deftest the-callers-bindings-are-conveyed
  (do
    (let [b (binding [*conveyed* :yes] (comb/blocking (fn [] *conveyed*)))
          s (spin (await b))]
      (is (= :yes (core/value s 5000 ::timeout))))))

(deftest a-pool-that-refuses-the-work-rejects-the-spin
  (do
    (let [gate (promise)
          pool (ThreadPoolExecutor. 1 1 0 TimeUnit/SECONDS (SynchronousQueue.) (ThreadPoolExecutor$AbortPolicy.))
          _ (.submit pool ^Runnable (fn [] @gate))
          s (spin (try (await (comb/blocking (fn [] :ran) {:pool pool}))
                       (catch RejectedExecutionException _ ::rejected)))]
      (is (= ::rejected (core/value s 5000 ::timeout)))
      (deliver gate :go)
      (.shutdown pool))))

(deftest done-it-reads-its-result-again
  (do
    (let [calls (atom 0)
          b (comb/blocking (fn [] (swap! calls inc)))
          s (spin [(await b) (await b)])]
      (is (= [1 1] (core/value s 5000 ::timeout)))
      (is (= 1 @calls)))))

(deftest a-caller-runs-pool-is-refused
  (let [pool (ThreadPoolExecutor. 1 1 0 TimeUnit/SECONDS (SynchronousQueue.) (ThreadPoolExecutor$CallerRunsPolicy.))]
    (do
      (is (thrown? clojure.lang.ExceptionInfo (comb/blocking (fn [] 1) {:pool pool}))))
    (.shutdown pool)))

(deftest blocking-work-does-not-hold-the-drain
  ;; the point of the primitive: a Spin waiting on slow I/O leaves the
  ;; context's other Spins running
  (do
    (let [release (promise)
          slow (spin (await (comb/blocking #(deref release 10000 :never))))
          fast (spin (+ 1 (await (comb/timer 10 1))))]
      (future (try @slow (catch Throwable _ nil)))
      (is (= 2 (core/value fast 2000 ::stuck)) "another Spin of the context completes meanwhile")
      (deliver release :done)
      (is (= :done (core/value slow 5000 ::timeout))))))

(defn- many [n]
  (apply comb/parallel (for [i (range n)]
                         (comb/blocking (fn [] (Thread/sleep 50) i)))))

(deftest many-at-once
  (let [n 200]
    (is (= (vec (range n)) (core/value (many n) 10000 ::timeout)))
    ;; the timing is the engine's, measured in a plain world: the checked
    ;; world's Rule R check walks the whole world at every commit, so its
    ;; cost grows with n^2 and is not the engine's
    (let [w (core/world {})]
      (try
        (core/with-world w
          (let [t0 (System/currentTimeMillis)
                r (core/value (many n) 10000 ::timeout)]
            (is (= (vec (range n)) r))
            (is (< (- (System/currentTimeMillis) t0) 5000) "they block concurrently, not one by one")))
        (finally (core/release-world! w))))))

(deftest losing-a-race-interrupts-the-worker
  (let [started (core/deferred) interrupted (promise)
        b (comb/blocking (fn []
                           (core/deliver! started true)
                           (try (Thread/sleep 30000) :slept
                                (catch InterruptedException _ (deliver interrupted true)))))
        s (comb/race b (spin (await started) ::other-won))]
    (is (= ::other-won (core/value s 5000 ::timeout)))
    (is (true? (deref interrupted 5000 false)))))

(deftest cancelling-interrupts-the-worker
  (let [started (promise) interrupted (promise)
        b (comb/blocking (fn [] (deliver started true)
                           (try (Thread/sleep 30000)
                                (catch InterruptedException _ (deliver interrupted true)))))
        t (task (await b))]
    (is (true? (deref started 5000 false)))
    (core/cancel-task! t)
    (is (true? (deref interrupted 5000 false)))
    (is (core/cancelled? (second (outcome t))))))

(deftest cancelled-while-queued-it-never-runs
  (let [ran (atom 0)]
    (dotimes [_ 1]
      (let [gate (promise) pool (busy-pool gate)
            b (comb/blocking #(swap! ran inc) {:pool pool})
            t (task (await b))]
        (try
          (is (wait-until #(= 1 (.size (.getQueue pool)))))
          (core/cancel-task! t)
          (is (core/cancelled? (second (outcome t))))
          (finally (deliver gate :go) (.shutdown pool)
                   (is (.awaitTermination pool 5 TimeUnit/SECONDS))))))
    (is (zero? @ran))))

(deftest repeated-queued-cancellation-never-runs-the-work
  (let [ran (atom 0)]
    (dotimes [_ 20]
      (let [gate (promise) pool (busy-pool gate)
            b (comb/blocking #(swap! ran inc) {:pool pool})
            t (task (await b))]
        (try
          (is (wait-until #(= 1 (.size (.getQueue pool)))))
          (core/cancel-task! t)
          (is (core/cancelled? (second (outcome t))))
          (finally (deliver gate :go) (.shutdown pool)
                   (is (.awaitTermination pool 5 TimeUnit/SECONDS))))))
    (is (zero? @ran))))

(deftest two-forks-run-it-independently
  (let [gate-a (promise) calls (atom 0)
        b (comb/blocking (fn [] (if (= 1 (swap! calls inc)) (deref gate-a 10000 :never) :b)))
        fa (core/fork! (core/current-world)) fb (core/fork! (core/current-world))]
    (try
      (let [a-result (promise)
            stop (core/value-async (core/in-world fa b) (fn [v err?] (deliver a-result [v err?])))]
        (is (wait-until #(= 1 @calls)))
        (is (= :b (core/value (core/in-world fb b) 5000 ::timeout)))
        (deliver gate-a :a)
        (is (= [:a false] (deref a-result 5000 ::timeout)))
        (stop))
      (finally (deliver gate-a :a) (core/release-world! fa) (core/release-world! fb)))))

(deftest built-in-a-parent-run-in-a-fork
  (let [b (comb/blocking (fn [] 7)) child (core/fork! (core/current-world)) cb (core/in-world child b)]
    (try
      (core/with-world child
        (is (= 8 (core/value (spin (inc (await cb))) 5000 ::timeout))))
      (finally (core/release-world! child)))))
