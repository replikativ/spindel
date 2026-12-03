(ns org.replikativ.spindel.tests.handoff-test
  "H2 handoff: work already accepted makes progress when the world's
   executor refuses the drainer (Z#79); a world's executor runs its
   submissions asynchronously."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as core :refer [task await offload]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld
  ([] (vworld {}))
  ([opts]
   (core/world (merge {:verify? true :hook (verify/checking-hook *divergences*)} opts))))

(defmacro ^:private checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- scheduled? [w] (.get ^java.util.concurrent.atomic.AtomicBoolean (aget ^objects w rw/W-SCHEDULED)))

(defn- rejecting-executor
  "Rejects the first `n` submissions (all with `n` nil), then runs on the
   default executor."
  [n]
  (let [left (atom (or n Long/MAX_VALUE))]
    (reify java.util.concurrent.Executor
      (execute [_ r]
        (if (neg? (swap! left dec))
          (.execute ^java.util.concurrent.Executor @hs/default-executor r)
          (throw (java.util.concurrent.RejectedExecutionException. "rejected")))))))

(deftest concurrent-enqueue-with-a-rejected-handoff
  (checked
   (let [w (vworld {:executor (rejecting-executor 1) :inline? false})
         s (binding [core/*world* w] (core/signal 0))
         start (promise)
         callers (mapv (fn [_] (future @start (dotimes [_ 50] (swap! s inc)) :done)) (range 4))]
     (deliver start true)
     (is (= [:done :done :done :done] (mapv #(deref % 10000 ::stuck) callers)) "no caller is stranded")
     (is (= 200 (core/value s 2000 ::timeout)))
     (is (not (scheduled? w)) "no drainer is left marked scheduled")
     (core/release-world! w)
     (is (true? (core/await-complete w 5000 ::timeout))))))

(deftest permanent-rejection-still-drains
  (checked
   (let [w (vworld {:executor (rejecting-executor nil) :inline? false})
         [d s] (binding [core/*world* w] [(core/deferred) (core/signal 0)])
         t (binding [core/*world* w] (task (* 2 (await d))))]
     (is (= :sent (deref (future (core/deliver! d 21) :sent) 2000 ::stuck)) "the caller gets no rejection")
     (is (= 42 (core/value t 2000 ::timeout)))
     (is (= 3 (deref (future (swap! s + 3)) 2000 ::stuck)))
     (core/release-world! w)
     (is (true? (core/await-complete w 5000 ::timeout))))))

(deftest a-rejection-during-run-after-skips-no-handoff
  ;; two worlds receive items from inside a third world's gate (send-world!);
  ;; their handoffs run after that gate is left, the first one rejected
  (checked
   (let [p (vworld)
         c1 (vworld {:executor (rejecting-executor nil) :inline? false})
         c2 (vworld {:inline? false})
         got (atom #{})]
     (is (nil? (core/host-call! p (fn [] (core/send-world! c1 #(swap! got conj :c1))
                                    (core/send-world! c2 #(swap! got conj :c2))
                                    nil)))
         "the caller sees no rejection")
     (is (true? (loop [n 0] (cond (= #{:c1 :c2} @got) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n)))))))
     (doseq [x [p c1 c2]] (core/release-world! x))
     (doseq [x [p c1 c2]] (is (true? (core/await-complete x 5000 ::timeout)))))))

(deftest an-executor-that-ran-the-drainer-and-then-threw
  ;; the executor runs the drainer (on another thread, waiting for it: a
  ;; fault emulation), then throws. Meanwhile another item was sent and its
  ;; handoff (a later claim) is held by the executor: the failed submission
  ;; must not clear that claim
  (checked
   (let [log (atom [])
         held (atom nil)
         calls (atom 0)
         w-cell (promise)
         ex (reify java.util.concurrent.Executor
              (execute [_ r]
                (case (long (swap! calls inc))
                  1 (do (doto (Thread. ^Runnable r) (.start) (.join 5000))
                        (core/send-world! @w-cell #(swap! log conj :second))
                        (throw (java.util.concurrent.RejectedExecutionException. "ran, then threw")))
                  2 (reset! held r)
                  (.execute ^java.util.concurrent.Executor @hs/default-executor r))))
         w (vworld {:executor ex :inline? false})]
     (deliver w-cell w)
     (is (= :first (core/host-call! w (fn [] (swap! log conj :first) :first))))
     (Thread/sleep 50)
     (is (= [:first] @log) "the second item waits for its own drainer")
     (is (scheduled? w) "its claim survives the first submission's failure")
     (.run ^Runnable @held)
     (is (= [:first :second] @log))
     (is (not (scheduled? w)))
     (is (= :third (core/host-call! w (fn [] :third))) "the world stays live")
     (core/release-world! w)
     (is (true? (core/await-complete w 5000 ::timeout))))))

(deftest a-world-executor-runs-its-submissions-asynchronously
  ;; H2 contract: a drainer the world's executor starts on the submitting
  ;; thread's stack does not drain there (the caller may owe after-gate work
  ;; it would wait behind): it moves to a fresh thread and the submission
  ;; throws. A pool with a CallerRunsPolicy is refused at creation.
  (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))
        w (core/world {:executor inline :inline? false})
        ran (promise)]
    (is (= :executor (:spindel/invalid (ex-data (try (core/send-world! w #(deliver ran (.getName (Thread/currentThread))))
                                                     nil
                                                     (catch clojure.lang.ExceptionInfo e e))))))
    (is (= "spindel-handoff" (deref ran 2000 ::timeout)) "the item still ran, on a fresh thread")
    (is (not (scheduled? w))))
  (let [pool (java.util.concurrent.ThreadPoolExecutor.
              1 1 0 java.util.concurrent.TimeUnit/MILLISECONDS (java.util.concurrent.LinkedBlockingQueue.)
              (java.util.concurrent.ThreadPoolExecutor$CallerRunsPolicy.))]
    (try
      (is (= :executor (:spindel/invalid (ex-data (try (core/world {:executor pool}) nil
                                                       (catch clojure.lang.ExceptionInfo e e))))))
      (finally (.shutdown pool)))))

(defn- capacity-outcome
  "A task enqueues an item, then waits for it in an offload (bounded) run on
   `pool`: :ran when the world drained the item meanwhile."
  [^java.util.concurrent.ExecutorService ex pool wait?]
  (let [w (core/world {:budget 1 :inline? false :executor ex})
        ingress (promise)]
    (try
      (binding [core/*world* w]
        (let [h (task (core/send-world! w #(deliver ingress :ran))
                      (offload #(if wait? (deref ingress 300 :stranded) :no-wait) {:pool pool}))]
          [(core/value h 5000 ::timeout) (deref ingress 2000 ::timeout)]))
      (finally
        (core/release-world! w)
        (is (true? (core/await-complete w 5000 ::timeout)))))))

(deftest singleton-world-executors-and-the-capacity-contract
  ;; H2: one-worker executors satisfy the executor contract (handoffs and
  ;; offloads run); work that waits for its own world while it holds the
  ;; only worker (an offload on a direct :pool runs on the after-gate thread)
  ;; strands the drain until its wait ends: the capacity contract, not
  ;; detected. Its own pool, or a spare worker, keeps the drain running.
  (let [direct (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))]
    (doseq [[kind mk spare?] [[:fixed-1 #(java.util.concurrent.Executors/newFixedThreadPool 1) false]
                              [:fork-join-1 #(java.util.concurrent.ForkJoinPool. 1) false]
                              [:fixed-2 #(java.util.concurrent.Executors/newFixedThreadPool 2) true]
                              [:virtual #(java.util.concurrent.Executors/newVirtualThreadPerTaskExecutor) true]]]
      (let [^java.util.concurrent.ExecutorService ex (mk)
            ^java.util.concurrent.ExecutorService own (java.util.concurrent.Executors/newFixedThreadPool 1)]
        (try
          (is (= :third (let [w (core/world {:executor ex :inline? false :budget 1})]
                          (try (core/send-world! w (fn [] :first))
                               (core/send-world! w (fn [] :second))
                               (core/host-call! w (fn [] :third))
                               (finally (core/release-world! w)))))
              [kind :handoffs])
          (is (= [:no-wait :ran] (capacity-outcome ex direct false)) [kind :direct-pool-no-wait])
          (is (= [:ran :ran] (capacity-outcome ex own true)) [kind :own-pool-waits])
          (is (= [(if spare? :ran :stranded) :ran] (capacity-outcome ex direct true)) [kind :direct-pool-waits])
          (finally (.shutdown own) (.shutdown ex)))))))
