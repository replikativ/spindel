(ns org.replikativ.spindel.tests.await-op-test
  "C1 W5/R3: `await-op` runs a partial-cps op as a resource whose
   acknowledgement waits for its start to return, its committed cancel hooks
   to return and its result (or a cancellation before it started)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await await-op offload]]))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defmacro in-world [[w & opts] & body]
  `(let [~w (core/world ~@opts)]
     (core/with-world ~w ~@body)))

(deftest values-errors-and-a-throwing-start
  (in-world [w]
            (is (= 42 (core/value (task (await-op (fn [res _] (future (res 42))))) 2000 ::timeout)))
            (is (thrown-with-msg? Exception #"nope"
                                  (core/value (task (await-op (fn [_ rej] (rej (ex-info "nope" {}))))) 2000 ::timeout)))
            (is (thrown-with-msg? Exception #"start blew up"
                                  (core/value (task (await-op (fn [_ _] (throw (ex-info "start blew up" {}))))) 2000 ::timeout)))
            (testing "the op sees the originating world and the run's bindings"
              (is (= [true 7] (core/value (task (binding [*print-length* 7]
                                                  (await-op (fn [res _] (res [(identical? w (core/current-world)) *print-length*])))))
                                          2000 ::timeout))))
            (core/release-world! w)
            (is (true? (core/await-complete w 2000 ::timeout)))))

(deftest cancel-runs-the-hook-and-the-join-waits-for-the-op
  (in-world [w]
            (let [stop (promise) hooks (atom 0) started (promise) settled (promise)
                  t (task (await-op (fn [res _]
                                      (core/on-cancel! (fn [] (swap! hooks inc) (deliver stop true)))
                                      (deliver started true)
                                      (future (deref stop 5000 nil) (Thread/sleep 50) (deliver settled true) (res :late)))))]
              (deref started 2000 nil)
              (core/cancel-task! t)
              (is (thrown? Exception (core/value t 2000 ::timeout)) "settlement is prompt")
              (core/release-world! w)
              (is (true? (core/await-complete w 2000 ::timeout)))
              (is (realized? settled) "complete only after the op settled")
              (is (= 1 @hooks)))))

(deftest cancel-before-start-never-starts
  ;; an executor that holds the op's start until released
  (let [held (java.util.concurrent.LinkedBlockingQueue.)
        ex (reify java.util.concurrent.Executor (execute [_ r] (.add held r)))
        starts (atom 0)
        w (core/world {:executor ex})]
    (core/with-world w
      (let [t (task (await-op (fn [res _] (swap! starts inc) (res :ran))))]
        (core/cancel-task! t)
        (loop [] (when-let [r (.poll held)] (.run ^Runnable r) (recur)))
        (is (zero? @starts))
        (core/release-world! w)
        (loop [n 0] (when (< n 20) (loop [] (when-let [r (.poll held)] (.run ^Runnable r) (recur))) (Thread/sleep 5) (recur (inc n))))
        (is (core/complete? w))))))

(deftest a-hook-registered-after-cancellation-runs-at-once
  (in-world [w]
            (let [gate (promise) hooked (atom 0) in-start (promise)
                  t (task (await-op (fn [res _]
                                      (deliver in-start true)
                                      (deref gate 5000 nil)           ; cancelled meanwhile
                                      (core/on-cancel! (fn [] (swap! hooked inc)))
                                      (res :done))))]
              (deref in-start 2000 nil)
              (core/cancel-task! t)
              (deliver gate true)
              (is (wait-until #(= 1 @hooked)))
              (core/release-world! w)
              (is (true? (core/await-complete w 2000 ::timeout))))))

(deftest detach-waives-the-join
  (in-world [w]
            (let [started (promise)
                  finish (promise)
                  t (task (await-op (fn [_ _] (deliver started (future @finish))) {:detach? true}))]
              (try
                (let [worker (deref started 2000 nil)]
                  (core/cancel-task! t)
                  (core/release-world! w)
                  (is (true? (core/await-complete w 2000 ::timeout)))
                  (is (and worker (not (realized? worker))) "the op is left running, unowned"))
                (finally
                  (deliver finish true)
                  (when-let [worker (deref started 0 nil)]
                    (is (true? (deref worker 2000 ::timeout)))))))))

(deftest a-result-before-start-returns
  ;; the run resumes with the result; the join waits for the start to return
  (in-world [w]
            (let [returned (promise)
                  t (task (await-op (fn [res _] (res :early) (Thread/sleep 150) (deliver returned true))))]
              (is (= :early (core/value t 2000 ::timeout)))
              (core/release-world! w)
              (is (true? (core/await-complete w 2000 ::timeout)))
              (is (realized? returned)))))

(deftest a-queued-hook-delays-the-acknowledgement
  (in-world [w]
            (let [hook-done (promise) started (promise) resolve (promise)
                  t (task (await-op (fn [res _]
                                      (deliver resolve res)
                                      (core/on-cancel! (fn [] (Thread/sleep 150) (deliver hook-done true)))
                                      (deliver started true))))]
              (deref started 2000 nil)
              (core/cancel-task! t)
              ((deref resolve) :after-cancel)                    ; the op settles at once
              (core/release-world! w)
              (is (true? (core/await-complete w 2000 ::timeout)))
              (is (realized? hook-done) "the hook had returned before the world completed"))))

;; ---------------------------------------------------------------------------
;; Code review findings (c1-review-sol.md)

(deftest a-fired-op-is-still-cancelled
  ;; finding 3: the op resolved during its start, which waits for its stop
  ;; hook; cancellation (here: release) must still run the hook
  (in-world [w]
            (let [stop (promise) hooks (atom 0)
                  t (task (await-op (fn [res _]
                                      (core/on-cancel! (fn [] (swap! hooks inc) (deliver stop true)))
                                      (res :early)
                                      (deref stop 5000 nil))))]
              (is (= :early (core/value t 2000 ::timeout)))
              (core/release-world! w)
              (is (true? (core/await-complete w 2000 ::timeout)))
              (is (= 1 @hooks)))))

;; ---------------------------------------------------------------------------
;; Cancellation and physical completion contend on the controller (§4.3)

(defn- controlled-executor
  "An executor that queues its runnables; `run-next!` runs the oldest on its
   own thread and returns a promise delivered once it returned."
  []
  (let [q (java.util.concurrent.LinkedBlockingQueue.)]
    {:ex (reify java.util.concurrent.Executor (execute [_ r] (.add q r)))
     :run-next! (fn [] (when-let [r (.poll q 50 java.util.concurrent.TimeUnit/MILLISECONDS)]
                         (let [done (promise)]
                           (future (try (.run ^Runnable r) (finally (deliver done true))))
                           done)))
     :drain! (fn [] (loop [n 0]
                      (when (< n 40)
                        (when-let [d (.poll q 50 java.util.concurrent.TimeUnit/MILLISECONDS)]
                          (let [done (promise)]
                            (future (try (.run ^Runnable d) (finally (deliver done true))))
                            (deref done 1000 nil)))
                        (recur (inc n)))))}))

(defn- hooked-op
  "An op that registers a hook, resolves with :v during its start, then
   returns from start once `go` is delivered."
  [events hook-block resolved go]
  (fn [res _]
    (core/on-cancel! (fn [] (swap! events conj :hook-start)
                       (deref hook-block 2000 nil)
                       (swap! events conj :hook-end)))
    (res :v)
    (deliver resolved true)
    (deref go 2000 nil)))

(deftest a-claimed-acknowledgement-takes-no-later-hook
  ;; physical completion wins: start returned and the op settled, so
  ;; op-finish! claimed the acknowledgement and queued it behind the item
  ;; that holds the gate. T21 then reaches the fired resource: it must add no
  ;; hook that the acknowledgement (and world completion) would overtake.
  (let [{:keys [ex run-next! drain!]} (controlled-executor)
        w (core/world {:executor ex})
        events (atom [])
        resolved (promise) go (promise) hook-block (promise)]
    (core/with-world w
      (core/on-complete w #(swap! events conj :complete))
      (let [t (task (await-op (hooked-op events hook-block resolved go)))
            start (run-next!)]
        (deref resolved 2000 nil)
        (is (= :v (core/value t 2000 ::timeout)))
        (engine/host! w (fn []
                          (deliver go true)
                          (deref start 2000 nil)      ; the ack is claimed and queued
                          (core/release-world! w)))
        (drain!)
        (deliver hook-block true)
        (drain!)
        (is (core/complete? w))
        (is (= [:complete] @events) "no hook is committed after the claim")))))

(deftest committed-hooks-hold-the-acknowledgement-back
  ;; cancellation wins: T21 commits the hook while start has not returned;
  ;; the acknowledgement, hence completion, waits until the hook returned
  (let [{:keys [ex run-next! drain!]} (controlled-executor)
        w (core/world {:executor ex})
        events (atom [])
        resolved (promise) go (promise) hook-block (promise)]
    (core/with-world w
      (core/on-complete w #(swap! events conj :complete))
      (let [t (task (await-op (hooked-op events hook-block resolved go)))
            start (run-next!)]
        (deref resolved 2000 nil)
        (is (= :v (core/value t 2000 ::timeout)))
        (core/release-world! w)                 ; commits the hook (queued on ex)
        (deliver go true)
        (deref start 2000 nil)                  ; start returned: no claim yet
        (let [hook (run-next!)]
          (is (some? hook))
          (Thread/sleep 50)
          (is (= [:hook-start] @events))
          (is (not (core/complete? w)) "the hook is outstanding")
          (deliver hook-block true)
          (deref hook 2000 nil))
        (drain!)
        (is (core/complete? w))
        (is (= [:hook-start :hook-end :complete] @events))))))

(deftest after-gate-actions-wait-for-an-enclosing-gate
  ;; finding 6: work submitted after b's gate from a nested entry (world b
  ;; inside world a's item) must not run while a's gate is held. A world's own
  ;; executor runs submissions asynchronously (H2); an offload :pool may run
  ;; them in the caller.
  (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))
        a (core/world) b (core/world)
        under-a (promise)]
    (core/host-call! a (fn []
                         (engine/host! b (fn [] (core/with-world b
                                                  (task (offload (fn []
                                                                   (deliver under-a (.isHeldByCurrentThread
                                                                                     ^java.util.concurrent.locks.ReentrantLock
                                                                                     (aget ^objects a 2)))
                                                                   :ok)
                                                                 {:pool inline})))))
                         nil))
    (is (false? (deref under-a 2000 ::timeout)))))

(deftest run-and-world-predicates
  (in-world [w]
            (testing "on a host thread outside every world"
              (is (false? (core/in-run?)))
              (is (nil? (core/processing-world)))
              (is (false? (core/can-register-cancel-hook?))))
            (testing "in a host item of the world: its world, no run"
              (is (= [false true false]
                     (core/host-call! w #(vector (core/in-run?) (identical? w (core/processing-world))
                                                 (core/can-register-cancel-hook?))))))
            (testing "in a body slice: the run's world; a hook only in an op's start"
              (is (= [true true false [true]]
                     (core/value (task [(core/in-run?) (identical? w (core/processing-world))
                                        (core/can-register-cancel-hook?)
                                        (await-op (fn [res _] (res [(core/can-register-cancel-hook?)])))])
                                 2000 ::timeout))))
            (core/release-world! w)
            (is (true? (core/await-complete w 2000 ::timeout)))))

(defn- collected? [^java.lang.ref.WeakReference r]
  (loop [n 0]
    (System/gc)
    (Thread/sleep 20)
    (cond (nil? (.get r)) true (>= n 50) false :else (recur (inc n)))))

(defn- op-with-hook-across-a-fork!
  "A task parks on an await-op whose start registers a cancel hook closing
   over a payload; a fork is cut while it is parked, then the op completes.
   Returns [world fork weak-payload]. Plain threads: a pool thread keeps the
   start's `*op-ctl*` binding, so the probe would retain the payload itself.
   Its own frame, so no stack slot of the caller keeps the payload."
  [opts]
  (let [w (core/world opts)
        go (promise)
        started (promise)
        payload (atom nil)
        t (core/with-world w
            (task (await-op (fn [res _]
                              (let [p (byte-array 1000)]
                                (reset! payload (java.lang.ref.WeakReference. p))
                                (core/on-cancel! (fn [] (alength p))))
                              (deliver started true)
                              (.start (Thread. (fn [] (deref go 5000 nil) (res :ok))))))))]
    (deref started 2000 nil)
    (let [f (core/fork! w)]
      (deliver go true)
      (is (= :ok (core/value t 2000 ::timeout)))
      [w f @payload])))

(deftest a-joined-ops-hooks-are-not-kept-by-a-live-fork
  ;; T15 clears the resource's controller: the fork's token cell keeps the
  ;; owner's resource row (it saved a version for the fork), and through a
  ;; controller left in place the unrun hook and what it closes over
  (doseq [opts [{} {:verify? true}]]
    (testing (if (:verify? opts) "verify mode" "production mode")
      (let [[w f r] (op-with-hook-across-a-fork! opts)]
        (is (collected? r) "the hook's payload is freed while world and fork live")
        (is (not (or (core/released? w) (core/released? f))))
        (core/release-world! f)
        (core/release-world! w)))))

(deftest joined-wait-retains-the-first-result-until-start-returns
  (in-world [w]
            (doseq [failure? [false true]]
              (let [settled (promise) finish (promise) resumed (promise)
                    op (fn [resolve reject]
                         (if failure? (reject (ex-info "first" {:result :first})) (resolve :first))
                         (resolve :second)
                         (deliver settled true)
                         (deref finish 5000 nil))
                    t (task (let [v (try (await-op op {:join-before-resume? true})
                                         (catch Throwable e (:result (ex-data e))))]
                              (deliver resumed true)
                              v))]
                (try
                  (is (true? (deref settled 2000 nil)))
                  (is (nil? (deref resumed 50 nil)))
                  (finally (deliver finish true)))
                (is (= :first (core/value t 2000 ::timeout)))))
            (core/release-world! w)
            (is (true? (core/await-complete w 2000 ::timeout)))))

(deftest a-late-acknowledgement-can-retire-a-computation-in-a-released-fork
  ;; No verify registry. The host still holds the child's own computation.
  ;; Retirement checks that handle against the inherited root scope.
  (let [parent (core/world)
        child (core/fork! parent)
        started (promise)
        q (core/with-world child
            (core/spin (await-op (fn [resolve _] (deliver started resolve)))))]
    (try
      (core/value-async q (fn [_ _]))
      (let [resolve (deref started 5000 nil)]
        (is (some? resolve))
        (core/release-world! child)
        (is (not (core/complete? child)))
        (when resolve (resolve :late))
        (is (true? (core/await-complete child 5000 false)))
        (java.lang.ref.Reference/reachabilityFence q))
      (finally (core/release-world! parent)))))
