(ns org.replikativ.spindel.tests.await-op-test
  "C1 W5/R3: `await-op` runs a partial-cps op as a resource whose
   acknowledgement waits for its start to return, its committed cancel hooks
   to return and its result (or a cancellation before it started)."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task await await-op]]))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defmacro in-world [[w & opts] & body]
  `(let [~w (core/world ~@opts)]
     (binding [core/*world* ~w] ~@body)))

(deftest values-errors-and-a-throwing-start
  (in-world [w]
            (is (= 42 (core/value (task (await-op (fn [res _] (future (res 42))))) 2000 ::timeout)))
            (is (thrown-with-msg? Exception #"nope"
                                  (core/value (task (await-op (fn [_ rej] (rej (ex-info "nope" {}))))) 2000 ::timeout)))
            (is (thrown-with-msg? Exception #"start blew up"
                                  (core/value (task (await-op (fn [_ _] (throw (ex-info "start blew up" {}))))) 2000 ::timeout)))
            (testing "the op sees the originating world and the run's bindings"
              (is (= [true 7] (core/value (task (binding [*print-length* 7]
                                                  (await-op (fn [res _] (res [(identical? w core/*world*) *print-length*])))))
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
    (binding [core/*world* w]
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
            (let [started (promise) never (promise)
                  t (task (await-op (fn [_ _] (deliver started true) (future (deref never))) {:detach true}))]
              (deref started 2000 nil)
              (core/cancel-task! t)
              (core/release-world! w)
              (is (true? (core/await-complete w 2000 ::timeout)) "the op is left running, unowned"))))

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

(deftest after-gate-actions-wait-for-an-enclosing-gate
  ;; finding 6: an op started from a nested entry (world b inside world a's
  ;; item) must not run while a's gate is held
  (let [inline (reify java.util.concurrent.Executor (execute [_ r] (.run ^Runnable r)))
        a (core/world) b (core/world {:executor inline})
        under-a (promise)]
    (core/host-call! a (fn []
                         (core/host! b (fn [] (binding [core/*world* b]
                                                (task (await-op (fn [res _]
                                                                  (deliver under-a (.isHeldByCurrentThread
                                                                                    ^java.util.concurrent.locks.ReentrantLock
                                                                                    (aget ^objects a 2)))
                                                                  (res :ok)))))))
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
        t (binding [core/*world* w]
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
