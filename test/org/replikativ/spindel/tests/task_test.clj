(ns org.replikativ.spindel.tests.task-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task track await offload]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- census [w]
  (let [fr (core/host-call! w #(frequencies (map (fn [r] (aget ^objects r rw/TYPE)) (vals (aget ^objects w rw/W-REG)))))]
    {:comps (get fr rw/T-COMP 0) :tasks (get fr rw/T-TASK 0) :runs (get fr rw/T-RUN 0)
     :edges (get fr rw/T-EDGE 0) :acts (get fr rw/T-ACT 0) :scopes (get fr rw/T-SCOPE 0)
     :sources (get fr rw/T-SOURCE 0)}))

(defn- outcome [h]
  (try (let [v (core/value h 100 ::pending)] (if (= ::pending v) [:pending] [:ok v]))
       (catch Exception e [:err (or (ex-data e) e)])))

(deftest top-level-task
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [t (task (+ 1 2))]
         (is (= 3 (core/value t)))
         (is (= 1 (:tasks (census w))) "kept for its handle")
         (core/release! t)
         (is (= 0 (:tasks (census w))))
         (is (= 0 (:runs (census w)))))))))

(deftest task-awaits-computation-once
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [x (core/signal 2)
             runs (atom 0)
             c (spin (* 10 (iv/get-new (track x))))
             t (task (swap! runs inc) (await c))]
         (is (= 20 (core/value t)))
         (core/write! x 3)
         (is (= 20 (core/value t)) "a task's await does not re-run on change")
         (is (= 1 @runs)))))))

(deftest task-awaits-child-task
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [t (task (let [k (task 5)] (+ 1 (await k))))]
         (is (= 6 (core/value t)))
         (verify/gc-settle! w)
         (is (= {:tasks 1 :runs 0} (select-keys (census w) [:tasks :runs]))
             "the child is gone; the outer task stays for its live handle")
         (is (= 6 (core/value t))))))))

(deftest owned-task-uses-the-current-run-scope
  (checked
   (let [w (vworld)]
     (try
       (core/with-world w
         (let [waiting (core/deferred)
               borrowed (task (await waiting))
               result
               (task
                (let [child (task :done)
                      detached (task (await waiting))]
                  (engine/detach-to! detached (engine/root-scope w))
                  (core/with-scope
                    (let [scoped (task :scoped)]
                      (await child)
                      [(core/owned-task? child)
                       (core/owned-task? scoped)
                       (core/owned-task? detached)
                       (core/owned-task? borrowed)
                       (core/owned-task? (spin :computation))]))))]
           (is (= [true true false false false] (core/value result 5000 ::timeout)))
           (is (false? (core/owned-task? borrowed)))))
       (finally
         (core/release-world! w)
         (is (true? (core/await-complete w 5000 false))))))))

(deftest owned-task-refuses-foreign-worlds-and-inherited-handles
  (let [parent (core/world)
        foreign (core/world)
        blocker (core/deferred parent)
        inherited (core/with-world parent (task (await blocker)))
        foreign-task (core/with-world foreign (task :foreign))
        fork (core/fork! parent)]
    (try
      (core/with-world fork
        (let [local-alias (core/in-world fork inherited)
              ;; §5.0: another family's handle is refused :lineage
              result (task [(try (core/owned-task? foreign-task)
                                 (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))
                            (core/owned-task? inherited)
                            (core/owned-task? local-alias)
                            (core/owned-task? (task :local))])]
          (is (= [:lineage false false true] (core/value result 5000 ::timeout)))))
      (finally
        (doseq [w [fork parent foreign]]
          (core/release-world! w)
          (is (true? (core/await-complete w 5000 false))))))))

(deftest parked-task-on-deferred
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             t (task (* 2 (await d)))]
         (is (= ::pending (core/value t 50 ::pending)) "not finished yet")
         (core/deliver! d 21)
         (is (= 42 (core/value t)))
         (is (= 0 (:edges (census w))) "the wait edge was consumed"))))))

(deftest children-are-cancelled-at-completion
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             child (atom nil)
             t (task (reset! child (task (await d))) :done)]
         (is (= :done (core/value t)))
         (is (= [:err {}] (update (outcome @child) 1 (constantly {}))) "Q10: the unawaited child was cancelled")
         (is (= 0 (:edges (census w))) "its wait edge went with it")
         (is (= 0 (:runs (census w)))))))))

(deftest host-cancel
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             t (task (await d))]
         (core/cancel-task! t)
         (is (= :err (first (outcome t))))
         (core/deliver! d 1)
         (is (= 0 (:edges (census w)))))))))

(deftest computation-awaits-deferred
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             c (spin (inc (await d)))
             seen (atom [])
             u (core/observe! c (fn [v _] (swap! seen conj v)))]
         (is (= [] @seen))
         (core/deliver! d 1)
         (is (= [2] @seen))
         (is (= 1 (:edges (census w))) "only the observe edge; the final deferred's dep edge is gone")
         (u))))))

(deftest computation-tasks-are-adopted-and-cancelled
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [x (core/signal 0)
             gate (core/deferred)
             starts (atom 0)
             c (spin (let [v (iv/get-new (track x))
                           k (task (swap! starts inc) (await gate) v)]
                       (quot v 10)))
             u (core/observe! c (fn [_ _]))]
         (is (= 1 @starts))
         (core/write! x 1)
         (is (= 2 @starts) "changed captures replace the task")
         (u)
         (is (= 0 (:runs (census w))) "demotion cancels the computation's tasks")
         (is (= 0 (:edges (census w)))))))))

(deftest explicit-scope-cancels-its-tasks
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             log (atom [])
             t (task (let [r (core/with-scope
                               (task (try (await d) (finally (swap! log conj :inner))))
                               (await (task :yield))   ; the inner task starts and parks first
                               :scoped)]
                       (swap! log conj :after)
                       r))]
         (is (= :scoped (core/value t 1000 ::timeout)))
         (is (= [:after :inner] @log)
             "the scope's task was cancelled at scope exit; its cleanup slice runs next (T14)")
         (is (= 0 (:runs (census w)))))))))

(deftest detach-outlives-the-creator
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             child (atom nil)
             t (task (let [c (task (await d))] (engine/detach-to! c (engine/root-scope w)) (reset! child c)) :parent-done)]
         (is (= :parent-done (core/value t 1000 ::timeout)))
         (core/deliver! d :late)
         (is (= :late (core/value @child 1000 ::timeout)) "the detached child was not cancelled"))))))

(deftest explicit-scope-cancels-its-tasks
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             log (atom [])
             t (task (let [r (core/with-scope
                               (task (try (await d) (finally (swap! log conj :inner))))
                               (await (task :yield))   ; the inner task starts and parks first
                               :scoped)]
                       (swap! log conj :after)
                       r))]
         (is (= :scoped (core/value t 1000 ::timeout)))
         (is (= [:after :inner] @log)
             "the scope's task was cancelled at scope exit; its cleanup slice runs next (T14)")
         (is (= 0 (:runs (census w)))))))))

(deftest detach-outlives-the-creator
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             child (atom nil)
             t (task (let [c (task (await d))] (engine/detach-to! c (engine/root-scope w)) (reset! child c)) :parent-done)]
         (is (= :parent-done (core/value t 1000 ::timeout)))
         (core/deliver! d :late)
         (is (= :late (core/value @child 1000 ::timeout)) "the detached child was not cancelled"))))))

(deftest detach-without-a-scope-moves-to-the-root
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             child (atom nil)
             t (task (let [c (task (await d))]
                       (reset! child c)
                       [(core/detach! c) (core/owned-task? c)]))]
         (is (= [true false] (core/value t 1000 ::timeout)) "committed (§4.4); the creator no longer owns the task")
         (core/deliver! d :late)
         (is (= :late (core/value @child 1000 ::timeout)) "the detached child was not cancelled"))))))

(deftest task-owned-sources-close-at-retirement
  ;; Z#18 (strict ownership): a source created by a task run is owned by its
  ;; run scope and closed when that run retires, even if it was handed out.
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [out (atom nil)
             t (task (reset! out (core/signal 1)) :done)]
         (is (= :done (core/value t 1000 ::timeout)))
         (core/write! @out 2)
         (is (= 1 (core/value @out)) "the closed signal refused the write"))))))

(defn- hold-until [started p]
  ;; an offload that acknowledges its cancellation only once `p` is delivered
  (fn []
    (deliver started true)
    (while (not (realized? p)) (try (Thread/sleep 1) (catch InterruptedException _)))
    :held))

(defn i1-detach-trace!
  "Z#52 (the model's I1 counterexample): a cleanup entry keeps its run scope's
   current ancestors. Run R of an inner task stays in cleanup on an offload;
   its outer task is detached into an explicit scope, which then closes."
  [w hold]
  (let [sa (promise) inner (promise) started (promise)
        ga (core/deferred) gk (core/deferred)
        a (task (let [s (engine/open-scope!)]
                  (deliver sa s)
                  (await ga)
                  (engine/close-scope-fx! s)
                  :a))
        k (task (deliver inner (task (core/signal 0) (offload (hold-until started hold))))
                (await gk))]
    (deref started 1000 nil)
    (core/cancel-task! (deref inner 1000 nil))      ; inner run: cleanup, waits on the ack
    (engine/detach-to! k (deref sa 1000 nil))            ; k's run scope moves under the explicit scope
    (core/deliver! ga :close)                       ; closing it cancels k
    (core/value a 1000 ::timeout)
    {:a a :k k}))

(deftest detach-into-own-subtree-is-refused
  ;; Z#69: a task detached into a scope below its own run scope would make the
  ;; scope tree cyclic, and neither scope could ever be removed
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [sa (promise) gate (core/deferred)
             j (task (let [s (engine/open-scope!)]
                       (deliver sa s)
                       (await gate)
                       (engine/close-scope-fx! s)
                       :j))
             s (deref sa 1000 nil)]
         (engine/detach-to! j s)                            ; refused: s is j's own scope
         (core/deliver! gate :go)
         (is (= [:ok :j] (outcome (do (core/value j 1000 ::timeout) j))))
         (Thread/sleep 50)
         (is (= 1 (:scopes (census w))) "j's run scope and its explicit scope are removed")
         (is (some #(and (= :detach (first (:item %))) (false? (:accepted %))) (verify/log w))
             "the detach into its own subtree is a refusal entry"))))))

(deftest cleanup-retains-current-ancestors
  (checked
   (let [w (vworld) hold (promise)]
     (core/with-world w
       (let [{:keys [a k]} (i1-detach-trace! w hold)]
         (is (= [:ok :a] (outcome a)))
         (is (= ::core/cancelled (:type (second (outcome k)))))
         (is (= 5 (:scopes (census w)))
             "the inner run scope and its current chain stay: k's run scope, the explicit scope, a's run scope, root")
         (deliver hold true)
         (Thread/sleep 100)
         (core/value (core/signal 0) 100 nil)
         (is (= 1 (:scopes (census w))) "the ack retires the inner run and the chain goes"))))))
