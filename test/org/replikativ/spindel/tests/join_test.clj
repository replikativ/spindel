(ns org.replikativ.spindel.tests.join-test
  "C1c stage A (c1c-task-joins-design.md v4, c1c-options-evaluation.md): a task is
   complete when it is done, its run has retired and its run scope's subtree is
   gone (child tasks still unwinding, explicit scopes). Hosts wait for it with
   `on-joined` / `await-joined`."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- stubborn
  "Host work that ignores interruption until `stop` is delivered."
  [stop started]
  (fn []
    (deliver started true)
    (loop [] (when-not (realized? stop) (try (Thread/sleep 5) (catch InterruptedException _)) (recur)))
    :stopped))

(defn- row [h] (aget ^objects (.-cell ^org.replikativ.spindel.impl.engine.Handle h) 0))

(defn- complete-world-state
  "Read once `w` is complete (nothing runs): the registered tasks that are not
   complete, the scopes left, and the given task handles that are not complete.
   The runtime counterpart of the model's theorem: a complete born world has every
   task and every non-root scope complete (Z#70)."
  [^objects w hs]
  (let [rows (vals (aget w rw/W-REG))
        kind (fn [^objects r] (aget r rw/TYPE))]
    {:incomplete-tasks (count (filter #(and (= rw/T-TASK (kind %)) (not (aget ^objects % rw/K-COMPLETE))) rows))
     :scopes (mapv #(aget ^objects % rw/S-KIND) (filter #(= rw/T-SCOPE (kind %)) rows))
     :incomplete-handles (count (remove #(aget ^objects (row %) rw/K-COMPLETE) hs))}))

(deftest a-complete-born-world-has-every-task-complete
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [d (core/deferred)
             hs (atom [])
             keep! (fn [h] (swap! hs conj h) h)
             ;; nested explicit scope with a child and a grandchild parked on d
             _a (keep! (task (core/with-scope (keep! (task (keep! (task (await d))) (await d))) (await d))))
             ;; a child detached to the root
             b (keep! (task (let [c (keep! (task (await d)))] (engine/detach-to! c (engine/root-scope (core/current-world)))) :b))
             ;; a computation-owned task
             c (core/spin (await (keep! (task :c))))
             _ (core/observe! c (fn [_ _]))
             ;; a run that stays in cleanup after release until its host work stops
             _e (keep! (task (core/offload (stubborn stop started))))]
         (deref started 2000 nil)
         (is (= :b (core/value b 2000 ::timeout)))
         (core/release-world! w)
         (is (= ::timeout (core/await-complete w 100 ::timeout)) "e's run is still in cleanup")
         (deliver stop true)
         (is (true? (core/await-complete w 2000 ::timeout)))
         (is (= {:incomplete-tasks 0 :scopes [:root] :incomplete-handles 0}
                (complete-world-state w @hs))
             "every task is complete and the root is the only scope left"))))))

(deftest a-finished-task-is-joined
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [t (task (+ 1 2))]
         (is (= 3 (core/value t 2000 ::timeout)))
         (is (true? (core/await-joined t 2000 ::timeout)))
         (let [p (promise)]
           (core/on-joined t #(deliver p :late))
           (is (= :late (deref p 2000 ::timeout)) "a late registration fires at once")))))))

(deftest a-join-waits-for-a-child-still-unwinding
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       ;; the parent returns without awaiting its child: Q10 cancels the child,
       ;; whose host work ignores the interruption
       (let [go (core/deferred)
             t (task (task (core/offload (stubborn stop started))) (await go) :parent)]
         (deref started 2000 nil)
         (core/deliver! go :go)
         (is (= :parent (core/value t 2000 ::timeout)) "settlement does not wait")
         (is (= ::timeout (core/await-joined t 100 ::timeout)) "the child is still unwinding")
         (deliver stop true)
         (is (true? (core/await-joined t 2000 ::timeout)) "joined once the child has retired"))))))

(deftest a-join-waits-for-an-explicit-scope
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [go (core/deferred)
             t (task (core/with-scope (task (core/offload (stubborn stop started)))
                       (await go))
                     :parent)]
         (deref started 2000 nil)
         (core/deliver! go :go)
         (is (= :parent (core/value t 2000 ::timeout)))
         (is (= ::timeout (core/await-joined t 100 ::timeout)) "the closed scope keeps its unwinding task")
         (deliver stop true)
         (is (true? (core/await-joined t 2000 ::timeout))))))))

(deftest a-detached-child-does-not-hold-its-parent
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             child (promise)
             t (task (let [c (task (await d))] (engine/detach-to! c (engine/root-scope (core/current-world))) (deliver child c)) :parent)]
         (is (= :parent (core/value t 2000 ::timeout)))
         (is (true? (core/await-joined t 2000 ::timeout)) "the child now belongs to the root")
         (is (= ::timeout (core/await-joined @child 100 ::timeout)))
         (core/deliver! d :d)
         (is (true? (core/await-joined @child 2000 ::timeout))))))))

(deftest a-withdrawn-join-does-not-fire
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             t (task (await d))
             fired (atom 0)
             withdraw (core/on-joined t #(swap! fired inc))
             p (promise)]
         (core/on-joined t #(deliver p true))
         (withdraw)
         (core/deliver! d :d)
         (is (true? (deref p 2000 ::timeout)))
         (is (zero? @fired)))))))

(deftest a-join-is-accepted-after-release
  (checked
   (let [w (vworld) stop (promise) started (promise)]
     (core/with-world w
       (let [t (task (core/offload (stubborn stop started)))]
         (deref started 2000 nil)
         (core/release-world! w)
         (let [p (promise)]
           (core/on-joined t #(deliver p true))
           (is (= ::timeout (deref p 100 ::timeout)) "the run is still in cleanup")
           (deliver stop true)
           (is (true? (deref p 2000 ::timeout)))
           (is (true? (core/await-complete w 2000 ::timeout)))))))))

(deftest a-fork-does-not-inherit-host-joins
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [d (core/deferred)
             t (task (await d))
             parent-fired (promise)]
         (core/on-joined t #(deliver parent-fired true))
         (let [c (core/fork! w)
               child-fired (promise)]
           (core/on-joined (core/in-world c t) #(deliver child-fired true))
           (core/deliver! (core/in-world c d) :d)
           (is (true? (deref child-fired 2000 ::timeout)) "the fork's copy completes")
           (is (= ::timeout (deref parent-fired 100 ::timeout)) "the parent's task still waits")
           (core/deliver! d :d)
           (is (true? (deref parent-fired 2000 ::timeout)))
           (core/release-world! c)))))))

(deftest an-unborn-instance-abandons-its-joins
  (checked
   (let [w (vworld) pubs (atom {})]
     (core/install-handlers! w {:default (fn [p] (swap! pubs assoc (:payload p) p))})
     (core/with-world w
       (let [t (task [:resumed (core/savepoint :choose :b)])]
         (loop [n 0] (when (and (< n 400) (not (get @pubs :b))) (Thread/sleep 5) (recur (inc n))))
         (let [pub (get @pubs :b)
               i (core/instantiate pub)
               p (promise)]
           (core/on-joined (core/in-world i t) #(deliver p true))
           (is (= ::timeout (deref p 100 ::timeout)) "unborn: its copy never runs")
           (core/release-world! i)
           (is (true? (deref p 2000 ::timeout)) "delivered with the world's completion")
           (core/abandon! pub)))))))

(deftest detach-into-another-worlds-scope-is-refused
  (checked
   (let [a (vworld) b (vworld)
         sb (promise)
         gate (core/with-world b (core/deferred))]
     (core/with-world b
       (task (let [s (engine/open-scope!)] (deliver sb s) (await gate) (engine/close-scope-fx! s))))
     (core/with-world a
       (let [d (core/deferred)
             k (task (await d))]
         (engine/detach-to! k (deref sb 2000 nil))
         (is (some #(and (= :detach (first (:item %))) (false? (:accepted %))) (verify/log a))
             "refused: the scope is not in this world")
         (core/deliver! d :d)
         (is (true? (core/await-joined k 2000 ::timeout)))))
     (core/with-world b (core/deliver! gate :go)))))

(deftest a-join-in-a-complete-fork-reads-no-forgotten-version
  ;; production mode (no row registry): a top-level task settled in the
  ;; parent, aliased into a fork that never touches it. The fork completes
  ;; unshared, so its MVCC token ends; the parent's next write to the task
  ;; row (a pin) saves no version for it. A join on the fork's alias must be
  ;; answered from the complete world, not from a version of the row.
  (let [w (core/world)
        t (core/with-world w (task :done))]
    (is (true? (core/await-joined t 2000 ::timeout)) "complete in the parent")
    (let [child (core/fork! w)
          alias (core/in-world child t)]
      (core/release-world! child)
      (is (true? (core/await-complete child 2000 false)))
      (is (true? (aget ^objects child rw/W-FINISHED)) "the fork finished")
      (is (every? #(= 2 (count %)) (aget ^objects child rw/W-LINEAGE))
          "its token and copy maps are relinquished")
      (core/pin! t)
      (let [p (promise)]
        (core/on-joined alias #(deliver p true))
        (is (true? (deref p 2000 ::timeout)) "the terminal callback runs"))
      (core/unpin! t))
    (core/release-world! w)))
