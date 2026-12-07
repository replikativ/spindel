(ns org.replikativ.spindel.tests.c2-merge-test
  "C2 (spec Z#74, model PR #288): `seal!`/`unseal!`, `diff`, `merge!` with a
   resolver and the §9 guards, `transfer!` of a root-owned fork, `descendant?`."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld [] (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- wait-until [f] (loop [n 400] (or (f) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))

(defn- sealed-refusal [f]
  (try (f) :accepted
       (catch clojure.lang.ExceptionInfo e (if (= ::core/sealed (:type (ex-data e))) :sealed (throw e)))))

(deftest a-sealed-world-refuses-host-changes-and-admissions
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1) d (core/deferred) m (core/mailbox) st (core/stream)
             child (core/fork! w {:mergeable? true})
             [cs cd cm cst] (map #(core/in-world child %) [s d m st])]
         (core/seal! child)
         (is (core/sealed? child))
         (is (not (core/sealed? w)) "the parent is not sealed")
         (is (= [:sealed :sealed :sealed :sealed :sealed :sealed]
                [(sealed-refusal #(core/write! cs 2))
                 (sealed-refusal #(swap! cs inc))
                 (sealed-refusal #(core/deliver! cd :x))
                 (sealed-refusal #(core/post! cm :x))
                 (sealed-refusal #(core/append! cst :x))
                 (sealed-refusal #(core/observe! cs (fn [_ _])))]))
         (is (= :sealed (sealed-refusal #(core/with-world child (task 1)))) "no new host task")
         (is (= 1 (core/value cs 1000 ::timeout)) "reads are not refused")
         (is (empty? (core/diff child)))
         (core/unseal! child)
         (core/write! cs 2)
         (is (= 2 (core/value cs 1000 ::timeout)) "unsealed: writes again")
         (core/write! s 5)
         (is (= 5 (core/value s)) "the parent was never sealed"))))))

(deftest a-sealed-worlds-bodies-keep-running
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1)
             t (task (core/sleep 50) (core/write! s 9) :done)]
         (core/seal! w)
         (is (= :done (core/value t 2000 ::timeout)))
         (is (= 9 (core/value s 1000 ::timeout)) "a body's write after the seal is accepted"))))))

(deftest diff-lists-the-changed-inherited-sources
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1) t (core/signal 2) u (core/signal 3)
             child (core/fork! w {:mergeable? true})]
         (core/write! (core/in-world child s) 10)
         (core/write! (core/in-world child t) 2)       ; same value: still a change (a version)
         (is (= 3 (core/value (core/in-world child u) 1000 ::timeout)) "a read is not a change")
         (core/with-world child (core/signal 7)) ; created in the child: not listed
         (let [d (core/diff child)]
           (is (= #{{:base 1 :value 10} {:base 2 :value 2}} (set (vals d))))
           (is (= #{10 2} (set (map #(core/value % 1000 ::timeout) (keys d)))) "keys are the child's handles"))
         (is (nil? (core/diff (core/fork! w))) "not mergeable"))))))

(deftest merge-requires-a-sealed-quiescent-child
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1)
             child (core/fork! w {:mergeable? true})
             cs (core/in-world child s)]
         (core/write! cs 10)
         (is (false? (core/merge! w child)) "unsealed")
         (testing "a run parked on an armed timer (model F2)"
           (let [t (core/with-world child (task (core/sleep 150) (core/write! cs 11) :woke))]
             (core/seal! child)
             (is (false? (core/merge! w child)) "not quiescent: the timer would write after the seal")
             (is (= :woke (core/value t 2000 ::timeout)))
             (is (wait-until #(true? (core/merge! w child))) "quiescent once the run retired")
             (is (= 11 (core/value s 1000 ::timeout))))))))))

(deftest merge-into-a-sealed-parent-is-refused
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1)
             child (core/fork! w {:mergeable? true})]
         (core/write! (core/in-world child s) 10)
         (core/seal! child)
         (core/seal! w)
         (is (false? (core/merge! w child)) "the parent's own diff would move after its seal")
         (core/unseal! w)
         (is (true? (core/merge! w child)))
         (is (= 10 (core/value s))))))))

(deftest a-resolver-settles-conflicts
  (let [run (fn [resolve]
              (let [w (vworld)]
                (core/with-world w
                  (let [s (core/signal 1) t (core/signal 10)
                        child (core/fork! w {:mergeable? true})
                        seen (atom nil)]
                    (core/write! (core/in-world child s) 2)
                    (core/write! (core/in-world child t) 13)
                    (core/write! t 11)
                    (core/seal! child)
                    ;; §3: the resolver identifies the source by a bound ref
                    (let [tr (core/world-ref t)
                          r (core/merge! w child {:resolve (fn [ref base pv cv]
                                                             (reset! seen [(and (core/ref? ref) (= tr ref) (= (hash tr) (hash ref))
                                                                                (= :t (get {tr :t} ref)))
                                                                           base pv cv])
                                                             (resolve base pv cv))})]
                      {:merged r :s (core/value s) :t (core/value t) :seen @seen
                       :released (boolean (wait-until #(aget ^objects child rw/W-RELEASED)))})))))]
    (checked
     (is (= {:merged true :s 2 :t 14 :seen [true 10 11 13] :released true}
            (run (fn [base pv cv] (+ pv (- cv base)))))
         "t: both sides added; s: no conflict, the child's value"))
    (checked
     (is (= {:merged false :s 1 :t 11 :seen [true 10 11 13] :released false}
            (run (fn [_ _ _] :org.replikativ.spindel.core/refuse)))
         "a refusal refuses the whole merge"))
    (checked
     (is (= {:merged false :s 1 :t 11 :seen [true 10 11 13] :released false}
            (run (fn [_ _ _] (throw (ex-info "boom" {})))))
         "a throw is a refusal"))))

(deftest a-release-requested-in-a-merge-batch-runs-after-it
  ;; §3.1: T21 never runs inside a checked merge batch. A close of the
  ;; parent requested in the batch, on this thread and in the parent's turn,
  ;; is deferred to the outermost batch of that parent, which dispatches it
  ;; once as it unwinds; any other request takes the ordinary route
  (doseq [[what nested?]
          [["the parent's hook releases it on the first of two merge writes" false]
           ["a hook merges a second fork into the parent on the first outer write; a watch of that inner write releases the parent" true]]]
    (binding [*divergences* (atom [])]
      (let [check (verify/checking-hook *divergences*)
            seen (atom []) armed (atom false) parent (atom nil) inner (atom nil) second (atom nil)
            w (core/world {:verify? true
                           :hook (fn [w item]
                                   (check w item)
                                   (when (identical? w @parent)
                                     (swap! seen conj (first item))
                                     (when (compare-and-set! armed true false)
                                       (if nested?
                                         (reset! inner (core/merge! w @second))
                                         (core/release-world! w)))))})
            _ (reset! parent w)
            [a b c] (core/with-world w [(core/signal 0) (core/signal 0) (core/signal 0)])
            notes (atom [])
            _ (doseq [x [a b]] (add-watch x :n (fn [_ _ _ n] (swap! notes conj [n (rw/g w rw/W-RELEASED)]))))
            _ (add-watch c :release (fn [_ _ _ _] (core/release-world! w)))
            child (core/fork! w {:mergeable? true})
            fork2 (core/fork! w {:mergeable? true})]
        (reset! second fork2)
        (core/write! (core/in-world child a) 1)
        (core/write! (core/in-world child b) 2)
        (core/write! (core/in-world fork2 c) 3)
        (core/seal! child)
        (core/seal! fork2)
        (reset! seen [])
        (reset! armed true)
        (testing what
          (is (true? (core/merge! w child)))
          (when nested? (is (true? @inner) "the inner merge"))
          (is (= [[1 false] [2 false]] @notes) "both outer writes notified, with their aliases, before T21")
          (is (= (if nested? [:write :write :write :release-world] [:write :write :release-world]) @seen))
          (is (true? (rw/g w rw/W-RELEASED)))
          (is (empty? @*divergences*))))))
  (testing "a future releasing the parent after merge! returned (conveyed bindings carry no batch)"
    (let [w (vworld)
          s (core/signal w 0)
          child (core/fork! w {:mergeable? true})
          returned (promise)
          started (atom nil)]
      (add-watch s :n (fn [& _] (compare-and-set! started nil (future (deref returned 5000 nil) (core/release-world! w)))))
      (core/write! (core/in-world child s) 1)
      (core/seal! child)
      (is (true? (core/merge! w child)))
      (deliver returned true)
      (deref @started 5000 nil)
      (is (true? (core/await-complete w 5000 ::timeout)) "T21 dispatched"))))

(deftest transfer-moves-a-forks-ownership
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [k1 (core/fork! w) k2 (core/fork! w)
             m (core/fork! w {:owner k1})]
         (is (core/descendant? m w))
         (is (not (core/descendant? m k1)) "ownership is not lineage")
         (is (true? (core/transfer! m k2)))
         (is (false? (core/transfer! m k2)) "already the owner")
         (is (not (core/descendant? m k2)) "a transfer changes no lineage answer")
         (testing "the old owner no longer waits for it"
           (core/release-world! k1)
           (is (true? (core/await-complete k1 2000 ::timeout))))
         (testing "the new owner does"
           (core/release-world! k2)
           (is (true? (core/await-complete m 2000 ::timeout)) "closing k2 released m")
           (is (true? (core/await-complete k2 2000 ::timeout)))))))))

(deftest transfer-refusals
  (checked
   (let [w (vworld) kid (promise)]
     (core/with-world w
       (let [pgate (core/deferred)
             k1 (core/fork! w) k2 (core/fork! w)
             m (core/fork! w {:owner k1})
             below (core/fork! w {:owner m})
             gone (core/fork! w)]
         (is (false? (core/transfer! m m)) "itself")
         (is (false? (core/transfer! m below)) "a world m owns: a cycle")
         (core/release-world! gone)
         (core/await-complete gone 2000 ::timeout)
         (is (false? (core/transfer! m gone)) "a released new owner")
         (is (false? (core/transfer! gone k2)) "a done child")
         (testing "a body's (fork) child is counted on its scope and stays there"
           (let [_t (task (let [[side c] (core/fork)]
                            (if (= side :child) (await (core/deferred)) (do (deliver kid c) (await pgate) :p))))
                 c (deref kid 2000 nil)]
             (is (false? (core/transfer! c k2)))
             (core/release-world! c)))
         (is (true? (core/transfer! m k2)) "the refusals changed nothing")
         (core/deliver! pgate 1)
         (doseq [x [below m k1 k2 w]] (core/release-world! x))
         (is (true? (core/await-complete w 2000 ::timeout))))))))

(deftest a-host-start-in-flight-at-the-seal-holds-the-merge
  ;; model: the seal check is atomic with the enqueue. A start that passed
  ;; its check before the seal but has not enqueued yet is in flight (the
  ;; counter), and §9 waits for it: the diff cannot move after a merge saw
  ;; the child settled
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 1)
             child (core/fork! w {:mergeable? true})
             admitting (aget ^objects child rw/W-ADMITTING)]
         (core/write! (core/in-world child s) 10)
         (core/seal! child)
         (org.replikativ.spindel.impl.host/kids-add! admitting 1)   ; between its check and its enqueue
         (is (false? (core/merge! w child)))
         (org.replikativ.spindel.impl.host/kids-add! admitting -1)
         (is (true? (core/merge! w child)))
         (is (= 10 (core/value s))))))))
