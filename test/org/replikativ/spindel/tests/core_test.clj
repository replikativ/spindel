(ns org.replikativ.spindel.tests.core-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (take 3 @*divergences*)))))

(defn- rows-by-type [w]
  (frequencies (map #(aget ^objects % rw/TYPE) (vals (aget ^objects w rw/W-REG)))))

(defn- census [w]
  (let [f (rows-by-type w)]
    {:comps (get f rw/T-COMP 0) :edges (get f rw/T-EDGE 0) :runs (get f rw/T-RUN 0)
     :sources (get f rw/T-SOURCE 0) :acts (get f rw/T-ACT 0)}))

(deftest signal-and-spin
  (checked (let [w (vworld)]
             (core/with-world w
               (let [x (core/signal 1)
                     c (spin (* 10 (iv/get-new (track x))))
                     seen (atom [])
                     unobserve (core/observe! c (fn [v _] (swap! seen conj v)))]
                 (is (= [10] @seen))
                 (core/write! x 2)
                 (is (= [10 20] @seen))
                 (core/write! x 2)
                 (is (= [10 20] @seen) "unchanged result does not notify")
                 (unobserve)
                 (is (= 0 (:edges (census w))) "unobserve drops the dep edge")
                 (is (= 20 (core/value c)) "idle computation validates"))))))
(deftest chain-and-diamond
  (checked (let [w (vworld)]
             (core/with-world w
               (let [x (core/signal 1)
                     runs (atom 0)
                     a (spin (inc (iv/get-new (track x))))
                     b (spin (* 2 (await a)))
                     c (spin (* 3 (await a)))
                     d (spin (let [s (+ (await b) (await c))] (swap! runs inc) s))
                     seen (atom [])
                     _ (core/observe! d (fn [v _] (swap! seen conj v)))]
                 (is (= [10] @seen))
                 (is (= 1 @runs))
                 (core/write! x 2)
                 (is (= [10 15] @seen))
                 (is (= 2 @runs) "diamond runs its sink once per write"))))))
(deftest reentry-resumes-at-the-fired-site
  (checked (let [w (vworld)]
             (core/with-world w
               (let [x (core/signal 1)
                     y (core/signal 10)
                     prefix (atom 0)
                     c (spin (swap! prefix inc)
                             (let [a (iv/get-new (track y))
                                   b (iv/get-new (track x))]
                               (+ a b)))
                     seen (atom [])
                     _ (core/observe! c (fn [v _] (swap! seen conj v)))]
                 (core/write! x 5)
                 (is (= [11 15] @seen))
                 (is (= 1 @prefix) "the prefix before the fired site does not rerun")
                 (core/write! y 20)
                 (is (= [11 15 25] @seen))
                 (is (= 1 @prefix) "re-entry at the first site still skips the body start"))))))
(deftest conditional-dependency-is-released
  (checked (let [w (vworld)]
             (core/with-world w
               (let [flag (core/signal true)
                     x (core/signal 1)
                     y (core/signal 2)
                     c (spin (if (iv/get-new (track flag)) (iv/get-new (track x)) (iv/get-new (track y))))
                     seen (atom [])
                     _ (core/observe! c (fn [v _] (swap! seen conj v)))]
                 (core/write! flag false)
                 (is (= [1 2] @seen))
                 (core/write! x 100)
                 (is (= [1 2] @seen) "the dropped branch no longer notifies")
                 (is (= 3 (:edges (census w))) "flag, y and the observe edge; no x edge"))))))
(deftest nested-children-are-adopted-and-released
  (checked (let [w (vworld)]
             (core/with-world w
               (let [n (core/signal 3)
                     child-runs (atom 0)
                     parent (spin (loop [i 0 acc 0]
                                    (if (< i (iv/get-new (track n)))
                                      (recur (inc i) (+ acc (await (spin (swap! child-runs inc) (* i i)))))
                                      acc)))
                     seen (atom [])
                     ;; A write can queue behind a cleaner. Wait for each
                     ;; delivery before checking adoption or writing again.
                     delivered {5 (promise) 14 (promise) 0 (promise)}
                     _ (core/observe! parent (fn [v _]
                                               (swap! seen conj v)
                                               (when-let [p (delivered v)] (deliver p true))))]
                 (is (deref (delivered 5) 5000 false))
                 (is (= [5] @seen))
                 (is (= 3 @child-runs))
                 (core/write! n 4)
                 (is (deref (delivered 14) 5000 false))
                 (is (= [5 14] @seen))
                 (is (= 4 @child-runs) "existing children are adopted, only the new one runs")
                 (core/write! n 1)
                 (is (deref (delivered 0) 5000 false))
                 (is (= [5 14 0] @seen))
                 (verify/gc-settle! w)
                 (let [{:keys [comps]} (census w)]
                   (is (<= comps 2) "released children are demoted and dropped once unreferenced")))))))
(deftest repeated-churn-is-bounded
  (checked (let [w (vworld)]
             (core/with-world w
               (let [x (core/signal 0)
                     parent (spin (let [v (iv/get-new (track x))]
                                    (await (spin (inc v)))))
                     _ (core/observe! parent (fn [_ _]))]
                 (dotimes [i 200] (core/write! x i))
                 (let [c (census w)]
                   (is (<= (:comps c) 3) (str "census " c))
                   (is (<= (:edges c) 4) (str "census " c))
                   (is (<= (:runs c) 2) (str "census " c))))))))

(deftest reactivation-on-a-closed-source-takes-no-edge
  ;; Z#51: the source closed while the computation was idle; its value is
  ;; still valid, so reactivation keeps the result and consumes the edge
  (checked
   (let [w (vworld)
         runs (atom 0)]
     (core/with-world w
       (let [sig (promise)
             gate (core/deferred)
             t (core/task (do (deliver sig (core/signal 5)) (await gate) :done))
             s (deref sig 1000 nil)
             c (spin (swap! runs inc) (* 2 (iv/get-new (track s))))
             seen (atom [])
             unobserve (core/observe! c (fn [v _] (swap! seen conj v)))]
         (unobserve)
         (core/deliver! gate :go)
         (is (= :done (core/value t 1000 ::timeout)))
         (let [unobserve (core/observe! c (fn [v _] (swap! seen conj v)))]
           (is (= [10 10] @seen) "the result is reused")
           (is (= 1 @runs) "no re-run")
           (is (= 1 (:edges (census w))) "only the observe edge remains")
           (unobserve)))))))

(deftest no-fired-sibling-outlives-a-reentry
  ;; Z#59 (the model's L5 counterexample): a group await gives two dep edges at
  ;; one site; both fire; the re-run does not await again. No fired sibling
  ;; may survive, and a later write must not mark the creditor forever.
  (checked
   (let [w (vworld) n (atom 0)]
     (core/with-world w
       (let [a (core/signal 1) b (core/signal 2)
             c (spin (if (= 1 (swap! n inc)) (core/await-all [a b]) :no-await))
             d (spin [:saw (await c)])
             seen (atom [])]
         (core/observe! d (fn [v _] (swap! seen conj v)))
         (core/host-call! w #(do (core/write! a 10) (core/write! b 20)))   ; both fire in one item
         (is (= [:saw :no-await] (core/value d 1000 ::timeout)))
         (is (= [[] []]
                (core/host-call! w #(mapv (fn [x] (mapv (fn [e] (boolean (aget ^objects e rw/E-ARMED)))
                                                        (aget ^objects (engine/row-of x) rw/OUTS)))
                                          [a b])))
             "T11 cuts the fired sibling on b and T12 releases the unread edge on a")
         (core/write! b 30)
         (is (= [:saw :no-await] (core/value d 1000 ::timeout)) "the creditor settles after a later write")
         (is (zero? (core/host-call! w #(aget ^objects (engine/row-of d) rw/C-PENDING))) "nothing is left pending"))))))

(deftest an-idle-chain-read-from-the-top-sees-a-write
  ;; Z#64: validating `p` finds its idle debtor `a` invalid; Rule R re-demotes
  ;; `a` at once (nothing references it yet), which must record it :invalid,
  ;; not valid by its empty edge list (it was returning the stale result)
  (checked
   (let [w (vworld)]
     (core/with-world w
       (let [s (core/signal 10)
             a (spin (iv/get-new (track s)))
             p (spin (await a))
             q (spin [(await a) (await p)])]
         (is (= 10 (core/value p 1000 ::timeout)))
         (is (= [10 10] (core/value q 1000 ::timeout)))
         (core/write! s 99)
         (is (= 99 (core/value p 1000 ::timeout)) "p re-runs: a changed")
         (is (= [99 99] (core/value q 1000 ::timeout))))))))

(deftest demand-after-a-stale-parent-skips-its-pinned-child
  (checked
   (let [w (vworld)]
     (try
       (core/with-world w
         (let [source (core/signal 7)
               use-child? (core/signal true)
               runs (atom 0)
               child (spin (swap! runs inc) (iv/get-new (track source)))
               parent (spin (if (iv/get-new (track use-child?)) (await child) 9))
               read-parent (fn []
                             (let [seen (promise)
                                   stop (core/observe! parent #(deliver seen [%1 %2]))]
                               (try (deref seen 5000 ::timeout)
                                    (finally (stop)))))]
           (is (= [7 false] (read-parent)))
           (core/pin! child)
           (try
             (core/write! use-child? false)
             (is (= [9 false] (read-parent)))
             (core/write! source 8)
             (core/host-call! w (constantly nil))
             (is (= 1 @runs) "retention by a pin does not run the child")
             (core/write! use-child? true)
             (is (= [8 false] (read-parent)) "renewed demand sees the intervening write")
             (is (= 2 @runs))
             (finally (core/unpin! child)))
           (is (zero? (:edges (core/host-call! w #(census w)))))))
       (finally
         (core/release-world! w)
         (is (= true (core/await-complete w 5000 ::timeout))))))))
