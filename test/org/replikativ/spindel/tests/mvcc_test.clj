(ns org.replikativ.spindel.tests.mvcc-test
  "MVCC forks (v2-fork-memory-design): the owner changes its rows in place and
   saves versions only for forks that can still read them; forks read the
   state at their fork through their lineage."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task await track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]))

(defn- row [h] (aget ^objects (.-cell ^org.replikativ.spindel.core.Handle h) 0))

(defn- eventually [f]
  (loop [n 0]
    (cond (f) true
          (> n 50) false
          :else (do (System/gc) (Thread/sleep 20) (recur (inc n))))))

(deftest the-owner-keeps-its-rows-and-no-forward-map
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            r (row x)
            forks (vec (repeatedly 10 #(core/fork! w)))]
        (dotimes [i 10] (core/write! x i))
        (is (identical? r (row x)) "the handle still names the same row")
        (is (empty? (aget ^objects w rw/W-FWD)) "a root world forwards nothing")
        (is (= 9 (core/value x)))
        (is (every? #(zero? (core/value (core/in-world % x))) forks) "each fork sees the state at its fork")
        (run! core/release-world! forks)))
    (core/release-world! w)))

(deftest versions-are-kept-only-while-a-fork-can-read-them
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            r (row x)
            wc (let [c (core/fork! w)]
                 (core/write! x 1)
                 (is (= 1 (count (rw/versions r))) "a fork that can read x: its old state is saved")
                 (is (zero? (core/value (core/in-world c x))))
                 (core/release-world! c)
                 (hs/weak c))]
        (is (eventually #(empty? (rw/versions r))) "the fork ended: its version is pruned")
        (let [d (core/fork! w)]
          (core/write! x 2)
          (is (= 1 (count (rw/versions r))) "d's version is saved")
          (is (= 1 (core/value (core/in-world d x))))
          (core/release-world! d))
        (is (eventually #(nil? (hs/deref-weak wc))) "the released fork can be collected")))
    (core/release-world! w)))

(deftest a-grandchild-reads-through-a-released-intermediate-fork
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [x (core/signal :root)
            y (core/signal :root)
            b (core/fork! w)
            _ (core/write! (core/in-world b y) :b)        ; b's own copy of y
            c (core/fork! b {:owner w})            ; c outlives b
            cx (core/in-world c x) cy (core/in-world c y)]
        (core/release-world! b)
        (System/gc)
        (core/write! x :later)
        (core/write! y :later)
        (is (= :root (core/value cx)) "w's row at b's fork")
        (is (= :b (core/value cy)) "b's copy at c's fork")
        (is (= :later (core/value x)))
        (core/release-world! c)))
    (core/release-world! w)))

(deftest an-instance-reads-its-basis-after-the-owner-moves-on
  (let [w (core/world) pubs (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (binding [core/*world* w]
      (let [x (core/signal 1)
            t (task (let [v (core/savepoint :s nil)] (+ v (iv/get-new (track x)))))]
        (Thread/sleep 50)
        (core/write! x 10)                       ; the owner moves on after the savepoint
        (let [p (first @pubs)
              i (doto (core/instantiate p) (core/activate! 5))]
          (is (= 6 (core/value (core/in-world i t) 1000 ::timeout)) "the instance sees x at the savepoint")
          (core/resume! p 5)
          (is (= 15 (core/value t 1000 ::timeout)) "the owner sees its own write")
          (core/release-world! i)
          (core/dispose! p))))
    (core/release-world! w)))

(deftest a-finished-fork-needs-no-versions
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [x (core/signal 0)
            r (row x)
            c (core/fork! w)]
        (core/release-world! c)
        (Thread/sleep 50)                       ; its cleanup is done
        (core/write! x 1)
        (is (empty? (rw/versions r)) "a finished fork that nothing derived from ends at once")
        (let [d (core/fork! w)
              e (core/fork! d {:owner w})]        ; derived from d: d's token is shared
          (core/release-world! d)
          (Thread/sleep 50)
          (core/write! x 2)
          (is (= 1 (count (rw/versions r))) "a shared token lives as long as its descendants")
          (is (= 1 (core/value (core/in-world e x))))
          (core/release-world! e))))
    (core/release-world! w)))

(deftest cancelling-and-forking-in-one-item-resolves-the-cleanup-run
  (let [w (core/world) cleaned (atom [])]
    (binding [core/*world* w]
      (let [d (core/deferred)
            t (task (try (await d) (finally (swap! cleaned conj :fin))))]
        (Thread/sleep 20)
        ;; the cleanup entry is queued, then the world forks before it runs:
        ;; its run is a basis row the parent must resolve before writing it
        (let [c (core/host-call! w #(do (core/cancel-task! t) (core/fork! w)))]
          (is (:spindel/cancelled (ex-data (try (core/value t 1000 ::timeout) (catch Exception e e)))))
          (is (some #{:fin} @cleaned))
          (core/release-world! c))))
    (core/release-world! w)))

(deftest a-finished-fork-drops-its-versions-on-every-row
  (let [w (core/world)]
    (binding [core/*world* w]
      (let [xs (vec (repeatedly 80 #(core/signal 0)))
            c (core/fork! w)]
        (doseq [x xs] (core/write! x 1))
        (is (every? #(= 1 (count (rw/versions (row %)))) xs) "the live fork's versions are saved")
        (core/release-world! c)
        (is (eventually #(every? (fn [x] (empty? (rw/versions (row x)))) xs))
            "once the fork has finished, its owner prunes them")))
    (core/release-world! w)))

(deftest a-released-fork-keeps-its-versions-until-its-cleanup-ran
  ;; budget 1: release queues the finalizers of two cancelled runs, one per
  ;; turn; the parent's write in between must not end the fork's versions
  (let [w (core/world {:budget 1}) fins (atom []) errs (atom [])]
    (binding [core/*world* w]
      (let [x (core/signal :before)
            d (core/deferred)
            ts (vec (for [i (range 2)]
                      (task (try (await d)
                                 (finally
                                   (try (core/write! x [:fin i]) (swap! fins conj i)
                                        (catch Exception e (swap! errs conj e))))))))]
        (Thread/sleep 20)
        (let [c (core/fork! w)]
          (core/release-world! c)
          (core/write! x :parent)                 ; the parent moves on meanwhile
          (Thread/sleep 100)
          (is (empty? @errs) (str (mapv ex-message @errs)))
          (is (= #{0 1} (set @fins)) "both of the fork's finalizers ran")
          (is (= :parent (core/value x))))
        (run! core/cancel-task! ts)))
    (core/release-world! w)))

(deftest a-released-fork-keeps-versions-for-computation-cleanup
  ;; computations are not in the root scope: two cancelled computations' finalizers
  ;; are queued (budget 1) after release; the token must outlive them
  (let [w (core/world {:budget 1}) fins (atom []) errs (atom [])]
    (binding [core/*world* w]
      (let [x (core/signal :before)
            d (core/deferred)
            cs (vec (for [i (range 2)]
                      (core/spin (try (await d)
                                      (finally
                                        (try (core/write! x [:fin i]) (swap! fins conj i)
                                             (catch Exception e (swap! errs conj e))))))))
            unobs (mapv #(core/observe! % (fn [_ _])) cs)]
        (Thread/sleep 20)
        (let [c (core/fork! w)]
          (doseq [cc cs] (core/observe! (core/in-world c cc) (fn [_ _])))
          (core/release-world! c)
          (core/write! x :parent)
          (Thread/sleep 100)
          (is (empty? @errs) (str (mapv ex-message @errs)))
          (is (= :parent (core/value x))))
        (run! #(%) unobs)))
    (core/release-world! w)))
