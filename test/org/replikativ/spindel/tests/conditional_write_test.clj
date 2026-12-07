(ns org.replikativ.spindel.tests.conditional-write-test
  "§2.5 of the 0.2 API cut (B7b), JVM: a conditional write (JVM
   `compareAndSet`, `swap-await!`'s versioned write) is one host item: the
   §4.4 probe, the open check, then a read-only comparison, and T2 only on
   success. A miss changes nothing (no version, observer, watch or
   copy-on-write image) and is journaled `[:cas-stale s v]`, with the probe's
   fields, which replay skips. `swap-await!` reruns `f` only on its own
   world's staleness."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task await]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- vworld [] (core/world {:verify? true}))

(defn- wait-until [f]
  (loop [n 0] (cond (f) true (> n 400) false :else (do (Thread/sleep 5) (recur (inc n))))))

(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- held
  "Holds `w`'s gate while `(submit)` starts producers that enqueue `n`
   items; then releases it and drains. Returns the producers' results."
  [w n submit]
  (let [lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [r (try (let [r (submit)]
                   (is (wait-until #(= n (queued w))) "the items are queued")
                   r)
                 (finally (hs/unlock! lk)))]
      (#'engine/process! w)
      (mapv #(if (future? %) (deref % 2000 ::timeout) %) r))))

(defn- snapshot
  "[value version] of `h` in `w`, read-only (no copy-on-write image)."
  [w h]
  (engine/source-snapshot (core/in-world w h)))

(defn- tagged [w tags] (filterv #(tags (first (:item %))) (verify/log w)))

(defn- outcome [t]
  (try [:ok (core/value t 2000 ::timeout)]
       (catch clojure.lang.ExceptionInfo e [:error (:type (ex-data e))])))

(deftest a-compare-and-set-miss-changes-nothing
  (testing "home world: no version, observer or watch; a hit commits once"
    (let [w (vworld)
          s (core/signal w 0)
          runs (clojure.core/atom 0)
          watched (clojure.core/atom 0)
          c (core/with-world w (spin (let [v (iv/get-new (core/track s))] (swap! runs inc) v)))
          stop (core/observe! c (fn [_ _]))]
      (add-watch s ::k (fn [& _] (swap! watched inc)))
      (is (wait-until #(= 1 @runs)))
      (let [[_ v0] (snapshot w s)]
        (is (false? (compare-and-set! s :wrong 1)))
        (is (= [[0 v0] 1 0] [(snapshot w s) @runs @watched]))
        (let [[e :as es] (tagged w #{:cas-stale :write})]
          (is (= [[:cas-stale (rw/g (engine/row-of s) rw/ID) v0]] (mapv :item es)) "journaled as a diagnostic")
          (is (vector? (:probe e)) "it answers its probe"))
        (is (true? (compare-and-set! s 0 1)))
        (is (wait-until #(= 2 @runs)))
        (is (= [[1 (inc v0)] 2 1] [(snapshot w s) @runs @watched])))
      (stop)
      (core/release-world! w)))
  (testing "an inherited row the fork never copied: a miss makes no copy-on-write image"
    (let [w (vworld)
          s (core/signal w 0)
          child (core/fork! w)
          sc (core/in-world child s)
          [_ v0] (snapshot child s)
          copies (:copies (diag/census child))]
      (is (false? (compare-and-set! sc :wrong 1)))
      (is (= [[0 v0] copies] [(snapshot child s) (:copies (diag/census child))]))
      (is (= [:cas-stale] (map (comp first :item) (tagged child #{:cas-stale :write}))))
      (core/release-world! child)
      (core/release-world! w))))

(deftest a-compare-and-set-decided-after-a-seal-or-handle-release-is-refused
  ;; accepted before the seal (or the handle's release), decided after it:
  ;; false, unchanged, although the expected object still matches
  (doseq [[shut reason] [[:seal :sealed] [:release-handle :released-handle]]]
    (let [w (vworld)
          s (core/signal w 0)
          h (core/in-world w s)
          [r] (held w (if (= shut :seal) 2 1)
                    #(if (= shut :seal)
                       (let [sealing (future (core/seal! w))]
                         (is (wait-until (fn [] (= 1 (queued w)))))
                         [(future (compare-and-set! h 0 1)) sealing])
                       (let [f (future (compare-and-set! h 0 1))]
                         (is (wait-until (fn [] (= 1 (queued w)))))
                         (core/release! h)
                         [f])))]
      (is (false? r) (name shut))
      (is (= 0 (core/value s)))
      (is (= [reason] (keep #(cond (= :write (first (:item %))) (:reason %)
                                   (= :refused-local (first (:item %))) (nth (:item %) 2))
                            (verify/log w)))
          "one refused entry, in its replay class")
      (when (= shut :seal) (core/unseal! w))
      (core/release-world! w))))

(deftest swap-await-reruns-only-on-its-own-staleness
  (testing "A -> B -> A between snapshot and commit: f twice, the stale attempt invalidates nothing"
    (let [w (vworld)
          s (core/signal w :a)
          d (core/deferred w)
          calls (clojure.core/atom 0)
          runs (clojure.core/atom 0)
          c (core/with-world w (spin (let [v (iv/get-new (core/track s))] (swap! runs inc) v)))
          stop (core/observe! c (fn [_ _]))
          t (core/with-world w (core/swap-await! s (fn [v] (if (= 1 (swap! calls inc)) d (spin [:second v])))))]
      (is (wait-until #(= 1 @calls)))
      (core/write! s :b)
      (core/write! s :a)
      (is (wait-until #(= 3 @runs)))
      (core/deliver! d [:first])
      (is (= [:ok [:second :a]] (outcome t)))
      (is (wait-until #(= 4 @runs)) "one more run, for the committed write")
      (is (= [2 4] [@calls @runs]))
      (is (= [:cas-stale] (map (comp first :item) (tagged w #{:cas-stale}))))
      (stop)
      (core/release-world! w)))
  (testing "a fork during the await: each copy compares against its own world's version"
    (let [w (vworld)
          s (core/signal w 0)
          d (core/deferred w)
          calls (clojure.core/atom [])
          t (core/with-world w (core/swap-await! s (fn [v]
                                                     (swap! calls conj [(core/world-id (core/current-world)) v])
                                                     (if (= 1 (count @calls)) d (spin (+ v 100))))))
          _ (is (wait-until #(= 1 (count @calls))))
          child (core/fork! w)]
      (core/write! s 5)
      (core/deliver! d 1)
      (core/deliver! (core/in-world child d) 1)
      (is (= [:ok 105] (outcome t)) "the parent's source moved: f reruns there")
      (is (= [:ok 1] (outcome (core/in-world child t))) "the child's did not: committed at once")
      (is (= [[(core/world-id w) 0] [(core/world-id w) 5]] @calls))
      (is (= [105 1] [(core/value s) (core/value (core/in-world child s))]))
      (core/release-world! child)
      (core/release-world! w)))
  (testing "closed before the snapshot: f never runs; closed during the await: ::closed, f not rerun"
    (doseq [[label closed-first? f-calls] [[:before true 0] [:during false 1]]]
      (let [w (vworld)
            hold (core/deferred w)
            out (core/deferred w)
            d (core/deferred w)
            calls (clojure.core/atom 0)
            owner (core/with-world w (task (let [s (core/signal 0)] (core/deliver! out s) (await hold))))
            s (core/value out 2000 ::timeout)
            close! (fn []
                     (core/deliver! hold :done)
                     (core/value owner 2000 ::timeout)
                     (is (wait-until #(false? (core/write! s 99))) "the owner's scope closed the signal"))
            _ (when closed-first? (close!))
            t (core/with-world w (core/swap-await! s (fn [_] (swap! calls inc) d)))]
        (when-not closed-first?
          (is (wait-until #(= 1 @calls)))
          (close!)
          (core/deliver! d 7))
        (is (= [:error ::core/closed] (outcome t)) (name label))
        (is (= f-calls @calls) (name label))
        (is (= 0 (core/value s)))
        (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; Lifecycle parity: a conditional write decides the world-shut check as the
;; unconditional write it stands in for.

(defn- under-seal
  "A task resuming after a seal, from a timer it awaited, writes `s` with
   `(write s)`: [the task's outcome, the source's value]."
  [write]
  (let [w (vworld)
        s (core/signal w 0)
        t (write w s)]
    (core/seal! w)
    (let [r (outcome t)
          v (core/value s)]
      (core/unseal! w)
      (core/release-world! w)
      [r v])))

(defn- after-t21
  "A finalizer waiting before the release (savepoint-test's
   a-finalizer-waiting-before-the-release-keeps-its-scope) then writes the
   source its scope owns with `(write s)`: [its result, the refused writes]."
  [write]
  (let [w (vworld)
        child (core/fork! w)
        ack (clojure.core/atom nil)
        op (engine/cleanup-operation w child (fn [ok _] (reset! ack ok) nil))
        out (clojure.core/atom ::none)
        running (clojure.core/atom false)
        t (core/with-world w
            (task (core/with-scope
                    (let [s (core/signal 0)]
                      (try (reset! running true) (await (core/deferred))
                           (finally
                             (core/await-finalization op)
                             (reset! out (write s))))))))]
    (is (wait-until #(true? @running)))
    (core/cancel-task! t)
    (is (wait-until #(some? @ack)))
    (core/release-world! w)
    (is (wait-until #(core/released? w)))
    (@ack nil)
    (is (true? (core/await-complete w 2000 ::timeout)))
    [@out (filterv #(and (= :write (first (:item %))) (false? (:accepted %))) (verify/log w))]))

(deftest a-conditional-write-follows-its-unconditional-twin-at-lifecycle-boundaries
  (testing "a seal during the await: the task's own write commits"
    (let [twin (under-seal (fn [w s] (core/with-world w (task (do (await (core/timer 50)) (core/write! s 1))))))]
      (is (= [[:ok true] 1] twin))
      (is (= [[:ok true] 1] (under-seal (fn [w s] (core/with-world w (task (do (await (core/timer 50))
                                                                               (compare-and-set! s 0 1))))))))
      (is (= [[:ok 1] 1] (under-seal (fn [w s] (core/with-world w (core/swap-await! s (fn [_] (core/timer 50 1))))))))))
  (testing "a cleanup finalizer after T21: the write to its scope's open source commits"
    (is (= [true []] (after-t21 #(core/write! % 1))))
    (is (= [true []] (after-t21 #(compare-and-set! % 0 1))))))
