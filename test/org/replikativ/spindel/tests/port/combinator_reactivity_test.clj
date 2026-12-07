(ns org.replikativ.spindel.tests.port.combinator-reactivity-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.incremental :as ic]
            [org.replikativ.spindel.tests.port.support2 :as h]))

(use-fixtures :each h/fixture)

(deftest test-parallel-reactive-to-child-signals
  (let [a (core/signal 1) b (core/signal 2)
        ca (atom 0) cb (atom 0) co (atom 0)
        outer (spin (let [p (comb/parallel
                             (spin (let [v (:new (track a))] (swap! ca inc) v))
                             (spin (let [v (:new (track b))] (swap! cb inc) v)))
                          r (await p)] (swap! co inc) r))
        seen (atom []) stop (core/observe! outer #(swap! seen conj [%1 %2]))]
    (try
      (is (= [1 2] (h/result outer))) (is (= [1 1] [@ca @cb])) (is (<= 1 @co))
      (reset! a 10)
      (is (= [10 2] (h/result outer))) (is (= [2 1] [@ca @cb])) (is (<= 2 @co))
      (reset! b 20)
      (is (= [10 20] (h/result outer))) (is (= [2 2] [@ca @cb]))
      (is (= [[[1 2] false] [[10 2] false] [[10 20] false]] @seen))
      (finally (stop)))))

(deftest test-race-keeps-its-first-winner
  (let [fast (core/signal :fast-1) slow (core/signal :slow-1)
        a (spin (:new (track fast))) b (spin (:new (track slow)))
        ;; Both are ready before racing: the first input wins.
        keep-a (core/observe! a (fn [_ _]))
        keep-b (core/observe! b (fn [_ _]))
        r (comb/race a b)
        outer (spin (await r))
        seen (atom []) stop (core/observe! outer #(swap! seen conj [%1 %2]))]
    (try
      (is (= :fast-1 (h/result outer)))
      (reset! fast :fast-2)
      (reset! slow :slow-2)
      (is (= :fast-2 (h/result a)))
      (is (= :slow-2 (h/result b)))
      (is (= :fast-1 (h/result r)))
      (is (= :fast-1 (h/result outer)))
      (is (= [[:fast-1 false]] @seen))
      (finally (stop) (keep-a) (keep-b)))))

(deftest explicit-await-any-remains-reactive
  (let [s (core/signal 1)
        r (spin (core/await-any [(spin (:new (track s))) (core/deferred)]))
        seen (atom []) stop (core/observe! r #(swap! seen conj [%1 %2]))]
    (try
      (is (= 1 (h/result r)))
      (reset! s 2)
      (is (= 2 (h/result r)))
      (is (= [[1 false] [2 false]] @seen))
      (finally (stop)))))

(deftest test-accumulate-is-reactive
  (let [s (core/signal 0) a (comb/accumulate s iv/merge-intervals) runs (atom 0)
        outer (spin (let [i (await a)] (swap! runs inc) (:new i)))
        stop (core/observe! outer (fn [_ _]))]
    (try
      (is (= 0 (h/result outer))) (is (= 1 @runs))
      (reset! s 1)
      (is (= 1 (h/result outer))) (is (= 2 @runs))
      (finally (stop)))))

(deftest test-outer-track-creates-new-parallel
  (let [s (core/signal 2) runs (atom 0)
        outer (spin (let [m (:new (track s))]
                      (swap! runs inc)
                      (await (comb/parallel (spin (* 10 m)) (spin (* 20 m))))))
        stop (core/observe! outer (fn [_ _]))]
    (try
      (is (= [20 40] (h/result outer))) (is (= 1 @runs))
      (reset! s 3)
      (is (= [30 60] (h/result outer))) (is (= 2 @runs))
      (finally (stop)))))

(deftest test-await-chain-propagates-reactivity
  (let [s (core/signal 0) order (atom [])
        a (spin (let [v (:new (track s))] (swap! order conj :a) v))
        b (spin (let [v (await a)] (swap! order conj :b) (* 2 v)))
        c (spin (let [v (await b)] (swap! order conj :c) (* 3 v)))
        stop (core/observe! c (fn [_ _]))]
    (try
      (is (= [0 0 0] (mapv h/result [a b c])))
      (reset! order []) (swap! s inc)
      (is (= [1 2 6] (mapv h/result [a b c])))
      (is (= [:a :b :c] @order))
      (finally (stop)))))

(deftest test-accumulate-merges-intervals
  (let [s (core/signal []) a (comb/accumulate s iv/merge-intervals)
        outer (spin (let [i (await a)] {:new (:new i) :old (:old i) :deltas (:deltas i)}))
        stop (core/observe! outer (fn [_ _]))]
    (try
      (is (= [] (:new (h/result outer))))
      (ic/swap-recording-deltas! s conj :a)
      (is (= [:a] (:new (h/result outer))))
      ;; the accumulation starts at the first track, which has no baseline,
      ;; so its merged deltas stay unknown (typed interval contract)
      (is (nil? (:old (h/result outer))))
      (is (nil? (:deltas (h/result outer))))
      (ic/swap-recording-deltas! s conj :b)
      (is (= [:a :b] (:new (h/result outer))))
      (finally (stop)))))

(deftest test-parallel-pure-children-one-shot
  ;; observed: demand keeps outer non-idle, so its dep edges keep `parallel`
  ;; and the children live across the reads (an idle outer would depend on
  ;; the dropped `parallel` handle, see the next test)
  (let [runs (atom 0) outer (spin (swap! runs inc) (await (comb/parallel (spin (+ 1 2)) (spin (* 3 4)))))
        stop (core/observe! outer (fn [_ _]))]
    (try
      (dotimes [_ 3] (is (= [3 12] (h/result outer))))
      (is (= 1 @runs))
      (finally (stop)))))

(deftest an-idle-cache-is-reused-while-its-debtor-is-retained
  ;; spec §3.2-3.4: an idle computation retains none of its debtors; its
  ;; result is validated from (debtor, version) at the next demand. A debtor
  ;; its body created is kept by its handle alone: held, the second read
  ;; reuses the cache (also across a GC); released, Rule R removes it and the
  ;; read reruns the body (a fresh `parallel` and fresh children)
  (doseq [[label release? runs-after] [[:held false 1] [:released true 2]]]
    (let [runs (atom 0)
          p (atom nil)
          outer (spin (swap! runs inc)
                      (let [par (comb/parallel (spin (+ 1 2)) (spin (* 3 4)))]
                        (reset! p par)
                        (await par)))]
      (is (= [3 12] (h/result outer)))
      (when release? (core/release! @p))
      (System/gc)
      (is (= [3 12] (h/result outer)))
      (is (= runs-after @runs) (name label))
      (is (some? @p) "the held handle is reachable until here"))))

(deftest parallel-follows-a-child-back-to-its-first-value
  (let [s (core/signal 1) outer (spin (await (comb/parallel (spin (:new (track s))) (spin :other))))
        stop (core/observe! outer (fn [_ _]))]
    (try
      (is (= [1 :other] (h/result outer)))
      (reset! s 2) (is (= [2 :other] (h/result outer)))
      (reset! s 1) (is (= [1 :other] (h/result outer)))
      (finally (stop)))))

(deftest parallel-recovers-from-a-child-error-with-current-values
  (let [a (core/signal 1) b (core/signal :x)
        p (comb/parallel (spin (:new (track a)))
                         (spin (let [v (:new (track b))] (if (= v :boom) (throw (ex-info "boom" {})) v))))
        outer (spin (try (await p) (catch Exception _ :failed)))
        stop (core/observe! outer (fn [_ _]))]
    (try
      (is (= [1 :x] (h/result outer)))
      (reset! a 2) (is (= [2 :x] (h/result outer)))
      (reset! b :boom) (is (= :failed (h/result outer)))
      (reset! b :x) (is (= [2 :x] (h/result outer)))
      (reset! b :y) (is (= [2 :y] (h/result outer)))
      (finally (stop)))))
