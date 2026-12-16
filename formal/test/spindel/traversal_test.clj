(ns spindel.traversal-test
  (:require [clojure.test :refer [deftest is]]
            [spindel.traversal :as t]
            [spindel.trust :as trust]
            [spindel.proof.traversal]))

(defn- exercise [rows quota groups staged?]
  (let [seen (atom [])
        pull (fn [i]
               (swap! seen conj i)
               (t/->Pull (nth rows i) (inc i) (+ 100 i)))
        row (partial (if staged? t/staged-row t/direct-row) odd? inc)
        step (partial t/walk-step pull row)
        start (t/->Walk 0 quota nil nil nil)
        result (if staged?
                 (t/walk-run step (t/walk-flatten groups) start)
                 (t/walk-groups step groups start))]
    [@seen result]))

(deftest ordered-demand
  (doseq [sizes [[8] [0 2 0 6] [1 1 1 1 1 1 1 1]]
          end [[1 41] [2 42] [3]]
          quota [0 1 2 3]]
    (let [rows [[0 2] [0 3] [0 5] end]
          groups (mapv #(repeat % 0) sizes)
          [seen w :as ref] (exercise rows quota groups true)]
      (is (= ref (exercise rows quota groups false)))
      (is (= (range (nth [0 2 3 4] quota)) seen))
      (is (= (reverse (take quota [4 6])) (vec (:output w))))
      (is (= (reverse (take (count seen) rows)) (map :reply (:history w))))
      (is (= (when (= 3 quota) end) (:stop w))))))

(deftest finite-fuel-on-an-infinite-rejecting-source
  (let [seen (atom [])
        pull (fn [i] (swap! seen conj i) (t/->Pull [0 2] (inc i) i))
        step (partial t/walk-step pull (partial t/direct-row odd? inc))
        w (t/walk-groups step [(range 32) [] (range 33)] (t/->Walk 0 1 nil nil nil))]
    (is (= (range 65) @seen))
    (is (= [65 1 nil] ((juxt :cursor :quota :stop) w)))
    (is (empty? (:output w)))))

(deftest traversal-trust
  (doseq [theorem '[walk-refinement partial-refinement private-page-refinement reducer-retry source-retry walk-no-demand walk-no-restart]]
    (is (empty? (trust/audit theorem)) (str theorem))))

(deftest first-failure-stops-the-current-batch
  (doseq [row [t/staged-partial t/direct-partial]
          fail-predicate? [true false]]
    (let [seen (atom [])
          pull (fn [i] (t/->Pull [0 i] (inc i) i))
          pred (fn [x] (swap! seen conj [:pred x])
                 (cond (zero? x) [0] fail-predicate? [2 41] :else [1]))
          project (fn [x] (swap! seen conj [:project x]) [1 42])
          step (partial t/walk-step pull (partial row pred project))
          w (t/walk-groups step [(range 32) (range 32)] (t/->Walk 0 10 nil nil nil))]
      (is (= (cond-> [[:pred 0] [:pred 1]] (not fail-predicate?) (conj [:project 1])) @seen))
      (is (= [2 (if fail-predicate? 41 42)] (:stop w)))
      (is (= 2 (:cursor w))))))
