(ns multiverse.maze
  (:require [org.replikativ.spindel.core :as s]))

(def board
  ["#####################"
   "#S....A....#....E...#"
   "#.###.###..#.###.##.#"
   "#...#...#..B.#......#"
   "###.###.##.#.#.####.#"
   "#.....#....#.#....#.#"
   "#.###.####.#.####.#.#"
   "#...#...C..#......#.#"
   "#.#.###.##.#####.##.#"
   "#.#.....#....D......#"
   "#####################"])

(def period 5)
(def start [1 1])
(def exit [16 1])
(def gate-tiles #{\A \B \C \D \E})

(defn tile [[x y]] (get-in board [y x]))

(def gate-index
  (into {} (map-indexed (fn [i c] [c i]) [\A \B \C \D \E])))

(defn schedule [seed candidate]
  ;; A permutation of the 5^5 schedules. The stride is coprime to 3125.
  (loop [code (mod (+ seed (* 137 candidate)) 3125) phases []]
    (if (= 5 (count phases))
      phases
      (recur (quot code period) (conj phases (mod code period))))))

(def ^:private width (count (first board)))
(def ^:private cell-count (* width (count board)))

(defn- cell-id [[x y]] (+ x (* width y)))
(defn- coordinates [cell] [(rem cell width) (quot cell width)])

(def ^:private exits
  ;; Preserve the move order used to break equal-length route ties.
  (mapv (fn [id]
          (let [[x y :as cell] (coordinates id)]
            (into []
                  (keep (fn [destination]
                          (let [c (tile destination)]
                            (when (and c (not= c \#))
                              [(cell-id destination)
                               (when-not (= destination cell) (gate-index c))]))))
                  [[(inc x) y] [x (inc y)] [(dec x) y] [x (dec y)] cell])))
        (range cell-count)))

(defn shortest-route
  "Breadth-first search over (cell, clock phase). Each move or wait costs one turn."
  [phases]
  (let [capacity (* cell-count period)
        queue #?(:clj (int-array capacity) :cljs (js/Int32Array. capacity))
        previous #?(:clj (int-array capacity) :cljs (js/Int32Array. capacity))
        initial (* (cell-id start) period)
        goal (cell-id exit)]
    (aset queue 0 (int initial))
    ;; Zero means unseen. The other entries are predecessor IDs plus one.
    (aset previous initial (int (inc initial)))
    (loop [head 0 tail 1]
      (when (< head tail)
        (let [state (aget queue head)
              cell (quot state period)]
          (if (= cell goal)
            (let [route (loop [node state route ()]
                          (let [route (conj route (coordinates (quot node period)))]
                            (if (= node initial)
                              (vec route)
                              (recur (dec (aget previous node)) route))))]
              {:route route :turns (dec (count route)) :expanded (inc head)})
            (let [phase (rem (inc state) period)
                  moves (nth exits cell)
                  next-tail (loop [i 0 tail tail]
                              (if (= i (count moves))
                                tail
                                (let [[destination gate] (nth moves i)
                                      next-state (+ (* destination period) phase)]
                                  (if (and (zero? (aget previous next-state))
                                           (or (nil? gate) (= phase (nth phases gate))))
                                    (do
                                      (aset previous next-state (int (inc state)))
                                      (aset queue tail (int next-state))
                                      (recur (inc i) (inc tail)))
                                    (recur (inc i) tail)))))]
              (recur (inc head) next-tail))))))))

(defn model [world phases]
  (mapv #(s/signal world %) phases))

(defn- read-phase [signal]
  #?(:clj (s/value signal)
     :cljs (let [result (volatile! ::pending)]
             ;; Live signals settle immediately when read from the browser host.
             (s/value-async signal (fn [value error?]
                                     (vreset! result (if error? value [value]))))
             (if (vector? @result)
               (first @result)
               (if (= ::pending @result)
                 (throw (ex-info "Expected a live gate signal" {}))
                 (throw @result))))))

(defn read-phases [signals]
  (mapv read-phase signals))

(defn fork-candidate [parent signals]
  (let [world (s/fork! parent {:mergeable? true})]
    {:world world :signals (mapv #(s/in-world world %) signals)}))

(defn evaluate! [{:keys [signals]} phases]
  (doseq [[signal value current] (map vector signals phases (read-phases signals))
          :when (not= value current)]
    (s/write! signal value))
  (let [actual (read-phases signals)]
    (assoc (shortest-route actual) :phases actual)))

(defn publish!
  ([parent candidate] (publish! parent candidate nil))
  ([parent {:keys [world]} opts]
   (s/seal! world)
   (s/merge! parent world opts)))
