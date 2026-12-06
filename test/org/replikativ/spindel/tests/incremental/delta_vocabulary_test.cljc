(ns org.replikativ.spindel.tests.incremental.delta-vocabulary-test
  "The shallow delta vocabulary (design note §2.2, §6.2 D-V1..D-V5):
   `apply-delta` per op and at the index boundaries, nested paths (Q10),
   round trips, and the D-V3 junction rule in `merge-intervals` and
   `as-interval-with-old` for manual, typed and engine intervals."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [clojure.test.check.clojure-test #?(:clj :refer :cljs :refer-macros) [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop #?@(:cljs [:include-macros true])]
            [org.replikativ.spindel.core :as sp :refer [spin track]]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.incremental :as ic]
            [org.replikativ.spindel.incremental.algebra :as a]
            [org.replikativ.spindel.incremental.deltaable :as d]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.incremental.sequence-algebra :as sa]))

(defn- refusal
  "The ex-data `f` throws, reduced to the D-V1 refusal keys; nil when it
   returns."
  [f]
  (try (f) nil
       (catch #?(:clj Exception :cljs :default) e
         (select-keys (ex-data e) [:type :reason :op]))))

(defn- refused [op] {:type ::sp/invalid :reason :delta :op op})

(defn- apply-all [x ds] (reduce d/apply-delta x ds))

;; ---------------------------------------------------------------------------
;; D-V1, per op and at the boundaries

(deftest vector-index-boundaries
  (let [v [:a :b :c]]
    (testing ":add inserts at 0..count-1, appends at count and beyond, refuses -1"
      (is (= [:x :a :b :c] (d/apply-delta v {:delta :add :path [0] :value :x})))
      (is (= [:a :b :x :c] (d/apply-delta v {:delta :add :path [2] :value :x})))
      (is (= [:a :b :c :x] (d/apply-delta v {:delta :add :path [3] :value :x})))
      (is (= [:a :b :c :x] (d/apply-delta v {:delta :add :path [4] :value :x})))
      (is (= (refused :add) (refusal #(d/apply-delta v {:delta :add :path [-1] :value :x}))))
      (is (= (refused :add) (refusal #(d/apply-delta v {:delta :add :path [:k] :value :x})))))
    (testing ":remove and :update need 0 <= k < count"
      (is (= [:b :c] (d/apply-delta v {:delta :remove :path [0]})))
      (is (= [:a :b] (d/apply-delta v {:delta :remove :path [2]})))
      (is (= [:x :b :c] (d/apply-delta v {:delta :update :path [0] :value :x})))
      (is (= [:a :b :x] (d/apply-delta v {:delta :update :path [2] :value :x})))
      (doseq [op [:remove :update] k [-1 3 4 :k]]
        (is (= (refused op) (refusal #(d/apply-delta v {:delta op :path [k] :value :x})))
            (str op " " k))))
    (testing ":move needs a top-level vector and both indices in [0, count)"
      (is (= [:b :c :a] (d/apply-delta v {:delta :move :from-path [0] :to-path [2]})))
      (is (= [:c :a :b] (d/apply-delta v {:delta :move :from-path [2] :to-path [0]})))
      (doseq [[i j] [[-1 0] [0 -1] [3 0] [0 3] [4 0] [:k 0]]]
        (is (= (refused :move) (refusal #(d/apply-delta v {:delta :move :from-path [i] :to-path [j]})))
            (str [i j])))
      (is (= (refused :move) (refusal #(d/apply-delta v {:delta :move :from-path 0 :to-path [1]}))))
      (is (= (refused :move) (refusal #(d/apply-delta {:a 1} {:delta :move :from-path [0] :to-path [0]}))))
      (is (= (refused :move) (refusal #(d/apply-delta [[1 2]] {:delta :move :from-path [0 0] :to-path [0 1]})))))))

(deftest parent-shapes
  (testing "maps and sets"
    (is (= {:a 1 :b 2} (d/apply-delta {:a 1} {:delta :add :path [:b] :value 2})))
    (is (= {:a 2} (d/apply-delta {:a 1} {:delta :add :path [:a] :value 2})) "a map leaf upserts")
    (is (= {:a 2} (d/apply-delta {:a 1} {:delta :update :path [:a] :value 2})))
    (is (= {:a 2} (d/apply-delta {} {:delta :update :path [:a] :value 2})))
    (is (= {} (d/apply-delta {:a 1} {:delta :remove :path [:a]})))
    (is (= {:a 1} (d/apply-delta {:a 1} {:delta :remove :path [:absent]})) "as dissoc")
    (is (= #{1 2} (d/apply-delta #{1} {:delta :add :path [2] :value 2})))
    (is (= #{} (d/apply-delta #{1} {:delta :remove :path [1]})))
    (is (= #{1} (d/apply-delta #{1} {:delta :remove :path [3]})) "as disj")
    (is (= (refused :update) (refusal #(d/apply-delta #{1} {:delta :update :path [1] :value 2})))))
  (testing "the empty path"
    (is (= [1 2] (d/apply-delta [1] {:delta :add :path [] :value 2})))
    (is (= #{1 2} (d/apply-delta #{1} {:delta :add :path [] :value 2})))
    (is (= (refused :add) (refusal #(d/apply-delta {:a 1} {:delta :add :path [] :value [:b 2]}))))
    (is (= (refused :add) (refusal #(d/apply-delta '(1) {:delta :add :path [] :value 2}))))
    (doseq [c [[1] {:a 1} #{1} '(1)]]
      (is (= (empty c) (d/apply-delta c {:delta :remove :path []}))))
    (is (= (refused :remove) (refusal #(d/apply-delta 7 {:delta :remove :path []}))))
    (doseq [x [7 nil [1] '(1)]]
      (is (= :v (d/apply-delta x {:delta :update :path [] :value :v})))
      (is (= :v (d/apply-delta x {:delta :replace :value :v}))))
    (is (nil? (d/apply-delta [1] {:delta :replace :value nil}))))
  (testing "scalars, nil and lists are not parents"
    (doseq [op [:add :remove :update] c [7 nil '(1 2) "ab"]]
      (is (= (refused op) (refusal #(d/apply-delta c {:delta op :path [0] :value :x})))
          (str op " " (pr-str c)))))
  (testing "malformed deltas"
    (is (= (refused :frobnicate) (refusal #(d/apply-delta [1] {:delta :frobnicate :path [0]}))))
    (is (= (refused nil) (refusal #(d/apply-delta [1] {:path [0] :value 1}))))
    (is (= (refused nil) (refusal #(d/apply-delta [1] :clear))))
    (is (= (refused :add) (refusal #(d/apply-delta [1] {:delta :add :path '(0) :value 1}))))
    (is (= (refused :remove) (refusal #(d/apply-delta {:a 1} {:delta :remove :path :a})))))
  (testing "a refusal is the typed invalid condition"
    (let [e (try (d/apply-delta [] {:delta :remove :path [0]})
                 (catch #?(:clj Exception :cljs :default) e e))]
      (is (hs/condition? e :invalid)))))

(deftest nested-paths-q10
  (testing "the decided examples"
    (is (= {:xs [1 :v 2]} (d/apply-delta {:xs [1 2]} {:delta :add :path [:xs 1] :value :v})))
    (is (= {:xs [1 :v]} (d/apply-delta {:xs [1 2]} {:delta :update :path [:xs 1] :value :v})))
    (is (= (refused :add) (refusal #(d/apply-delta {} {:delta :add :path [:a :b] :value 1})))))
  (testing "the single-level rule at the parent"
    (is (= {:xs [1 2 :v]} (d/apply-delta {:xs [1 2]} {:delta :add :path [:xs 2] :value :v})))
    (is (= {:xs [1 2 :v]} (d/apply-delta {:xs [1 2]} {:delta :add :path [:xs 9] :value :v})))
    (is (= {:xs [2]} (d/apply-delta {:xs [1 2]} {:delta :remove :path [:xs 0]})))
    (is (= [{:a 2 :b 3}] (d/apply-delta [{:a 2}] {:delta :add :path [0 :b] :value 3})))
    (is (= {:s #{1 2}} (d/apply-delta {:s #{1}} {:delta :add :path [:s 2] :value 2})))
    (is (= {:m {:n {}}} (d/apply-delta {:m {:n {:k 1}}} {:delta :remove :path [:m :n :k]})))
    (is (= (refused :remove) (refusal #(d/apply-delta {:xs [1 2]} {:delta :remove :path [:xs 2]}))))
    (is (= (refused :update) (refusal #(d/apply-delta {:s #{1}} {:delta :update :path [:s 1] :value 2})))))
  (testing "every intermediate must be addressable"
    (doseq [[coll path] [[{} [:a :b]] [{:a nil} [:a :b]] [{:a 7} [:a :b]] [{:a #{1}} [:a 1 :b]]
                         [[[1]] [1 0]] [[[1]] [-1 0]] [{:a {}} [:a :b :c]]]
            op [:add :remove :update]]
      (is (= (refused op) (refusal #(d/apply-delta coll {:delta op :path path :value :x})))
          (str op " " (pr-str coll) " " path)))))

(deftest wrappers-apply-through-their-own-ops
  (let [w (d/apply-delta (d/deltaable-vector [:a :b :c]) {:delta :add :path [1] :value :x})]
    (is (d/deltaable? w))
    (is (= [:a :x :b :c] (d/unwrap-deltaable w)))
    (is (= [{:delta :add :path [1] :value :x}] (d/get-deltas w))))
  (let [w (d/apply-delta (d/deltaable-vector [:a :b :c]) {:delta :move :from-path [0] :to-path [2]})]
    (is (= [:b :c :a] (d/unwrap-deltaable w)))
    (is (= [{:delta :move :from-path [0] :to-path [2] :value :a}] (d/get-deltas w))))
  (let [w (d/apply-delta (d/deltaable-vector [:a :b :c]) {:delta :remove :path [1]})]
    (is (= [:a :c] (d/unwrap-deltaable w)))
    (is (= [{:delta :remove :path [1] :old-value :b}] (d/get-deltas w))))
  (testing "the same input rules"
    (let [w (d/deltaable-vector [:a])]
      (doseq [[op dl] [[:add {:delta :add :path [-1] :value 1}]
                       [:remove {:delta :remove :path [1]}]
                       [:move {:delta :move :from-path [0] :to-path [1]}]]]
        (is (= (refused op) (refusal #(d/apply-delta w dl))))
        (is (= [] (d/get-deltas w)) "no change"))
      (is (= (refused :update) (refusal #(d/apply-delta (d/deltaable-set #{1}) {:delta :update :path [1] :value 2})))))))

;; ---------------------------------------------------------------------------
;; Round trips

(def ^:private gen-value
  (gen/one-of [gen/small-integer gen/keyword (gen/return nil)
               (gen/vector gen/small-integer 0 4) (gen/map gen/keyword gen/small-integer {:max-elements 4})
               (gen/set gen/small-integer {:max-elements 4}) (gen/list gen/small-integer)]))

(defspec as-interval-with-old-deltas-replay 200
  (prop/for-all [old gen-value new gen-value]
                (let [i (iv/as-interval-with-old (iv/interval old) new)]
                  (= new (apply-all old (iv/get-deltas i))))))

(def ^:private gen-steps (gen/vector (gen/tuple (gen/choose 0 9) gen/small-integer gen/small-integer) 0 12))

(defn- vector-step [w [op x y]]
  (let [n (count w) i (when (pos? n) (mod x n)) j (when (pos? n) (mod y n))]
    (case (if (pos? n) (mod op 6) (mod op 2))
      0 (conj w x)
      1 (d/insert-at w (mod x (inc n)) y)
      2 (assoc w i y)
      3 (pop w)
      4 (d/remove-at w i)
      5 (d/move-to w i j))))

(defn- map-step [w [op x y]]
  (case (mod op 3)
    0 (assoc w (keyword (str "k" (mod x 4))) y)
    1 (dissoc w (keyword (str "k" (mod x 4))))
    2 (assoc w (keyword (str "k" (mod y 4))) x)))

(defn- set-step [w [op x _]]
  (if (even? op) (conj w (mod x 5)) (disj w (mod x 5))))

(defn- round-trip?
  "Every op the wrapper records replays to its value on the plain start and
   on a fresh wrapper of it."
  [wrap step start steps]
  (let [w (reduce step (wrap start) steps)
        ds (d/get-deltas w)
        replayed (apply-all (wrap start) ds)]
    (and (= (d/unwrap-deltaable w) (apply-all start ds))
         (d/deltaable? replayed)
         (= (d/unwrap-deltaable w) (d/unwrap-deltaable replayed)))))

(defspec vector-wrapper-ops-round-trip 200
  (prop/for-all [start (gen/vector gen/small-integer 0 5) steps gen-steps]
                (round-trip? d/deltaable-vector vector-step start steps)))

(defspec map-wrapper-ops-round-trip 200
  (prop/for-all [start (gen/map (gen/elements [:k0 :k1 :k2 :k3]) gen/small-integer) steps gen-steps]
                (round-trip? d/deltaable-map map-step start steps)))

(defspec set-wrapper-ops-round-trip 200
  (prop/for-all [start (gen/set (gen/choose 0 4)) steps gen-steps]
                (round-trip? d/deltaable-set set-step start steps)))
