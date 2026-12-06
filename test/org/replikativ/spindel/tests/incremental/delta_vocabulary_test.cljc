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

;; ---------------------------------------------------------------------------
;; D-V3, the junction rule

(deftest equal-junctions-do-not-carry-deltas
  (testing "the list/vector counterexample"
    (let [leg1 (iv/interval [] (list 1) [{:delta :replace :value (list 1)}])
          leg2 (iv/interval [1] [1 2] [{:delta :add :path [1] :value 2}])
          m (iv/merge-intervals leg1 leg2)]
      (is (= (list 1) [1]) "the junction is equal")
      (is (nil? (iv/get-deltas m)))
      (is (= [] (iv/get-old m)))
      (is (= [1 2] (iv/get-new m)))
      (is (= (refused :add) (refusal #(apply-all [] (into (iv/get-deltas leg1) (iv/get-deltas leg2)))))
          "the composition the rule refuses does not apply")
      (let [i (iv/as-interval-with-old leg1 leg2)]
        (is (not (identical? leg2 i)))
        (is (= [1 2] (apply-all (iv/get-new leg1) (iv/get-deltas i)))))))
  (testing "manual intervals: identical junction keeps deltas, equal does not"
    (let [mid [1]
          leg1 (iv/interval [] mid [{:delta :add :path [0] :value 1}])
          leg2 (iv/interval mid [1 2] [{:delta :add :path [1] :value 2}])
          equal (iv/interval (into [] [1]) [1 2] [{:delta :add :path [1] :value 2}])]
      (is (= [{:delta :add :path [0] :value 1} {:delta :add :path [1] :value 2}]
             (iv/get-deltas (iv/merge-intervals leg1 leg2))))
      (is (identical? leg2 (iv/as-interval-with-old leg1 leg2)))
      (is (= mid (iv/get-old equal)))
      (is (nil? (iv/get-deltas (iv/merge-intervals leg1 equal))))
      (is (not (identical? equal (iv/as-interval-with-old leg1 equal))))
      (testing "unknown is absorbing"
        (is (nil? (iv/get-deltas (iv/merge-intervals (iv/merge-intervals leg1 equal)
                                                     (iv/interval [1 2] [1 2] []))))))))
  (testing "typed intervals follow the same rule"
    (let [alg sa/sequence-algebra
          mid [1 2]
          leg1 (iv/typed-interval alg [1] mid (a/state-diff alg [1] mid))
          leg2 (iv/typed-interval alg mid [1 2 3] (a/state-diff alg mid [1 2 3]))
          equal (iv/typed-interval alg (into [] mid) [1 2 3] (a/state-diff alg mid [1 2 3]))]
      (is (some? (iv/get-deltas (iv/merge-intervals leg1 leg2))))
      (is (nil? (iv/get-deltas (iv/merge-intervals leg1 equal))))
      (is (identical? leg2 (iv/as-interval-with-old leg1 leg2)))
      (let [i (iv/as-interval-with-old leg1 equal)]
        (is (not (identical? equal i)))
        (is (nil? (iv/get-deltas i)) "a sequence fallback cannot establish the shapes")
        (is (= [1 2 3] (iv/get-new i)))))))

(deftest the-shape-premise
  ;; a leg [] -> [1] that claims a replace by (list 1): the = verifier
  ;; accepts it, the identical junction lets its deltas cross, and the
  ;; replay is refused rather than misapplied
  (let [mid [1]
        leg1 (iv/interval [] mid [{:delta :replace :value (list 1)}])
        leg2 (iv/interval mid [1 2] [{:delta :add :path [1] :value 2}])
        m (iv/merge-intervals leg1 leg2)]
    (is (= mid (apply-all [] (iv/get-deltas leg1))) "the = verifier accepts the lie")
    (is (= 2 (count (iv/get-deltas m))))
    (is (= (refused :add) (refusal #(apply-all [] (iv/get-deltas m)))))))

(deftest the-token-is-provenance
  (let [i (iv/source-interval 1 2 [] 3 4 1 2 3)
        j (iv/source-interval 1 2 [] 5 6 9 9 9)
        k (iv/interval 1 2 [])]
    (is (= i j k))
    (is (= (hash i) (hash j) (hash k)))
    (is (= (pr-str i) (pr-str (iv/source-interval 1 2 [] 3 4 7 7 7))))
    (is (= ::none (get i :src ::none)))
    (is (= (iv/commit i) (iv/commit j)))
    (testing "commit keeps the token: it composes with the next delivery"
      (let [c (iv/commit (iv/source-interval [] [1] [{:delta :add :path [0] :value 1}] 3 4 1 2 3))
            nx (iv/source-interval [1] [1 2] [{:delta :add :path [1] :value 2}] 4 5 1 2 3)]
        (is (= [{:delta :add :path [1] :value 2}] (iv/get-deltas (iv/merge-intervals c nx))))))
    (testing "an equal token with meeting versions carries deltas across equal values"
      (let [a (iv/source-interval [] [1] [{:delta :add :path [0] :value 1}] 3 4 1 2 3)
            b (iv/source-interval (into [] [1]) [1 2] [{:delta :add :path [1] :value 2}] 4 5 1 2 3)
            other-world (iv/source-interval (into [] [1]) [1 2] [{:delta :add :path [1] :value 2}] 4 5 1 2 4)
            gap (iv/source-interval (into [] [1]) [1 2] [{:delta :add :path [1] :value 2}] nil 5 1 2 3)]
        (is (= 2 (count (iv/get-deltas (iv/merge-intervals a b)))))
        (is (nil? (iv/get-deltas (iv/merge-intervals a other-world))))
        (is (nil? (iv/get-deltas (iv/merge-intervals a gap))))
        (is (= 5 (:version (iv/merge-intervals a b))))
        (is (= 3 (:old-version (iv/merge-intervals a b))))))
    (testing "manual and engine legs do not compose, even on an identical junction"
      (let [mid [1]
            e (iv/source-interval [] mid [{:delta :add :path [0] :value 1}] 3 4 1 2 3)
            manual (iv/interval mid [1 2] [{:delta :add :path [1] :value 2}])]
        (is (nil? (iv/get-deltas (iv/merge-intervals e manual))))
        (is (nil? (iv/get-deltas (iv/merge-intervals manual (iv/source-interval mid [1 2] [] 4 5 1 2 3)))))
        (is (not (identical? manual (iv/as-interval-with-old e manual))))))))

(deftest known-empty-and-unknown
  (is (iv/no-change? (iv/interval [1] [1] [])))
  (is (false? (iv/no-change? (iv/interval [1] [1] nil))))
  (is (false? (iv/no-change? (iv/interval [1] [1]))))
  (is (= [1] (apply-all [1] (iv/get-deltas (iv/interval [1] [1] [])))))
  (is (nil? (iv/get-deltas (iv/merge-intervals (iv/interval [1] [1] nil) (iv/unchanged [1]))))))

;; ---------------------------------------------------------------------------
;; Engine intervals

(defn- deliveries
  "Runs `f` with [signal deliveries] in a fresh world: deliveries collects
   every interval a computation tracking the signal (initially `init`)
   returns."
  [init f]
  (let [w (sp/world {:slice-ms 0})]
    (try
      (sp/with-world w
        (let [s (sp/signal init)
              out (atom [])
              stop (sp/observe! (spin (track s)) (fn [i _] (swap! out conj i)))]
          (try (f s out) (finally (stop)))))
      (finally (sp/release-world! w)))))

(deftest engine-legs-compose
  (deliveries []
              (fn [s out]
                (dotimes [n 3] (ic/swap-recording-deltas! s conj n))
                (let [[_ l1 l2 l3] @out
                      m (reduce iv/merge-intervals [l1 l2 l3])]
                  (is (= [] (iv/get-old m)))
                  (is (= [0 1 2] (iv/get-new m)))
                  (is (= (into [] cat (map iv/get-deltas [l1 l2 l3])) (iv/get-deltas m)))
                  (is (= [0 1 2] (apply-all [] (iv/get-deltas m))))
                  (is (identical? l2 (iv/as-interval-with-old l1 l2)))
                  (is (identical? (iv/get-new l1) (iv/get-old l2))
                      "a track edge's old endpoint is the value it delivered")))))

(deftest a-lying-swap-deltas-keeps-its-claim
  (deliveries [1]
              (fn [s out]
                (sp/swap-deltas! s (fn [_] [[1 2] [{:delta :add :path [0] :value 9}]]))
                (let [i (peek @out)]
                  (is (= [{:delta :add :path [0] :value 9}] (iv/get-deltas i)))
                  (is (= [1 2] (iv/get-new i)))
                  (is (not= (iv/get-new i) (apply-all (iv/get-old i) (iv/get-deltas i)))
                      "a verifying consumer detects the mismatch")))))

#?(:clj
   (deftest divergent-forks-do-not-compose
     ;; parent and child write the same value from the same version: the
     ;; versions and endpoints meet, the worlds differ
     (let [root (sp/world {:slice-ms 0})]
       (try
         (let [s (sp/signal root [])
               c (sp/with-world root (spin (track s)))
               parent (atom [])
               stop (sp/observe! c (fn [i _] (swap! parent conj i)))
               child (sp/fork! root)
               cs (sp/in-world child s)
               kids (atom [])
               cstop (sp/observe! (sp/in-world child c) (fn [i _] (swap! kids conj i)))]
           (try
             (ic/swap-recording-deltas! s conj :a)
             (ic/swap-recording-deltas! cs conj :a)
             (ic/swap-recording-deltas! cs conj :b)
             (let [p (peek @parent)
                   k (peek @kids)]
               (is (= [:a] (iv/get-new p) (iv/get-old k)))
               (is (= (:version p) (:old-version k)))
               (is (some? (iv/get-deltas p)))
               (is (some? (iv/get-deltas k)))
               (is (nil? (iv/get-deltas (iv/merge-intervals p k))))
               (is (= [:a :b] (iv/get-new (iv/merge-intervals p k)))))
             (finally (cstop) (stop) (sp/release-world! child))))
         (finally (sp/release-world! root))))))

;; ---------------------------------------------------------------------------
;; Review of #452

(deftest a-missing-value-is-refused
  ;; D-V1 requires :value on :add, :update and :replace; nil is a value
  (doseq [[c dls] [[[:keep] [{:delta :replace} {:delta :add :path []} {:delta :add :path [0]}
                             {:delta :update :path []} {:delta :update :path [0]}]]
                   [{:a 1} [{:delta :add :path [:b]} {:delta :update :path [:a]}]]
                   [#{1} [{:delta :add :path [2]} {:delta :add :path []}]]
                   [{:xs [1]} [{:delta :add :path [:xs 0]} {:delta :update :path [:xs 0]}]]]
          c [c (d/wrap-deltaable c)]
          dl dls]
    (is (= (refused (:delta dl)) (refusal #(d/apply-delta c dl))) (str (pr-str c) " " dl)))
  (testing "an explicit nil applies"
    (is (nil? (d/apply-delta [:keep] {:delta :replace :value nil})))
    (is (nil? (d/apply-delta [:keep] {:delta :update :path [] :value nil})))
    (is (= [nil :keep] (d/apply-delta [:keep] {:delta :add :path [0] :value nil})))
    (is (= [nil] (d/unwrap-deltaable (d/apply-delta (d/deltaable-vector [:keep]) {:delta :update :path [0] :value nil}))))
    (is (= {:a nil} (d/unwrap-deltaable (d/apply-delta (d/deltaable-map {:a 1}) {:delta :update :path [:a] :value nil}))))
    (is (= #{nil 1} (d/unwrap-deltaable (d/apply-delta (d/deltaable-set #{1}) {:delta :add :path [nil] :value nil}))))))

(defn- persistent-vector? [x]
  (instance? #?(:clj clojure.lang.PersistentVector :cljs cljs.core/PersistentVector) x))

(deftest vector-edits-build-fresh-vectors
  ;; a subvector result keeps its backing vector, and with it the removed
  ;; element, alive
  (doseq [v [[0 1 2 3] (subvec [9 0 1 2 3 9] 1 5)]]
    (doseq [k (range 4)]
      (is (persistent-vector? (d/apply-delta v {:delta :remove :path [k]})) (str :remove k))
      (is (persistent-vector? (d/apply-delta v {:delta :add :path [k] :value :x})) (str :add k))
      (is (persistent-vector? (d/apply-delta v {:delta :move :from-path [k] :to-path [(- 3 k)]})) (str :move k)))
    (is (= [0 1 3] (d/apply-delta v {:delta :remove :path [2]})))
    (is (= [0 1 2] (d/apply-delta v {:delta :remove :path [3]}))))
  #?(:clj
     (let [[r ref] ((fn [] (let [o (byte-array 1000000)]
                             [(d/apply-delta [:keep o] {:delta :remove :path [1]})
                              (java.lang.ref.WeakReference. o)])))]
       (loop [n 0] (when (and (< n 50) (.get ^java.lang.ref.WeakReference ref)) (System/gc) (Thread/sleep 10) (recur (inc n))))
       (is (nil? (.get ^java.lang.ref.WeakReference ref)) "the removed element is not retained")
       (is (= [:keep] r)))))

(deftest clearing-a-wrapper-keeps-its-log
  (doseq [[w v] [[(conj (d/deltaable-vector [1]) 2) [1]]
                 [(assoc (d/deltaable-map {:a 1}) :b 2) {:a 1}]
                 [(conj (d/deltaable-set #{1}) 2) #{1}]
                 [(d/deltaable-vector [1]) [1]]]]
    (let [r (d/apply-delta w {:delta :remove :path []})]
      (is (d/deltaable? r))
      (is (empty? (d/unwrap-deltaable r)))
      (is (= (conj (d/get-deltas w) {:delta :remove :path []}) (d/get-deltas r)))
      (is (= (d/unwrap-deltaable r) (apply-all v (d/get-deltas r))) (pr-str v))))
  (testing "a recording wrapper (a source update) replays too"
    (deliveries [1 2]
                (fn [s out]
                  (ic/swap-recording-deltas! s #(d/apply-delta (conj % 3) {:delta :remove :path []}))
                  (let [i (peek @out)]
                    (is (= [] (iv/get-new i)))
                    (is (= [] (apply-all (iv/get-old i) (iv/get-deltas i)))))))))

(deftest typed-fallbacks-keep-shapes
  ;; an equal endpoint of another shape is not a no-op for the consumer
  (let [prev (iv/typed-interval a/scalar-algebra 0 (list 1) (a/state-diff a/scalar-algebra 0 (list 1)))]
    (doseq [cur [(iv/typed-interval a/scalar-algebra 0 [1] (a/state-diff a/scalar-algebra 0 [1]))
                 (iv/typed-interval a/scalar-algebra [1])]]
      (let [i (iv/as-interval-with-old prev cur)]
        (is (false? (iv/no-change? i)))
        (is (vector? (a/apply-deltas a/scalar-algebra (iv/get-new prev) (iv/get-deltas i)))))))
  (let [alg sa/sequence-algebra
        prev (iv/typed-interval alg [] [(list 1)] (a/state-diff alg [] [(list 1)]))
        i (iv/as-interval-with-old prev (iv/typed-interval alg [[1]]))]
    (is (false? (iv/no-change? i)))
    (is (nil? (iv/get-deltas i)) "unknown: the sequence diff cannot establish the shape"))
  (testing "an identical endpoint still certifies no change"
    (let [x [1]
          prev (iv/typed-interval a/scalar-algebra 0 x (a/state-diff a/scalar-algebra 0 x))]
      (is (iv/no-change? (iv/as-interval-with-old prev (iv/typed-interval a/scalar-algebra x)))))))

(defrecord Rec [a])

(deftest clearing-needs-an-empty-value
  (is (= (refused :remove) (refusal #(d/apply-delta (->Rec 1) {:delta :remove :path []}))))
  (is (= (refused :remove) (refusal #(d/apply-delta (first {:a 1}) {:delta :remove :path []}))))
  (is (= {:xs {}} (d/apply-delta {:xs {:a 1}} {:delta :update :path [:xs] :value {}}))))
