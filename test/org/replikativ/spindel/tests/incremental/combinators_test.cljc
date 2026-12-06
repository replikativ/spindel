(ns org.replikativ.spindel.tests.incremental.combinators-test
  "The stateless combinators of `incremental` (phase-d design §4.2),
   ported from `incremental/combinator_test.cljc`.

   Each output is the transformation of the input interval's endpoints
   under the parameters of the call: `:new` from the input's new value,
   `:old` from its old value, `:deltas` the output algebra's state-diff
   between them. So (Value) `:new` is a pure function of the input's `:new`
   and the parameters, and (Soundness) `:deltas` applied to `:old` gives
   `:new`. The old suite's cache cases change meaning: there is no cache, so
   two calls never share state, and the no-change answer is computed, not
   short-circuited."
  #?(:clj
     (:require [clojure.test :refer [deftest is testing]]
               [clojure.test.check.clojure-test :refer [defspec]]
               [clojure.test.check.generators :as gen]
               [clojure.test.check.properties :as prop]
               [org.replikativ.spindel.incremental.algebra :as a]
               [org.replikativ.spindel.incremental.interval :as iv]
               [org.replikativ.spindel.incremental.sequence-algebra :as sa]
               [org.replikativ.spindel.incremental :as ic])
     :cljs
     (:require [cljs.test :refer-macros [deftest is testing]]
               [clojure.test.check.clojure-test :refer-macros [defspec]]
               [clojure.test.check.generators :as gen]
               [clojure.test.check.properties :as prop :include-macros true]
               [org.replikativ.spindel.incremental.algebra :as a]
               [org.replikativ.spindel.incremental.interval :as iv]
               [org.replikativ.spindel.incremental.sequence-algebra :as sa]
               [org.replikativ.spindel.incremental :as ic])))

(defn- sound?
  "Whether the output's deltas take its :old to its :new."
  [algebra r]
  (= (iv/get-new r) (a/apply-deltas algebra (iv/get-old r) (iv/get-deltas r))))

;; =============================================================================
;; One per combinator
;; =============================================================================

(deftest imap-basics
  (let [r (ic/imap #(* 2 %) (iv/interval [1 2 3]))]
    (is (= [2 4 6] (iv/get-new r)))
    (is (= sa/sequence-algebra (:algebra r)))
    (is (nil? (iv/get-old r)) "no old input, no old output")
    (is (nil? (iv/get-deltas r)) "no old, no deltas")))

(deftest imap-state-diff-soundness
  (let [r (ic/imap inc (iv/interval [1 2 3] [1 2 3 4] nil))]
    (is (= [2 3 4] (iv/get-old r)))
    (is (= [2 3 4 5] (iv/get-new r)))
    (is (some? (iv/get-deltas r)))
    (is (sound? sa/sequence-algebra r))))

(deftest ifilter-basics
  (is (= [2 4] (iv/get-new (ic/ifilter even? (iv/interval [1 2 3 4]))))))

(deftest ireduce-basics
  (let [r (ic/ireduce + 0 (iv/interval [1 2 3 4]))]
    (is (= 10 (iv/get-new r)))
    (is (= a/scalar-algebra (:algebra r)))))

(deftest ireduce-scalar-delta-soundness
  (let [r (ic/ireduce + 0 (iv/interval [1 2 3] [1 2 3 4] nil))]
    (is (= 6 (iv/get-old r)))
    (is (= 10 (iv/get-new r)))
    (is (sound? a/scalar-algebra r))))

(deftest plain-and-deltaable-inputs
  (testing "a plain value is an interval with no old"
    (let [r (ic/imap inc [1 2])]
      (is (= [2 3] (iv/get-new r)))
      (is (nil? (iv/get-old r)))))
  (testing "a typed interval (another combinator's output) is read by its endpoints"
    (let [r (ic/imap inc (ic/ifilter odd? (iv/interval [1 2] [1 2 3] nil)))]
      (is (= [2] (iv/get-old r)))
      (is (= [2 4] (iv/get-new r))))))

;; =============================================================================
;; No change: computed from the endpoints, not short-circuited
;; =============================================================================

(deftest unchanged-input-gives-an-unchanged-output
  (let [src (iv/interval [1 2 3 4] [1 2 3 4] [])]
    (doseq [[label algebra r] [["imap" sa/sequence-algebra (ic/imap inc src)]
                               ["ifilter" sa/sequence-algebra (ic/ifilter even? src)]
                               ["ireduce" a/scalar-algebra (ic/ireduce + 0 src)]
                               ["islice" sa/sequence-algebra (ic/islice {:start 0 :end 2} src)]]]
      (testing label
        (is (iv/no-change? r) "old = new and the empty delta")
        (is (sound? algebra r))))))

;; =============================================================================
;; No per-call-site state (the old cache, and its shared-instance bug, are gone)
;; =============================================================================

(deftest old-is-the-transformed-input-old
  (testing "the old suite's address-caching case: :old is the input's old
            transformed, here equal to the earlier call's :new because the
            parameters did not change"
    (let [f (fn [src] (ic/ifilter even? src))
          r1 (f (iv/interval [1 2 3]))
          r2 (f (iv/interval [1 2 3] [1 2 3 4] nil))]
      (is (= [2] (iv/get-new r1)))
      (is (= [2] (iv/get-old r2)))
      (is (= [2 4] (iv/get-new r2)))))
  (testing "two live instances of one call site share nothing"
    (let [f (fn [src] (ic/imap inc src))
          a1 (f (iv/interval [1 2]))
          b1 (f (iv/interval [10 20 30]))
          a2 (f (iv/interval [1 2] [1 2 3] nil))]
      (is (= [2 3] (iv/get-new a1)))
      (is (= [11 21 31] (iv/get-new b1)))
      (is (= [2 3] (iv/get-old a2)) "a2's :old is its own input's old, not b1's output"))))

;; =============================================================================
;; C1 (sol T9): a parameter changes while the source does not
;; =============================================================================

(deftest c1-a-captured-threshold-changes
  (let [src (iv/interval [1 2 3 4 5] [1 2 3 4 5] [])
        above (fn [t] (fn [x] (> x t)))
        r1 (ic/ifilter (above 2) src)
        r2 (ic/ifilter (above 4) src)]
    (is (= [3 4 5] (iv/get-new r1)))
    (is (= [5] (iv/get-new r2)))
    (is (= [5] (iv/get-old r2))
        ":old is the source's old filtered by the NEW threshold")
    (is (not= (iv/get-new r1) (iv/get-old r2))
        "so it is not the previous output: :old and :deltas are advisory when a parameter changes")
    (is (iv/no-change? r2) "the output even reports no change, though the visible list shrank")))

;; =============================================================================
;; Properties
;; =============================================================================

(def ^:private gen-int-seq (gen/vector gen/small-integer 0 10))

(defspec imap-equals-pure-mapv 100
  (prop/for-all [pre gen-int-seq post gen-int-seq]
                (let [r (ic/imap inc (iv/interval pre post nil))]
                  (and (= (mapv inc post) (iv/get-new r))
                       (= (mapv inc pre) (iv/get-old r))))))

(defspec ifilter-equals-pure-filterv 100
  (prop/for-all [pre gen-int-seq post gen-int-seq]
                (let [r (ic/ifilter even? (iv/interval pre post nil))]
                  (and (= (filterv even? post) (iv/get-new r))
                       (= (filterv even? pre) (iv/get-old r))))))

(defspec ireduce-equals-pure-reduce 100
  (prop/for-all [pre gen-int-seq post gen-int-seq]
                (let [r (ic/ireduce + 0 (iv/interval pre post nil))]
                  (and (= (reduce + 0 post) (iv/get-new r))
                       (= (reduce + 0 pre) (iv/get-old r))))))

(defspec imap-delta-soundness 100
  (prop/for-all [pre gen-int-seq post gen-int-seq]
                (sound? sa/sequence-algebra (ic/imap inc (iv/interval pre post nil)))))

(defspec ifilter-delta-soundness 100
  (prop/for-all [pre gen-int-seq post gen-int-seq]
                (sound? sa/sequence-algebra (ic/ifilter even? (iv/interval pre post nil)))))

(defspec ireduce-delta-soundness 100
  (prop/for-all [pre gen-int-seq post gen-int-seq]
                (sound? a/scalar-algebra (ic/ireduce + 0 (iv/interval pre post nil)))))

;; =============================================================================
;; Pipeline
;; =============================================================================

(deftest pipeline-filter-map-reduce
  (let [src (iv/interval [1 2 3] [1 2 3 4 5] nil)
        f (ic/ifilter even? src)
        m (ic/imap #(* 2 %) f)
        r (ic/ireduce + 0 m)]
    (is (= [2 4] (iv/get-new f)))
    (is (= [4 8] (iv/get-new m)))
    (is (= 12 (iv/get-new r)))
    (is (= [4] (iv/get-old m)))
    (is (= 4 (iv/get-old r)))
    (is (sound? a/scalar-algebra r))))

(defrecord IntervalFields [algebra old new deltas])

(deftest interval-keys-are-ordinary-data
  (let [fields {:algebra a/scalar-algebra :old :o :new :n :deltas [:op]}]
    (doseq [x [fields (into fields (map (juxt identity identity) (range 10)))
               (map->IntervalFields fields) {:plain :map}]
            i [x (iv/as-interval x)]]
      (is (identical? x (iv/get-new i)))
      (is (nil? (iv/get-old i)))
      (is (nil? (iv/get-deltas i)))
      (is (false? (iv/has-deltas? i))))
    (doseq [x [fields (into fields (map (juxt identity identity) (range 10)))
               (map->IntervalFields fields) {:plain :map}]]
      (is (identical? x (iv/commit x)))))
  (let [i (iv/interval :a :b [:op])]
    (is (= ::missing (get i :delta ::missing)))
    (is (thrown? #?(:clj Exception :cljs js/Error) (nth i 0)))))

(deftest nil-is-a-baseline-when-explicitly-supplied
  (let [r (ic/ireduce + 10 (iv/interval nil [1 2] nil))]
    (is (= 10 (iv/get-old r)))
    (is (= 13 (iv/get-new r)))
    (is (sound? a/scalar-algebra r)))
  (let [r (ic/ireduce (fn [_ _] nil) :init (iv/interval [] [1]))]
    (is (iv/has-deltas? r))
    (is (= (a/scalar-replace nil) (iv/get-deltas r))))
  (let [r (ic/ireduce + 10 (iv/unchanged nil))]
    (is (= 10 (iv/get-old r)))
    (is (iv/no-change? r))
    (is (false? (iv/has-deltas? r)))))

(defn- seq-leg
  "A manual sequence interval from `a` to `b` with its state diff."
  [a b]
  (iv/typed-interval sa/sequence-algebra a b (a/state-diff sa/sequence-algebra a b)))

(deftest typed-sequence-identities-and-composition
  (let [mid [1 2]
        i (seq-leg [0 1] mid)
        ;; D-V3: deltas cross only the identical junction value
        j (seq-leg mid [2 3 4])
        unrelated (ic/imap identity (iv/interval [:other :endpoint] [2 3 4]))
        ok (iv/merge-intervals i j)
        bad (iv/merge-intervals i unrelated)
        id (iv/commit j)]
    (is (false? (map? i)))
    (is (iv/has-deltas? i))
    (is (sound? sa/sequence-algebra ok))
    (is (= [0 1] (iv/get-old ok)))
    (is (= [2 3 4] (iv/get-new ok)))
    (is (nil? (iv/get-deltas bad)))
    (is (= [2 3 4] (iv/get-new bad)))
    (is (iv/no-change? id))
    (is (false? (iv/has-deltas? id)))
    (is (= 3 (:degree (iv/get-deltas id))))))

(deftest invalid-sequence-identities-cannot-certify-no-change
  (doseq [d [{} (sa/empty-diff 1)]]
    (let [r (iv/typed-interval sa/sequence-algebra [1 2] [1 2] d)]
      (is (false? (iv/no-change? r)))
      (is (false? (iv/has-deltas? r))))))

(deftest raw-values-coerce-without-a-baseline
  (let [fields {:algebra a/scalar-algebra :old :o :new :n :deltas [:op]}
        r (map->IntervalFields fields)]
    (doseq [x [fields r nil 3]]
      (is (false? (iv/interval? x)))
      (let [i (iv/as-interval x)]
        (is (iv/interval? i))
        (is (false? (iv/baseline? i)))
        (is (identical? x (:new i)))
        (is (nil? (:deltas i)))))
    (is (= :o (:old r)) "a record keeps its own fields")))

(deftest sequence-composition-needs-matching-sizes-and-endpoint
  (let [i (iv/typed-interval sa/sequence-algebra [1 2] [1 2 3]
                             (sa/diff {:degree 3 :grow 1 :change {2 3}}))
        ;; the same endpoints as i's new, but a diff for a 2-element input
        wrong-size (iv/typed-interval sa/sequence-algebra [1 2 3] [1 2 3] (sa/empty-diff 2))]
    (is (nil? (iv/get-deltas (iv/merge-intervals i wrong-size))))
    (is (false? (iv/has-deltas? wrong-size)))))

(defspec merged-sequence-intervals-apply-like-both 200
  (prop/for-all [a (gen/vector gen/small-integer 0 6)
                 b (gen/vector gen/small-integer 0 6)
                 c (gen/vector gen/small-integer 0 6)]
                (let [i (seq-leg a b)
                      j (seq-leg b c)
                      m (iv/merge-intervals i j)
                      d1 (iv/get-deltas i)
                      d2 (iv/get-deltas j)]
                  (and (= a (iv/get-old m))
                       (= c (iv/get-new m))
                       (= (a/apply-deltas sa/sequence-algebra (a/apply-deltas sa/sequence-algebra a d1) d2)
                          (a/apply-deltas sa/sequence-algebra a (iv/get-deltas m)))
                       (sound? sa/sequence-algebra m)))))

(deftest intervals-print-as-tagged-fields
  (is (= "#spindel/interval {:old 1, :new 2, :deltas [:op]}" (pr-str (iv/interval 1 2 [:op]))))
  (is (= "#spindel/interval {:new 2, :deltas nil}" (pr-str (iv/interval 2)))
      "no old endpoint without a baseline")
  (is (= "#spindel/interval {:old nil, :new 2, :deltas nil}" (pr-str (iv/interval nil 2)))
      "a present nil baseline prints")
  (is (= "#spindel/interval {:old 1, :new 2, :deltas nil, :old-version 3, :version 4}"
         (pr-str (iv/source-interval 1 2 nil 3 4 [1 2 3]))))
  (is (= "#spindel/interval {:new 2, :deltas nil, :version 4}"
         (pr-str (iv/source-interval nil 2 nil nil 4 [1 2 3]))))
  (is (= (str "#spindel/typed-interval {:algebra " (pr-str a/scalar-algebra) ", :old 1, :new 2, :deltas 2}")
         (pr-str (iv/typed-interval a/scalar-algebra 1 2 2))))
  (is (= (str "#spindel/typed-interval {:algebra " (pr-str sa/sequence-algebra) ", :new [1], :deltas nil}")
         (pr-str (iv/typed-interval sa/sequence-algebra [1]))))
  (is (= (pr-str [(iv/interval 1)]) "[#spindel/interval {:new 1, :deltas nil}]") "nested"))

(deftest typed-validity-checks-answer-false-on-unusable-endpoints
  ;; a non-seqable endpoint makes applying a sequence diff throw a
  ;; platform exception, not an ExceptionInfo; the checks still answer
  (let [alg sa/sequence-algebra
        ds (a/state-diff alg [1 2] [1 2 3])]
    (is (false? (iv/has-deltas? (iv/typed-interval alg 5 [1 2 3] ds))))
    (is (false? (iv/no-change? (iv/typed-interval alg 5 5 (a/empty-deltas alg {:value [1]})))))
    (is (nil? (:deltas (iv/merge-intervals (iv/typed-interval alg 5 [1] ds)
                                           (iv/typed-interval alg [1] [1 2] ds)))))))
