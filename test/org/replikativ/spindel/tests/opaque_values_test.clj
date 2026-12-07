(ns org.replikativ.spindel.tests.opaque-values-test
  "Opaque values (design note §3, B1): the raw publication's lookup, the
   savepoint session, `next-seed!` and `trace/anchor-id`."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.incremental.deltaable :as d]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.trace :as trace])
  (:import [java.lang.ref WeakReference]
           [org.replikativ.spindel.savepoint Session]))

(defn- settle [] (Thread/sleep 50))

(defn- wait-until [f]
  (let [deadline (+ (System/currentTimeMillis) 5000)]
    (loop [] (cond (f) true (> (System/currentTimeMillis) deadline) false :else (do (Thread/sleep 5) (recur))))))

(defn- collected?
  "Whether `r` clears, collecting until it does (at most 50 rounds)."
  [^WeakReference r]
  (loop [n 0]
    (System/gc)
    (Thread/sleep 20)
    (cond (nil? (.get r)) true (>= n 50) false :else (recur (inc n)))))

(defn- close! [s] ((sp/close-op s) identity identity))

(defn- seed-counts [^Session s] @(.-seed-counts s))

(defn- error-data [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest a-publication-answers-only-its-public-keys
  (let [w (core/world)
        pubs (atom [])]
    (try
      (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
      (let [t (core/with-world w (task (inc (core/savepoint :s 1))))]
        (settle)
        (let [p (first @pubs)]
          (is (= :s (:site p)))
          (is (= 1 (:payload p)))
          (is (nil? (:address p)))
          (is (identical? w (:world p)))
          (doseq [k [:basis :state :act :fork-local]]
            (is (= ::absent (get p k ::absent)) (str k " is not in the lookup")))
          (testing "the operations read the publication's fields"
            (let [i (doto (core/instantiate p) (core/activate! 2))]
              (is (= 3 (core/value (core/in-world i t) 2000 ::timeout)))
              (core/release-world! i))
            (core/resume! p 41)
            (is (= 42 (core/value t 2000 ::timeout))))))
      (testing "a value that is not a publication is refused by kind"
        (doseq [[op f] [[:resume #(core/resume! {:state (atom :pending)} 1)]
                        [:abandon #(core/abandon! {})]
                        [:instantiate #(core/instantiate {:basis w})]
                        [:dispose #(core/dispose! {})]]]
          (is (= {:type ::core/invalid :reason op :expected :publication}
                 (select-keys (error-data f) [:type :reason :expected]))
              (str op))))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; next-seed!: determinism

(deftest next-seed-derives-like-foersters-keyed-update
  ;; foerster 16b08fa runtime/trace.cljc:994-996: (derive-seed base key
  ;; (dec count)), counted per world and key
  (let [w (core/world)
        s (sp/open! w {:seed 42})]
    (try
      (is (= (mapv #(sp/derive-seed 42 ::keyed-update %) [0 1 2])
             (vec (repeatedly 3 #(sp/next-seed! s w ::keyed-update)))))
      (testing "another key counts on its own"
        (is (= (sp/derive-seed 42 [::branch 1] 0) (sp/next-seed! s w [::branch 1])))
        (is (= (sp/derive-seed 42 ::keyed-update 3) (sp/next-seed! s w ::keyed-update))))
      (testing "another world of the session counts on its own"
        (let [child (sp/fork-world! s w)]
          (is (= 42 (sp/seed child)))
          (is (= (sp/derive-seed 42 ::keyed-update 0) (sp/next-seed! s child ::keyed-update)))
          (sp/release-world! s child)))
      (testing "the session's own instance seeds are kept apart"
        (is (= {} @(.-fork-indices ^Session s))))
      (finally (close! s) (core/release-world! w)))))

(deftest an-unseeded-call-consumes-no-index
  (let [w (core/world)
        s (sp/open! w)]
    (try
      (core/assoc-in-world! w [:savepoint/seed] nil)
      (is (nil? (sp/next-seed! s w ::k)))
      (is (nil? (sp/next-seed! s w ::k)))
      (core/assoc-in-world! w [:savepoint/seed] 7)
      (is (= (sp/derive-seed 7 ::k 0) (sp/next-seed! s w ::k)) "seeding starts at index 0")
      (finally (close! s) (core/release-world! w)))))

(deftest numbers-count-by-their-canonical-value
  (let [w (core/world)
        s (sp/open! w {:seed 1})]
    (try
      (is (= (sp/derive-seed 1 [:k 1] 0) (sp/next-seed! s w [:k (int 1)])))
      (is (= (sp/derive-seed 1 [:k 1] 1) (sp/next-seed! s w [:k 1])) "(int 1) and 1 are one key")
      (is (= (sp/derive-seed 1 [:k 1] 2) (sp/next-seed! s w [:k (short 1)])))
      (is (= (sp/derive-seed 1 [:k 1] 3) (sp/next-seed! s w [:k (byte 1)])))
      (is (= (sp/derive-seed 1 1.5 0) (sp/next-seed! s w (float 1.5))))
      (is (= (sp/derive-seed 1 10N 0) (sp/next-seed! s w (biginteger 10))))
      (is (= (sp/derive-seed 1 {:a #{'x "y" true nil 2/3 1.5M} :b '(1 [2])} 0)
             (sp/next-seed! s w {:a #{'x "y" true nil 2/3 1.5M} :b '(1 [2])})))
      (finally (close! s) (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; next-seed!: lifetime and refusals

(defrecord R [x])

(defn- big-sub
  "A BigInteger subclass instance too large for a long, capturing `w`."
  [w]
  (proxy [java.math.BigInteger] ["123456789012345678901234567890"]
    (toString [] (str "captures " w))))

(defn- reason [f] (:reason (ex-data (try (f) nil (catch clojure.lang.ExceptionInfo e e)))))

(deftest next-seed-entries-go-with-their-world
  (let [root (core/world)
        s (sp/open! root {:seed 3})
        id (volatile! nil)
        stored (volatile! nil)
        wr (let [child (sp/fork-world! s root)]
             (vreset! id (core/world-id child))
             (is (some? (sp/next-seed! s child (with-meta [::branch] {:world child}))))
             (is (some? (sp/next-seed! s child [(with-meta [::nested] {:world child}) {:at 1}])))
             (vreset! stored (keys (get (seed-counts s) @id)))
             (sp/release-world! s child)
             (WeakReference. child))]
    (try
      (is (= #{[::branch] [[::nested] {:at 1}]} (set @stored)))
      (is (every? #(and (nil? (meta %)) (every? (comp nil? meta) (filter coll? %))) @stored)
          "the stored keys carry no metadata")
      (is (collected? wr) "world-bearing metadata does not keep the world alive")
      (is (wait-until #(not (contains? (seed-counts s) @id))) "the entry is gone after collection")
      (finally (close! s) (core/release-world! root)))))

(deftest next-seed-refuses-keys-that-could-hold-a-world
  (let [w (core/world)
        s (sp/open! w {:seed 5})
        sub (big-sub w)]
    (try
      (doseq [[label k] [["a record" (->R 1)]
                         ["a custom collection" (reify clojure.lang.IPersistentCollection
                                                  (seq [_] nil) (count [_] 0) (cons [this _] this)
                                                  (empty [this] this) (equiv [_ _] false))]
                         ["a sorted collection" (sorted-set 1)]
                         ["a deltaable wrapper" (d/deltaable-vector [1])]
                         ["a world" [::branch w]]
                         ["a foreign Number" (proxy [Number] []
                                               (longValue [] 1) (intValue [] 1)
                                               (doubleValue [] 1.0) (floatValue [] 1.0)
                                               (toString [] (str w)))]
                         ["a BigInteger subclass" sub]
                         ["a BigInt wrapping one" (clojure.lang.BigInt/fromBigInteger sub)]
                         ["a Ratio wrapping one" (clojure.lang.Ratio. sub java.math.BigInteger/TWO)]
                         ["a Ratio with a missing part" (clojure.lang.Ratio. nil java.math.BigInteger/ONE)]
                         ["a float NaN" Float/NaN]
                         ["a Java collection" (java.util.ArrayList. [1])]]]
        (is (= :seed-key (reason #(sp/next-seed! s w [:k k]))) label))
      (is (empty? (seed-counts s)) "a refused key consumes nothing")
      (testing "a BigDecimal made from one: the JDK copies its unscaled value"
        (let [bd (java.math.BigDecimal. ^java.math.BigInteger sub)]
          (is (identical? java.math.BigInteger (class (.unscaledValue bd))))
          (is (= (sp/derive-seed 5 bd 0) (sp/next-seed! s w bd)))))
      (testing "refusal order (§3): lineage, the session's phase, the read's admission, the key"
        (let [other (core/world)
              sib (core/fork! w)
              refusal (fn [f] (let [e (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                                [(:type e) (:reason e)]))
              in-body (fn [x f] (let [out (promise)]
                                  (core/with-world x (task (deliver out (refusal f))))
                                  (deref out 5000 ::timeout)))
              in-finally (fn [x f] (let [out (promise)]
                                     (core/with-world x (task (try :body (finally (deliver out (refusal f))))))
                                     (deref out 5000 ::timeout)))
              bad [:k (Object.)]
              rows [[:open "a foreign world in a finalizer" #(in-finally w (fn [] (sp/next-seed! s other ::k)))
                     [::core/invalid :lineage]]
                    [:open "a foreign world with a bad key" #(refusal (fn [] (sp/next-seed! s other bad)))
                     [::core/invalid :lineage]]
                    [:open "a bad key under a sibling's gate" #(in-body sib (fn [] (sp/next-seed! s w bad)))
                     [::core/invalid :host-call]]
                    [:open "a bad key in a finalizer" #(in-finally w (fn [] (sp/next-seed! s w bad)))
                     [::core/invalid :finalizer]]
                    [:closing "a foreign world, closing" #(refusal (fn [] (sp/next-seed! s other ::k)))
                     [::core/invalid :lineage]]
                    [:closing "closing, in a finalizer" #(in-finally w (fn [] (sp/next-seed! s w ::k)))
                     [::sp/session-closing nil]]
                    [:closing "closing, a bad key" #(refusal (fn [] (sp/next-seed! s w bad)))
                     [::sp/session-closing nil]]]]
          (doseq [stage [:open :closing]]
            (when (= :closing stage) (close! s))
            (doseq [[st label f expected] rows :when (= st stage)]
              (is (= expected (f)) label)))
          (core/release-world! sib)
          (core/release-world! other)))
      (finally (core/release-world! w)))))

;; ---------------------------------------------------------------------------
;; anchor-id

(deftest anchor-ids-are-equal-for-a-shared-anchor
  (let [w (core/world)
        got (atom [])
        s (sp/open! w {:handlers {:s (fn [x] (swap! got conj x))}})
        t (sp/start! s #(task (+ (sp/savepoint :s 1 {:id :a}) (sp/savepoint :s 2 {:id :b}))))]
    (try
      (is (wait-until #(= 1 (count @got))))
      (let [a (first @got)
            id (trace/anchor-id a)
            copy (sp/fork! a)]
        (is (= id (trace/anchor-id a)))
        (is (= id (trace/anchor-id copy)) "an instance shares its anchor")
        (is (= (hash id) (hash (trace/anchor-id copy))))
        (is (contains? #{id} (trace/anchor-id copy)))
        (sp/abandon! copy)
        (sp/resume! a 1)
        (is (wait-until #(= 2 (count @got))))
        (is (not= id (trace/anchor-id (second @got))) "another publication")
        (sp/resume! (second @got) 2)
        (is (= 3 (core/value t 2000 ::timeout))))
      (finally (close! s) (core/release-world! w)))))

(deftest an-anchor-id-retains-neither-publication-nor-world
  ;; the explicit address names the world: storing it would keep it alive
  (let [held (atom nil)
        out (fn []
              (let [w (core/world)
                    got (atom nil)
                    s (sp/open! w {:handlers {:s (fn [x] (reset! got x))}})
                    t (sp/start! s #(task (inc (sp/savepoint :s 1 {:id [::site w]}))))]
                (is (wait-until #(some? @got)))
                (let [a @got]
                  (is (= [::site w] (:savepoint/address a)))
                  (reset! held (trace/anchor-id a))
                  (sp/resume! a 1)
                  (is (= 2 (core/value t 2000 ::timeout)))
                  (sp/dispose! a)
                  (close! s)
                  (core/release-world! w)
                  [(WeakReference. w) (WeakReference. (::sp/pub a))])))
        [ww wp] (out)]
    (is (collected? wp) "the token does not hold the publication")
    (is (collected? ww) "nor the world its address names")
    (is (some? @held))))
