(ns org.replikativ.spindel.tests.verify-evidence-test
  "§11.4 verification evidence (.internal/verify-evidence-design.md): value
   IDs are identities, the engine's control signals have their own channel,
   and where the engine decides by comparing user values the journal records
   the outcome (:equal / :changed). Verify logging therefore runs no user
   code beyond production's: every payload below behaves alike in
   production, rows-only and verify worlds."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as verify])
  (:import (java.math BigDecimal BigInteger)))

(def ^:private modes [{} {:verify-rows? true} {:verify? true}])

(defn- loud [what] (throw (ex-info (str what " called") {})))

(deftype ^:private Loud []
  Object
  (hashCode [_] (loud "hashCode"))
  (equals [_ _] (loud "equals")))

(defrecord ^:private Holder [xs])

(defn- loud-vector []
  (proxy [clojure.lang.APersistentVector] [] (count [] (loud "count"))))

(defn- loud-map []
  (proxy [clojure.lang.APersistentMap] []
    (valAt ([_] (loud "valAt")) ([_ _] (loud "valAt")))))

(defn- folded-sorted-map []
  (sorted-map-by #(compare (.toLowerCase ^String %1) (.toLowerCase ^String %2)) "a" 1))

(def ^:private payloads
  "Values whose hashing, equality, traversal, realization, normalization or
   data access runs user code or throws (#414 review rounds 1 and 2)."
  {;; round 1
   :throwing-lazy #(lazy-seq (throw (ex-info "forced" {})))
   :infinite-lazy #(iterate inc 0)
   :loud-type #(->Loud)
   :record-with-lazy #(->Holder (lazy-seq (throw (ex-info "forced" {}))))
   :vector-of-lazy #(vector 1 (lazy-seq (throw (ex-info "forced" {}))))
   :loud-number #(proxy [Number] []
                   (intValue [] 0) (longValue [] 0) (floatValue [] 0.0) (doubleValue [] 0.0)
                   (hashCode [] (loud "hashCode")))
   :loud-vector-subclass loud-vector
   :loud-ex-data #(reify clojure.lang.IExceptionInfo (getData [_] (loud "getData")))
   ;; round 2
   :ex-info-with-loud-data #(ex-info "payload" (loud-map))
   :subvec-of-loud-vector #(clojure.lang.APersistentVector$SubVector. nil (loud-vector) 0 1)
   :decimal-scale-overflow #(BigDecimal. BigInteger/TEN Integer/MIN_VALUE)
   :ratio-of-loud-biginteger #(clojure.lang.Ratio. (proxy [BigInteger] ["1"] (hashCode [] (loud "hashCode")))
                                                   BigInteger/TEN)
   :proxy-ex-info-loud-data #(proxy [clojure.lang.ExceptionInfo] ["payload" {}] (getData [] (loud "getData")))
   :folded-sorted-map folded-sorted-map
   :nested-lazy #(vector (map inc [1 2 3]))})

(defn- outcome [f]
  (try (f) (catch Throwable t [:threw (.getSimpleName (class t)) (ex-message t)])))

(defn- write-outcome [opts mk]
  (let [w (core/world opts) watched (atom 0)]
    (binding [core/*world* w]
      (let [s (core/signal 0) p (mk)]
        (add-watch s :w (fn [_ _ _ _] (swap! watched inc)))
        [(outcome #(do (core/write! s p) :accepted))
         @watched
         (identical? p (core/value s 1000 ::timeout))]))))

(deftest writes-behave-alike-in-every-mode
  (doseq [[label mk] payloads]
    (testing (name label)
      (is (= (repeat 3 [:accepted 1 true]) (mapv #(write-outcome % mk) modes))))))

(defn- index-of [xs v] (first (keep-indexed (fn [i x] (when (identical? x v) i)) xs)))

(defn- result-outcome
  "A computation returns a fresh payload per run and is rerun once: its
   deliveries and final value, by position among the payloads made (the
   cutoff compares them in every mode, as production does)."
  [opts mk]
  (let [w (core/world opts) made (atom []) seen (atom [])]
    (binding [core/*world* w]
      (let [s (core/signal 0)
            c (spin (iv/get-new (track s)) (let [p (mk)] (swap! made conj p) p))]
        (core/observe! c (fn [v err?] (swap! seen conj (if err? [:err (ex-message v)] (index-of @made v)))))
        (outcome #(core/write! s 1))
        [@seen (outcome #(index-of @made (core/value c 1000 ::timeout))) (count @made)]))))

(deftest results-behave-alike-in-every-mode
  ;; not an infinite sequence: production's own cutoff (=) never returns on two
  (doseq [[label mk] (dissoc payloads :infinite-lazy)]
    (testing (name label)
      (let [[production :as all] (mapv #(result-outcome % mk) modes)]
        (is (= [production production production] all))))))

(def ^:private throwables
  {:ex-info-with-loud-data #(ex-info "payload" (loud-map))
   :proxy-ex-info-loud-data #(proxy [clojure.lang.ExceptionInfo] ["payload" {}] (getData [] (loud "getData")))
   :user-cancellation-data #(ex-info "user" {:spindel/cancelled true})})

(defn- throw-outcome
  "A body error through `finally` (Z#66 journal items), with and without a
   cleanup failure: what the task fails with."
  [opts mk cleanup-fails?]
  (let [w (core/world opts) e (mk)]
    (binding [core/*world* w]
      (let [t (task (try (throw e) (finally (when cleanup-fails? (throw (ex-info "cleanup" {}))))))
            r (try (core/value t 1000 ::timeout) (catch Throwable x x))]
        (if (identical? r e)
          :body-error
          [(ex-message r) (identical? e (ex-cause r)) (count (:spindel/cleanup-failures (ex-data r)))])))))

(deftest thrown-errors-behave-alike-in-every-mode
  (doseq [[label mk] throwables cleanup-fails? [false true]]
    (testing [(name label) cleanup-fails?]
      (let [[production :as all] (mapv #(throw-outcome % mk cleanup-fails?) modes)]
        (is (= (if cleanup-fails? ["lexical cleanup failed" true 1] :body-error) production))
        (is (= [production production production] all))))))

(defn- ids [w] #(core/host-call! w (fn [] (core/intern-opaque! w %))))

(deftest value-ids-are-identities
  (let [w (core/world {:verify? true})
        n (ids w)
        a [1 2]
        nan (Double. Double/NaN)]
    (is (= 0 (n nil)))
    (is (= (n a) (n a)) "the same object")
    (is (not= (n a) (n [1 2])) "an equal but distinct object")
    (is (not= (n (map inc [1])) (n (map inc [1]))))
    (is (= (n nan) (n nan)))
    (is (not= (n nan) (n (Double. Double/NaN))))
    (is (= (n :k) (n (keyword "k"))) "a keyword is an interned object")
    (doseq [[label mk] payloads]
      (is (< 2 (n (mk))) (name label)))))

(deftest control-signals-have-their-own-channel
  (let [w (core/world {:verify? true})
        n (ids w)]
    (is (= 1 (n (core/cancelled-ex :x)) (n (core/cancelled-ex ::other))))
    (is (= 2 (n (core/closed-ex)) (n (core/closed-ex))))
    (testing "no user value reaches the reserved IDs"
      (is (< 2 (n ::core/cancelled)))
      (is (< 2 (n ::core/closed)))
      (is (< 2 (n (ex-info "user" {:spindel/cancelled true}))))
      ;; the shape of the engine's other control signals, a proxy of ExceptionInfo alone
      (is (< 2 (n (proxy [clojure.lang.ExceptionInfo] ["user" {:spindel/closed true}]))))
      (is (< 2 (n ((:proxy-ex-info-loud-data payloads))))))))

(deftest interned-values-are-held-weakly
  (let [w (core/world {:verify? true})
        refs (core/host-call! w
                              (fn []
                                (let [h (core/deferred w)]
                                  (core/intern-opaque! w {:nested [#{h} (list h)]})
                                  (core/intern-opaque! w h)
                                  [(java.lang.ref.WeakReference. h)])))]
    (verify/gc-settle! w)
    (is (every? #(nil? (.get ^java.lang.ref.WeakReference %)) refs))
    (is (= {:scope 1} (:rows-by-kind (diag/census w))))))

(defn- items [w tag]
  (core/host-call! w #(vec (keep (fn [{:keys [item accepted]}] (when (and accepted (= tag (first item))) item))
                                 (aget ^objects w rw/W-LOG)))))

(deftest a-completion-records-the-cutoffs-outcome
  ;; T12: the raw result's identity, and for a current computation run the
  ;; cutoff's outcome; a task completion compares nothing
  (let [w (core/world {:verify? true}) seen (atom [])]
    (binding [core/*world* w]
      (let [s (core/signal 0)
            lazy (spin (track s) (map inc [1 2 3]))
            unequal (spin [(iv/get-new (track s))])
            t (task :done)]
        (core/observe! lazy (fn [v _] (swap! seen conj (vec v))))
        (core/observe! unequal (fn [_ _]))
        (core/value t 1000 ::timeout)
        (let [first-lazy (core/value lazy 1000 ::timeout)]
          (core/write! s 1)
          (is (= [[2 3 4]] @seen) "equal: one delivery")
          (is (identical? first-lazy (core/value lazy 1000 ::timeout)) "the cache kept its object"))
        (let [by-run (group-by second (items w :complete))
              outcomes (frequencies (map #(get % 4) (items w :complete)))]
          (is (= {:changed 3 :equal 1 nil 1} outcomes))
          (is (every? #(nat-int? (nth % 3)) (apply concat (vals by-run)))))))))

(deftest a-creation-records-the-capture-comparison
  ;; T3 adoption and T4 re-spawn: a fresh String equal to the previous run's
  ;; capture is adopted (:equal) though its ID differs; a different one is
  ;; :changed (a new task, no marker)
  (let [w (core/world {:verify? true})]
    (binding [core/*world* w]
      (let [s (core/signal 0)
            c (spin (let [k (str "capture-" (min (iv/get-new (track s)) 1))]
                      [(await (spin k)) (await (task k))]))]
        (core/observe! c (fn [_ _]))
        (core/write! s 1)
        (core/write! s 2)
        (is (= ["capture-1" "capture-1"] (core/value c 1000 ::timeout)))
        (let [creates (filter #(= 6 (count %)) (items w :create-comp))
              respawns (filter #(= :equal (peek %)) (items w :spawn))]
          (is (= [:changed :equal] (mapv peek creates)))
          (is (apply not= (map #(nth % 3) creates)) "distinct capture identities")
          (is (= 1 (count respawns))))))))
