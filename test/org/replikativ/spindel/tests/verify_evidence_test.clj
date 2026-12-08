(ns org.replikativ.spindel.tests.verify-evidence-test
  "§11.4 verification evidence (.internal/verify-evidence-design.md): value
   IDs are identities, the engine's control signals have their own channel,
   and where the engine decides by comparing user values the journal records
   the outcome (:equal / :changed). Verify logging therefore runs no user
   code beyond production's: every payload below behaves alike in
   production, rows-only and verify worlds."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.host :as hs]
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
   :nested-lazy #(vector (map inc [1 2 3]))
   ;; round 3: look-alikes of the engine-made errors, of the class the
   ;; engine's own are (a proxy of ExceptionInfo) and with their data; only
   ;; provenance makes an engine error (§11.4)
   :foreign-cancelled #(proxy [clojure.lang.ExceptionInfo] ["cancelled" {:type ::core/cancelled :reason ::x}]
                         (fillInStackTrace [] this) (getData [] (loud "getData")))
   :foreign-closed #(proxy [clojure.lang.ExceptionInfo] ["source closed" {:type ::core/closed}]
                      (fillInStackTrace [] this) (getData [] (loud "getData")))
   :foreign-lexical #(proxy [clojure.lang.ExceptionInfo]
                            ["lexical cleanup failed" {:type ::core/cleanup-failed :failures []} (ex-info "cause" {})]
                       (getData [] (loud "getData")) (getCause [] (loud "getCause")))})

(defn- outcome [f]
  (try (f) (catch Throwable t [:threw (.getSimpleName (class t)) (ex-message t)])))

(defn- write-outcome [opts mk]
  (let [w (core/world opts) watched (atom 0)]
    (core/with-world w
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
    (core/with-world w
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
   :user-cancellation-data #(ex-info "user" {:type ::core/cancelled :reason ::core/cancelled})
   :foreign-cancelled (:foreign-cancelled payloads)
   :foreign-closed (:foreign-closed payloads)
   :foreign-lexical (:foreign-lexical payloads)})

(defn- throw-outcome
  "A body error through `finally` (Z#66 journal items), with and without a
   cleanup failure: what the task fails with."
  [opts mk cleanup-fails?]
  (let [w (core/world opts) e (mk)]
    (core/with-world w
      (let [t (task (try (throw e) (finally (when cleanup-fails? (throw (ex-info "cleanup" {}))))))
            r (try (core/value t 1000 ::timeout) (catch Throwable x x))]
        (if (identical? r e)
          :body-error
          [(ex-message r) (identical? e (ex-cause r)) (count (:failures (ex-data r)))])))))

(deftest thrown-errors-behave-alike-in-every-mode
  (doseq [[label mk] throwables cleanup-fails? [false true]]
    (testing [(name label) cleanup-fails?]
      (let [[production :as all] (mapv #(throw-outcome % mk cleanup-fails?) modes)]
        (is (= (if cleanup-fails? ["lexical cleanup failed" true 1] :body-error) production))
        (is (= [production production production] all))))))

(defn- ids [w] #(core/host-call! w (fn [] (engine/intern-opaque! w %))))
(defn- identity-ids [w] #(core/host-call! w (fn [] (engine/intern-identity! w %))))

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
        n (ids w)
        identity-of (identity-ids w)]
    (testing "in a value position the engine's signals are the model's constants"
      (is (= 1 (n (engine/cancelled-ex :x)) (n (engine/cancelled-ex ::other))))
      (is (= 2 (n (engine/closed-ex)) (n (engine/closed-ex)))))
    (testing "fresh control objects keep their own identity IDs"
      (let [a (engine/closed-ex) b (engine/closed-ex)]
        (is (< 2 (identity-of a)))
        (is (not= (identity-of a) (identity-of b)))
        (is (= (identity-of a) (identity-of a)))))
    (testing "no user value reaches the control channel: provenance, not class or data"
      (is (< 2 (n ::core/cancelled)))
      (is (< 2 (n ::core/closed)))
      (is (< 2 (n (ex-info "user" {:type ::core/cancelled :reason ::core/cancelled}))))
      (is (< 2 (n (proxy [clojure.lang.ExceptionInfo] ["user" {:type ::core/closed}]))))
      (is (< 2 (n (reify clojure.lang.IExceptionInfo (getData [_] {:type ::core/closed})))))
      (doseq [k [:foreign-cancelled :foreign-closed :foreign-lexical :proxy-ex-info-loud-data]]
        (is (< 2 (n ((payloads k)))) (name k))))))

(deftest interned-values-are-held-weakly
  (let [w (core/world {:verify? true})
        refs (core/host-call! w
                              (fn []
                                (let [h (core/deferred w)]
                                  (engine/intern-opaque! w {:nested [#{h} (list h)]})
                                  (engine/intern-opaque! w h)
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
    (core/with-world w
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
              outcomes (frequencies (map #(get % 5) (items w :complete)))]
          (is (= {:changed 3 :equal 1 :none 1} outcomes))
          (is (every? #(= 0 (nth % 4)) (apply concat (vals by-run))) "no control channel")
          (is (every? #(nat-int? (nth % 3)) (apply concat (vals by-run)))))))))

(deftest a-creation-records-the-capture-comparison
  ;; T3 adoption and T4 re-spawn: a fresh String equal to the previous run's
  ;; capture is adopted (:equal) though its ID differs; a different one is
  ;; :changed (a new task, no marker)
  (let [w (core/world {:verify? true})]
    (core/with-world w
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

(deftest a-completion-carries-the-control-channel
  ;; a computation returning a fresh engine closed (cancelled) signal per
  ;; rerun: distinct objects, so the cutoff publishes each (:changed); the
  ;; item keeps each object's identity and carries the channel separately
  (doseq [[mk ctl] [[engine/closed-ex 2] [#(engine/cancelled-ex :test) 1]]]
    (let [w (core/world {:verify? true}) seen (atom [])]
      (core/with-world w
        (let [s (core/signal 0)
              c (spin (track s) (mk))]
          (core/observe! c (fn [v _] (swap! seen conj v)))
          (core/write! s 1)
          (is (= 2 (count @seen)) "both published")
          (is (not (identical? (first @seen) (second @seen))))
          (let [cs (items w :complete)]
            (is (= [[1 ctl :changed] [1 ctl :changed]] (mapv #(vector (nth % 2) (nth % 4) (nth % 5)) cs)))
            (is (apply not= (map #(nth % 3) cs)) "distinct identities")))))))

(defn- cutoff-outcome
  "A computation tracking a signal returns a fresh payload per run whose
   comparison throws (round 3: a lazy sequence whose realization throws, an
   object whose equals throws); after one write: deliveries (by position
   among the payloads made), the value read, and in verify mode the
   recorded outcomes."
  [opts payload]
  (let [w (core/world opts) made (atom []) seen (atom [])
        mk (case payload
             :lazy #(lazy-seq (throw (ex-info "forced" {})))
             :equals #(proxy [Object] [] (equals [_] (throw (ex-info "equals" {})))))]
    (core/with-world w
      (let [s (core/signal 0)
            c (spin (track s) (let [x (mk)] (swap! made conj x) x))]
        (core/observe! c (fn [v err?] (swap! seen conj [(index-of @made v) err?])))
        (let [initial (index-of @made (core/value c 1000 ::timeout))
              written (outcome #(do (core/write! s 1) :accepted))
              after (outcome #(index-of @made (core/value c 1000 ::timeout)))]
          [initial written after @seen (count @made)
           (when (:verify? opts) (mapv #(nth % 5) (items w :complete)))])))))

(deftest a-throwing-cutoff-publishes-the-new-result
  ;; §3.4: a comparison that throws is a failed cutoff: the new result
  ;; publishes as changed in one transition, delivered once
  (doseq [payload [:lazy :equals] opts modes]
    (testing [payload opts]
      (is (= [0 :accepted 1 [[0 false] [1 false]] 2 (when (:verify? opts) [:changed :changed])]
             (cutoff-outcome opts payload))))))

(deftest the-interner-is-atomic-across-a-family
  ;; round 3: a parent and its fork share the interner; two first lookups of
  ;; one object, both past the miss, then parent first: one ID for both
  (let [parent (core/world {:verify? true})
        child (core/fork! parent)
        x (Object.)
        both (java.util.concurrent.CyclicBarrier. 2)
        parent-put (promise)
        get-id hs/wid-get]
    (try
      (with-redefs [hs/wid-get (fn [m k]
                                 (let [id (get-id m k)]
                                   (when (identical? k x)
                                     (.await both 3 java.util.concurrent.TimeUnit/SECONDS)
                                     (when-not (identical? parent (core/processing-world))
                                       (deref parent-put 3000 :timeout)))
                                   id))]
        (let [a (future (let [id (core/host-call! parent #(engine/intern-identity! parent x))]
                          (deliver parent-put id)
                          id))
              b (future (core/host-call! child #(engine/intern-identity! child x)))
              ia (deref a 5000 :timeout) ib (deref b 5000 :timeout)]
          (is (nat-int? ia))
          (is (= ia ib) "one ID for the object across the family")))
      (is (= @parent-put (core/host-call! parent #(engine/intern-identity! parent x))))
      (finally (core/release-world! child) (core/release-world! parent)))))

(deftest i15-witnesses-the-cache-of-before-the-completion
  ;; round 3: an :equal outcome keeps the cache; the witness is read before
  ;; T12, so a cache replaced before the hook runs is not its own witness
  (doseq [[label mk-hook body] [[:producer-journal verify/coherence-hook #(verify/body-result (String. "same") [])]
                                [:delivery-receipts #(verify/delivery-coherence-hook nil) #(String. "same")]]]
    (let [w (core/world {:verify? true :hook (mk-hook)})
          raw (atom nil)
          log! engine/log-commit!
          corrupt (fn [w item]
                    (when (and (= :complete (first item)) (= :equal (peek item)))
                      (let [^objects run (#'engine/processing-run*)]
                        (aset ^objects (aget run rw/R-OF) rw/C-RESULT @raw)))
                    (log! w item))]
      (core/with-world w
        (let [s (core/signal 0)
              c (spin (track s) (let [x (body)] (reset! raw x) x))]
          (core/observe! c (fn [_ _]))
          (let [original (core/value c 1000 ::timeout)]
            (with-redefs [engine/log-commit! corrupt] (core/write! s 1))
            (let [entry (last (filter #(= :complete (first (:item %))) (verify/log w)))
                  cid (aget ^objects (engine/row-of c) rw/ID)
                  witness (get-in entry [:witnesses cid :result])]
              (testing label
                (is (= :equal (peek (:item entry))))
                (is (not (identical? original (core/value c 1000 ::timeout))) "the cache was replaced")
                (is (some? witness))
                (is (not= (get-in entry [:proj :comps cid :result]) witness)
                    "the witness is the kept cache, not the replaced one")))))))))
