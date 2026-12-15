(ns org.replikativ.spindel.tests.error-contract-test
  "The error contract (0.2 API cut §4.1, §4.2): every engine condition
   carries `:type` and its required keys and is registered with its kind in
   `impl.host`'s identity registry. Spindel recognizes its conditions by that
   registry (`hs/condition?`), never by their data, and user exceptions pass
   through unchanged."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.savepoint :as savepoint]))

(defn- thrown
  "What `(f)` throws, or ::returned."
  [f]
  (try (f) ::returned
       (catch #?(:clj Throwable :cljs :default) e e)))

(defn- settled
  "The settled outcome of `t`: [v err?]. CLJS inline worlds without a time
   slice settle synchronously."
  [t]
  #?(:clj (try [(core/value t 2000 ::timeout) false] (catch Throwable e [e true]))
     :cljs (let [a (atom ::pending)]
             (core/value-async t (fn [v err?] (reset! a [v err?])))
             @a)))

(defn- in-world [f]
  (let [w (core/world {:slice-ms 0})]
    (try (core/with-world w (f)) (finally (core/release-world! w)))))

(defn- released-world []
  (doto (core/world) (core/release-world!)))

(defn- sealed-child []
  (let [w (core/world)
        s (core/with-world w (core/signal 0))
        c (core/fork! w {:mergeable? true})]
    (core/seal! c)
    (core/in-world c s)))

;; [kind :type required-keys producer]: the producer returns the condition.
;; Operations where one is synchronous on both hosts; the engine's
;; constructors for the rest (their operation paths are witnessed where
;; the behaviour is: sync, fork-local, lifecycle and savepoint tests).
(def ^:private conditions
  [[:cancelled ::core/cancelled [:reason]
    #(in-world (fn [] (let [t (task (core/sleep 5000))]
                        (core/cancel-task! t)
                        (first (settled t)))))]
   [:closed ::core/closed [] #(engine/closed-ex)]
   [:released ::core/released [] #(thrown (fn [] (core/signal (released-world) 0)))]
   [:sealed ::core/sealed [] #(thrown (fn [] (core/write! (sealed-child) 1)))]
   [:forked ::core/forked [:fork-local?] #(engine/forked-ex)]
   [:forked ::core/forked [:fork-local?] #(engine/forked-local-ex)]
   [:unborn ::core/unborn [] #(engine/unborn-ex)]
   [:invalid ::core/invalid [:reason] #(thrown (fn [] (core/world {:bogus 1})))]
   [:invalid ::core/invalid [:reason] #(thrown (fn [] (core/await nil)))]
   [:frozen ::core/invalid [:reason] #(#'engine/frozen-ex)]
   [:unsafe-transducer ::core/unsafe-transducer [] #(thrown (fn [] (core/comp (map inc))))]
   [:lexical ::core/cleanup-failed [:failures]
    #(in-world (fn [] (first (settled (task (try (throw (ex-info "body" {}))
                                                 (finally (throw (ex-info "cleanup" {})))))))))]])

(deftest every-condition-is-typed-and-registered
  (doseq [[kind type required produce] conditions]
    (testing (name kind)
      (let [e (produce)
            data (ex-data e)]
        (is (= type (:type data)))
        (is (every? #(contains? data %) required) (pr-str data))
        (is (hs/condition? e kind) "registered with its kind")
        (is (= [kind] (filter #(hs/condition? e %) (distinct (map first conditions))))
            "and with no other kind")))))

(deftest condition-values
  (testing "required keys carry the documented values"
    (is (= {:type ::core/forked :fork-local? false} (ex-data (engine/forked-ex))))
    (is (= {:type ::core/forked :fork-local? true} (ex-data (engine/forked-local-ex))))
    (is (= {:type ::core/cancelled :reason ::core/cancelled} (ex-data (engine/cancelled-ex ::core/cancelled))))
    (is (= {:type ::core/invalid :reason :frozen} (ex-data (#'engine/frozen-ex))))
    (is (= :unknown-option (:reason (ex-data (thrown #(core/world {:bogus 1}))))))
    (is (= :outside-body (:reason (ex-data (thrown #(core/await nil))))))))

(deftest lookalikes-are-not-conditions
  (testing "user data carrying the keys is classified by callers, not by the engine"
    (doseq [[kind type] [[:released ::core/released] [:forked ::core/forked] [:cancelled ::core/cancelled]
                         [:closed ::core/closed] [:invalid ::core/invalid]]]
      (let [e (ex-info "user" {:type type :reason ::mine :fork-local? false})]
        (is (not (hs/condition? e kind)) (name kind))))
    (is (core/cancelled? (ex-info "user" {:type ::core/cancelled :reason ::mine}))
        "cancelled? is a caller's classification: any reason")
    (is (not (hs/condition? nil :released)))
    (is (not (hs/condition? false :released)))))

(deftest a-lookalike-release-propagates-through-release-catches
  (let [user (ex-info "user" {:type ::core/released})
        engine-made (engine/released-ex)]
    (testing "withdraw!: a withdrawal in a released world is not an error, a user's lookalike is"
      (is (identical? user (thrown #(#'engine/withdraw! (fn [] (throw user))))))
      (is (= ::returned (thrown #(#'engine/withdraw! (fn [] (throw engine-made)))))))
    (testing "the savepoint layer's release catches"
      (is (identical? user (thrown #(#'savepoint/unless-released (fn [] (throw user))))))
      (is (= ::returned (thrown #(#'savepoint/unless-released (fn [] (throw engine-made))))))
      (is (identical? user (thrown #(#'savepoint/unless-released (released-world) (fn [] (throw user))))))
      (is (nil? (#'savepoint/released-refusal (ex-info "wrapper" {} user))))
      (is (identical? engine-made (#'savepoint/released-refusal (ex-info "wrapper" {} engine-made)))))))

(deftest host-call-passes-nil-and-false-through
  (let [w (core/world)]
    (try
      (testing "values"
        (is (nil? (core/host-call! w (fn [] nil))))
        (is (false? (core/host-call! w (fn [] false)))))
      #?(:cljs
         (testing "raw throws (CLJS may throw any value)"
           (is (nil? (thrown #(core/host-call! w (fn [] (throw nil))))))
           (is (false? (thrown #(core/host-call! w (fn [] (throw false))))))))
      (finally (core/release-world! w)))))

#?(:cljs
   (deftest raw-nil-and-false-throws-reach-value-async
     (in-world
      (fn []
        (is (= [nil true] (settled (task (throw nil)))))
        (is (= [false true] (settled (task (throw false)))))))))

#?(:cljs
   (deftest the-collector-ignores-only-engine-refusals
     (let [collected! #'hs/collected!
           user (ex-info "user" {:type ::core/released})]
       (is (nil? (collected! #(throw (engine/released-ex)))))
       (is (nil? (collected! #(throw (#'engine/frozen-ex)))))
       (is (identical? user (thrown #(collected! (fn [] (throw user))))))
       (is (= :x (thrown #(collected! (fn [] (throw :x)))))))))

(deftest operation-reasons-of-group-and-cleanup-waits
  (in-world
   (fn []
     (is (= [::core/invalid :await-any :non-empty]
            ((juxt :type :reason :expected) (ex-data (first (settled (task (core/await-any []))))))))
     (is (= [::core/invalid :finalizer :await-finalization]
            ((juxt :type :reason :op) (ex-data (first (settled (task (core/await-finalization nil)))))))
         "a cleanup wait outside a running finally clause"))))

#?(:clj
   (deftest engine-control-signals-stay-traceless-when-thrown
     (let [e (engine/released-ex)]
       (is (zero? (alength (.getStackTrace ^Throwable e))))
       (try
         (throw e)
         (catch clojure.lang.ExceptionInfo caught
           (is (identical? e caught))
           (is (zero? (alength (.getStackTrace ^Throwable caught)))))))))

(deftest no-kind-is-no-condition
  (is (not (hs/condition? (ex-info "user" {}) nil)))
  (is (not (hs/condition? (engine/released-ex) nil))))

#?(:clj
   (deftest the-savepoint-cause-walk-stops-at-a-cycle
     (let [a (Exception. "a")
           b (Exception. "b" a)
           engine-made (engine/released-ex)]
       (.initCause a b)
       (is (nil? (#'savepoint/released-refusal a)) "a 2-cycle of causes ends the walk")
       (is (identical? engine-made (#'savepoint/released-refusal (Exception. "x" (Exception. "y" engine-made))))
           "a wrapped release refusal is still found"))))

#?(:cljs
   (deftest an-external-registration-throwing-nil-or-false-settles
     (doseq [x [nil false]]
       (let [w (core/world {:slice-ms 0})
             t (core/with-world w (task (core/external (fn [_] (throw x)))))
             completed (atom false)]
         (is (= [x true] (settled t)) (pr-str x))
         (core/release-world! w)
         (core/on-complete w #(reset! completed true))
         (is (true? @completed) "release reaches physical completion")))))

#?(:cljs
   (core/defeffect checked-probe [[x] ctx] [:value (:key ctx)]))

#?(:cljs
   (engine/register-effect-check!
    `checked-probe
    (fn [[x]] (case x :nil (throw nil) :false (throw false) nil))))

#?(:cljs
   (defn- probe-keys [xs]
     (task (loop [xs xs acc []]
             (if (empty? xs)
               acc
               (recur (rest xs) (conj acc (try (checked-probe (first xs))
                                               (catch :default e [:refused e])))))))))

#?(:cljs
   (deftest a-falsey-effect-check-throw-refuses
     (in-world
      (fn []
        (let [[ok-key] (first (settled (probe-keys [:ok])))
              [nil-refusal false-refusal after] (first (settled (probe-keys [:nil :false :ok])))]
          (is (= [:refused nil] nil-refusal))
          (is (= [:refused false] false-refusal))
          (is (= ok-key after) "a refused call consumes no ordinal"))))))
