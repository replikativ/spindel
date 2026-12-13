(ns org.replikativ.spindel.tests.trace-test
  "Traces and replay (org.replikativ.spindel.trace)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.compiler :as compiler]
            [org.replikativ.spindel.testing.modes :as modes]
            [is.simm.partial-cps.async :as pcps]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.savepoint :as sp]
            [org.replikativ.spindel.trace :as trace]))

(use-fixtures :each modes/both-modes)

(defn- run-op [op]
  (let [p (promise)]
    (op #(deliver p [:ok %]) #(deliver p [:err %]))
    (deref p 5000 [:timeout])))

(defn- program []
  (task (let [a (sp/savepoint :choose 1 {:id :a})
              b (sp/savepoint :choose 2 {:id :b})
              c (sp/savepoint :choose 3 {:id :c})]
          [a b c])))

(deftest run-records-every-site-in-order
  (let [w (core/world) s (sp/open! w)
        [k t] (run-op (trace/run s program trace/payload-policy))]
    (is (= :ok k))
    (is (= [1 2 3] (:trace/result t)))
    (is (= [:a :b :c] (:trace/order t)))
    (is (= 2 (get-in t [:trace/entries :b :value])))
    (is (every? sp/anchor? (keep :savepoint (vals (:trace/entries t)))))
    ((sp/close-op s) identity identity)))

(deftest replay-from-an-address-reuses-upstream-and-asks-downstream
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program trace/payload-policy))
        asked (atom [])
        policy (fn [sp old] (swap! asked conj (:savepoint/address sp))
                 (if (= :b (:savepoint/address sp)) {:value 20} {:value (:value old)}))
        [k t2] (run-op (trace/replay t :b policy))]
    (is (= :ok k))
    (is (= [1 20 3] (:trace/result t2)))
    (is (= [:b :c] @asked) "upstream :a is reused, not decided again")
    (is (= [:a :b :c] (:trace/order t2)))
    (is (= [1 2 3] (:trace/result t)) "the original trace is unchanged")
    (is (= :c (trace/earliest t2 #{:c :b2})))
    (trace/release! t t2)
    (is (not (sp/anchor? (get-in t [:trace/entries :c :savepoint]))) "the loser's own anchors are disposed")
    (is (sp/anchor? (get-in t2 [:trace/entries :a :savepoint])) "a shared upstream anchor survives")
    ((sp/close-op s) identity identity)))

(deftest until-parks-a-decided-site
  (let [w (core/world) s (sp/open! w)
        [k t] (run-op (trace/run s program trace/payload-policy {:until #(= :b (:savepoint/address %))}))]
    (is (= :ok k))
    (is (= 2 (:trace/pending-value t)))
    (is (sp/pending? (:trace/pending t)))
    (trace/release! t)
    ;; Abandonment is a host item when the publisher still owns the gate.
    (let [pending (promise)]
      (engine/host! w #(deliver pending (sp/pending? (:trace/pending t))))
      (is (false? (deref pending 3000 ::timeout))))
    ((sp/close-op s) identity identity)))

(core/defeffect offer-inline [[payload] ctx]
  (or (trace/prepared-op (core/current-world) (:prepared ctx) payload (sp/address :offered ctx))
      [:value payload]))

(compiler/register-effect-preparer! `offer-inline (constantly :offer))

(deftest inline-replay-shares-recording-and-falls-back-at-frontier
  (let [w (core/world)
        session (sp/open! w)
        model (fn []
                (task
                 (sp/savepoint :choose 0 {:id :start})
                 [(offer-inline 1) (sp/savepoint :choose 2 {:id :end})]))
        [_ initial] (run-op (trace/run session model trace/payload-policy))
        published (atom [])
        policy (fn [sp old]
                 (swap! published conj (:savepoint/address sp))
                 (trace/payload-policy sp old))
        inline (fn [_ _ payload _]
                 {:value payload :updates {::recorded payload}})]
    (try
      (let [[status candidate]
            (run-op (trace/replay initial :start policy {:inline inline}))]
        (is (= :ok status))
        (is (= [1 2] (:trace/result candidate)))
        (is (= [:start :end] @published))
        (is (= [:start :offered :end] (:trace/order candidate)))
        (let [[_ ordinary] (run-op (trace/replay initial :start trace/payload-policy))]
          (is (= (mapv #(update % :savepoint boolean) (map (:trace/entries ordinary) [:start :end]))
                 (mapv #(update % :savepoint boolean) (map (:trace/entries candidate) [:start :end]))))
          (is (= (dissoc (get-in ordinary [:trace/entries :offered]) :savepoint)
                 (dissoc (get-in candidate [:trace/entries :offered]) :savepoint))))
        (is (nil? (get-in candidate [:trace/entries :offered :savepoint])))
        (is (= 1 (core/get-in-world (:trace/world candidate) [::recorded]))))
      (reset! published [])
      (let [[status parked] (run-op (trace/replay initial :start policy
                                                  {:inline inline
                                                   :until #(= :offered (:savepoint/address %))}))]
        (is (= :ok status))
        (is (= [:start :offered] @published))
        (is (sp/pending? (:trace/pending parked)))
        (is (nil? (core/get-in-world (:trace/world parked) [::recorded]))))
      (finally
        (is (= :ok (first (run-op (sp/close-op session)))))
        (core/release-world! w)
        (is (core/await-complete w 5000 false))))))

(deftest inline-failures-publish-without-changing-state-or-entering-model-catch
  (let [w (core/world)
        session (sp/open! w)
        model (fn []
                (task
                 (sp/savepoint :choose 0 {:id :start})
                 [(try (offer-inline 1) (catch Throwable _ :caught))
                  (sp/savepoint :choose 2 {:id :end})]))
        [_ initial] (run-op (trace/run session model trace/payload-policy))
        error (ex-info "bad score" {})
        throws (fn [& _] (throw error))
        policy (fn [sp old]
                 (if (= :offered (:savepoint/address sp))
                   (throw error)
                   (trace/payload-policy sp old)))]
    (try
      (doseq [opts [nil {:inline throws}]]
        (let [[status failure] (run-op (trace/replay initial :start policy opts))]
          (is (= :err status))
          (is (identical? error failure))))
      (doseq [inline [throws
                      (constantly {:value :wrong :state {:score 1}})
                      (constantly {:updates {::score 1}})
                      (constantly {:value :wrong :updates [::score 1]})
                      (constantly {:value :wrong :updates {::score 1} :unknown true})
                      (constantly {:value :wrong :updates {::score 1 :savepoint/handlers nil}})
                      (constantly {:value :wrong :updates {:savepoint/trace nil}})
                      (constantly {:value :wrong :updates {:savepoint/seq 99}})]]
        (let [[status result] (run-op (trace/replay initial :start trace/payload-policy {:inline inline}))]
          (is (= :ok status))
          (when (= :ok status)
            (is (= [1 2] (:trace/result result)))
            (is (= [:start :offered :end] (:trace/order result)))
            (is (sp/anchor? (get-in result [:trace/entries :offered :savepoint])))
            (is (nil? (core/get-in-world (:trace/world result) [::score]))))))
      (finally
        (is (= :ok (first (run-op (sp/close-op session)))))
        (core/release-world! w)
        (is (core/await-complete w 5000 false))))))

(deftest inline-updates-require-world-neutral-references
  (let [w (core/world)
        signal (core/signal w 42)
        ref (core/world-ref signal)
        session (sp/open! w)
        model (fn [] (task (sp/savepoint :choose 0 {:id :start}) (offer-inline 1)))
        [_ initial] (run-op (trace/run session model trace/payload-policy))
        replay (fn [v]
                 (run-op (trace/replay initial :start trace/payload-policy
                                       {:inline (constantly {:value 1 :updates {::score 2 ::saved v}})})))]
    (try
      (let [[status result] (replay signal)
            child (:trace/world result)]
        (is (= :ok status))
        (is (sp/anchor? (get-in result [:trace/entries :offered :savepoint])))
        (is (nil? (core/get-in-world child [::score])))
        (is (nil? (core/get-in-world child [::saved]))))
      (let [[status result] (replay ref)
            child (:trace/world result)]
        (is (= :ok status))
        (is (nil? (get-in result [:trace/entries :offered :savepoint])))
        (is (= 2 (core/get-in-world child [::score])))
        (let [copy (core/resolve-ref child (core/get-in-world child [::saved]))]
          (core/write! copy 43)
          (is (= 43 (core/value copy)))
          (is (= 42 (core/value signal)))))
      (finally
        (is (= :ok (first (run-op (sp/close-op session)))))
        (core/release-world! w)
        (is (core/await-complete w 5000 false))))))

(deftest inline-replay-preserves-savepoint-domain-errors
  (let [w (core/world)
        session (sp/open! w)
        model (fn [] (task (if (sp/savepoint :choose false {:id :start})
                             (core/await (core/spin (offer-inline 42)))
                             :original)))
        [_ initial] (run-op (trace/run session model trace/payload-policy))
        policy (fn [sp entry]
                 (if (= :start (:savepoint/address sp)) {:value true} (trace/payload-policy sp entry)))
        offered (atom false)]
    (try
      (let [[ordinary-status ordinary] (run-op (trace/replay initial :start policy))
            [inline-status inline] (run-op (trace/replay initial :start policy
                                                         {:inline (fn [_ _ payload _]
                                                                    (reset! offered true)
                                                                    {:value payload})}))]
        (is (= :ok ordinary-status inline-status))
        (is (= :org.replikativ.spindel.core/invalid
               (some-> ordinary :trace/error ex-data :type)
               (some-> inline :trace/error ex-data :type)))
        (is (= [:start] (:trace/order ordinary) (:trace/order inline)))
        (is (false? @offered)))
      (finally
        (is (= :ok (first (run-op (sp/close-op session)))))
        (core/release-world! w)
        (is (core/await-complete w 5000 false))))))

(deftest an-inline-decision-preserves-the-cancellation-boundary
  (doseq [stop [:task :world]]
    (testing (str stop)
      (let [w (core/world)
            session (sp/open! w)
            scoring (promise)
            proceed (promise)
            events (atom [])
            root-task (atom nil)
            model (fn [] (reset! root-task
                                 (task (when (sp/savepoint :choose false {:id :start})
                                         (try (offer-inline 42)
                                              (swap! events conj :after-observation)
                                              (finally (swap! events conj :finalized)))))))
            [_ initial] (run-op (trace/run session model trace/payload-policy))
            policy (fn [sp entry]
                     (if (= :start (:savepoint/address sp)) {:value true} (trace/payload-policy sp entry)))
            inline (fn [_ _ payload _]
                     (let [candidate (core/current-world)]
                       (deliver scoring [candidate (core/in-world candidate @root-task)]))
                     (when (= true (deref proceed 5000 ::timeout)) {:value payload}))
            replay (future (run-op (trace/replay initial :start policy {:inline inline})))]
        (try
          (let [[candidate handle] (deref scoring 5000 nil)]
            (is (some? candidate))
            (when candidate
              (case stop :task (core/cancel-task! handle) :world (core/release-world! candidate))
              (deliver proceed true)
              (let [[status outcome] (deref replay 5000 [::timeout])]
                (case stop
                  :task (do (is (= :err status))
                            (is (core/cancelled? outcome))
                            (is (core/await-joined handle 5000 false)))
                  :world (do (is (= :err status))
                             (is (core/await-complete candidate 5000 false)))))
              (is (= [:finalized] @events))))
          (finally
            (deliver proceed true)
            (run-op (sp/close-op session))
            (core/release-world! w)
            (is (core/await-complete w 5000 false))))))))

(defn prepared-probe [& _] (throw (IllegalStateException. "Effect outside a body")))

(defn- record-probe [i events ctx]
  (swap! events conj [(:key ctx) (:prepared ctx)])
  (when (zero? i) (throw (ex-info "Probe failed" {}))))

(core/register-effect! `prepared-probe
                       (fn [[i events] ctx] (record-probe i events ctx) [:value nil]))

(compiler/register-effect-preparer! `prepared-probe (constantly :prepared))

(deftest throwing-prepared-effect-consumes-its-occurrence-key
  (let [events (atom [])
        w (core/world)]
    (try
      (let [t (core/with-world w
                (task
                 (dotimes [i 2]
                   (try (prepared-probe i events)
                        (catch clojure.lang.ExceptionInfo _ (swap! events conj :caught))))
                 :finished))]
        (is (= :finished (core/value t 5000 ::timeout)))
        (let [[[first-key first-prepared] caught [next-key next-prepared]] @events]
          (is (= :caught caught))
          (is (not= first-key next-key))
          (is (= :prepared first-prepared next-prepared))))
      (finally
        (core/release-world! w)
        (is (core/await-complete w 5000 false))))))

(deftest constrained-policy-fixes-addresses
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program (trace/constrained-policy {:c 30} trace/payload-policy)))]
    (is (= [1 2 30] (:trace/result t)))
    ((sp/close-op s) identity identity)))

(deftest completions-run-as-host-code
  (let [w (core/world) s (sp/open! w)
        p (promise)]
    ((trace/run s program trace/payload-policy)
     (fn [t] (deliver p [(core/processing-world) (core/get-in-world (:trace/world t) [:savepoint/seed])]))
     (fn [e] (deliver p [:err e])))
    (let [[cw seed] (deref p 5000 [:timeout])]
      (is (nil? cw) "not inside any world")
      (is (some? seed) "so it may read a world's state"))
    ((sp/close-op s) identity identity)))

(defn- released-between-end-and-delivery
  "`(f)` with every session end delivered only after its world's owner
   released it (T21): the interleaving where a run's task returned, its
   end was observed with the result, and a release landed before the
   result handler read the world."
  [f]
  (let [dispatch @#'sp/dispatch-terminal!]
    (with-redefs-fn {#'sp/dispatch-terminal!
                     (fn [s w hs site payload]
                       (core/release-world! w)
                       (loop [n 0]
                         (when (and (not (core/released? w)) (< n 400))
                           (Thread/sleep 5) (recur (inc n))))
                       (dispatch s w hs site payload))}
      f)))

(deftest a-run-whose-root-is-released-before-its-end-is-delivered-rejects
  ;; T21: the release reaches the run; its trace is gone with the world
  (let [w (core/world) s (sp/open! w)
        [k e] (released-between-end-and-delivery
               #(run-op (trace/run s program trace/payload-policy)))]
    (is (= :err k))
    (is (= ::core/released (:type (ex-data e))))))

(deftest a-replay-whose-fork-is-released-before-its-end-is-delivered-rejects
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program trace/payload-policy))
        [k e] (released-between-end-and-delivery
               #(run-op (trace/replay t :b (trace/keep-policy trace/payload-policy))))]
    (is (= :err k))
    (is (= ::core/released (:type (ex-data e))))
    ((sp/close-op s) identity identity)))

(defmacro ^:private driving
  "A partial-cps driver that awaits `op`, then goes on into an operation
   of its own with a loop (its `recur` is a Thunk for the trampoline that
   runs it). Returns a promise of [:ok v] or [:error e]."
  [op]
  `(let [result# (promise)]
     ((pcps/async
       (let [outcome# (try [:ok (pcps/await ~op)]
                           (catch Throwable e# [:error e#]))]
         (pcps/await (pcps/async
                      (loop [i# 0]
                        (when (< i# 2)
                          (pcps/await (fn [resolve# _#] (resolve# nil)))
                          (recur (inc i#))))))
         outcome#))
      #(deliver result# %) #(deliver result# [:rejected %]))
     result#))

(deftest a-run-ending-as-it-starts-settles-its-driver
  ;; the session's root is released after the run's task was created and
  ;; before start! watches its end: the end is delivered synchronously,
  ;; inside the driver's trampoline, at a site that returns nothing to it.
  ;; The continuation must not be dropped (partial-cps: a synchronous
  ;; completion returns what the continuation returned, or runs it in a
  ;; trampoline of its own). The program publishes nothing, so no handler
  ;; on another thread settles the run first.
  (let [w (core/world) s (sp/open! w)
        observe! core/observe!
        armed (atom true)
        result (with-redefs-fn {#'engine/observe! (fn [h cb]
                                                    (when (compare-and-set! armed true false)
                                                      (core/release-world! w)
                                                      (loop [n 0] (when (and (not (core/released? w)) (< n 400))
                                                                    (Thread/sleep 5) (recur (inc n)))))
                                                    (observe! h cb))}
                 #(driving (trace/run s (fn [] (task :done)) trace/payload-policy)))
        [k e] (deref result 5000 [::timeout])]
    (is (false? @armed) "the release was injected")
    (is (= :error k))
    (is (= ::core/released (:type (ex-data e))))))

(deftest a-replay-failing-as-it-starts-settles-its-driver
  ;; the replay's policy throws at the replayed site, decided synchronously
  ;; as the replay starts: the run's failure is delivered inside the
  ;; driver's trampoline and must not be dropped
  (let [w (core/world) s (sp/open! w)
        [_ t] (run-op (trace/run s program trace/payload-policy))
        result (driving (trace/replay t :b (fn [_ _] (throw (ex-info "policy failed" {})))))
        [k e] (deref result 5000 [::timeout])]
    (is (= :error k))
    (is (= "policy failed" (ex-message e)))
    ((sp/close-op s) identity identity)))

(deftest a-run-cancelled-before-its-decision-ends-with-its-own-end
  ;; the policy cancels the parked site's task before it decides: the
  ;; decision's resume does nothing, and the run ends with its own
  ;; cancellation, not a ::not-pending refusal
  (let [w (core/world) s (sp/open! w) child (atom nil)
        policy (fn [_ _] (core/cancel-task! @child) {:value 1})
        [k e] (run-op (trace/run s #(task (let [c (task (sp/savepoint :choose 1))]
                                            (reset! child c)
                                            (core/await c)))
                                 policy))]
    (is (= :err k))
    (is (core/cancelled? e) (pr-str e))
    (is (not= ::sp/not-pending (:type (ex-data e))))
    ((sp/close-op s) identity identity)))
