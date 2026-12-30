(ns org.replikativ.spindel.stores.preparation-test
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [task]]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.fake-store :as fake]
            [org.replikativ.spindel.stores.store :as store]))

(defn- close! [k]
  (is (= :deleted (:status (stores/await-closed (stores/close! k) 10000)))))

(defn- result [p] (deref p 10000 {:status ::timeout}))

(defn- add! [w sid value]
  (sp/value (sp/with-world w (task (stores/write sid #(swap! % conj value)))) 10000 ::timeout))

(defn- combine! [{:keys [before after target writer]}]
  (is (= target @writer))
  (swap! writer into (remove (or before #{}) after)))

(defonce ^:private oracle
  (delay (load-file "docs/history/world-stores-model.clj")
         (resolve 'model/prepare-plan)))

(defn- project [{:keys [id reg version] :as e}]
  (when e {:id id :reg (:identity reg) :origin (:origin reg) :v version}))

(deftest prepare-against-model
  (doseq [mode [:carry :force :moved :guard :stale-guard :missing :alias :new :origin-moved
                :already-present :explicit]]
    (testing mode
      (let [root (sp/world)
            a (fake/fake-store :a)
            registration? (#{:alias :new :origin-moved :already-present :explicit} mode)
            _ (stores/register! root :anchor (fake/fake-store :anchor))
            target (when (or registration? (= mode :missing)) (stores/fork! root))
            _ (when-not registration? (stores/register! root :a a))
            source (stores/fork! root)
            target (or target (stores/fork! root))
            guard? (#{:guard :stale-guard} mode)
            requested (if (#{:force :explicit} mode) #{:a} #{})
            opts {:merge requested :bindings (if registration? {:a a} {})}]
        (try
          (when registration? (stores/register! source :a a))
          (when-not guard? (add! source :a :helper))
          (when (#{:moved :stale-guard} mode) (add! target :a :local))
          (when (= :origin-moved mode) (fake/app-write! a :human))
          (when (= :alias mode) (stores/register! target :other a))
          (when (#{:already-present :explicit} mode) (stores/register! target :a a))
          (let [review (stores/changes source (if guard? [:a] []))
                current (update-vals (get-in (sp/world-state target) [::stores/stores :map]) project)
                cs (update-vals @review #(update-vals % project))
                plan (@oracle current cs {(store/-identity a) (store/-head a)} requested)
                calls (atom [])
                resolver (fn [ctx] (swap! calls conj (:sid ctx)) (combine! ctx))
                {:keys [status changes holder]} (result (stores/prepare! review target resolver opts))]
            (is (= (if plan :retained :conflict) status))
            (is (= (vec (for [[sid op] plan :when (= op :merge)] sid)) @calls))
            (when holder
              (try
                (is (= (get current :a) (project (get-in @changes [:a :before]))))
                (is (= (if (= mode :origin-moved) (store/-head a) (get-in cs [:a :after :origin]))
                       (get-in @changes [:a :after :reg :origin])))
                (close! source)
                (close! target)
                (fake/collect! a)
                (is (= (cond-> #{} (not guard?) (conj :helper)
                               (= mode :origin-moved) (conj :human)
                               (= mode :moved) (conj :local))
                       (stores/view-change changes :a :after identity)))
                (is (= (if (= mode :origin-moved) #{:human} #{})
                       (stores/view-change changes :a :origin identity)))
                (when (= mode :moved)
                  (is (= #{:local} (stores/view-change changes :a :before identity)))
                  (is (nil? (fake/content a (get-in cs [:a :after :v])))))
                (finally (close! holder)))))
          (finally (doseq [w [source target root]] (close! w))))
        (is (empty? (fake/private-branches a)))))))

(deftest adopt-through-existing-forks
  (let [root (sp/world)
        a (fake/fake-store :a)
        store (fake/fake-store :late)
        _ (stores/register! root :a a)
        workspace (stores/fork! root)
        sibling (stores/fork! root)
        _ (stores/register! workspace :late store)
        run (stores/fork! workspace)]
    (try
      (add! run :late :helper)
      (is (= :landed (:status (result (stores/land-in-fork! workspace (stores/changes run))))))
      (close! run)
      (let [review (stores/select-changes (stores/changes workspace [:a]) [:late])]
        (is (= :failed (:status (result (stores/land-in-fork! sibling review {:bindings {:late a}})))))
        (is (= :landed (:status (result (stores/land-in-fork! sibling review {:bindings {:late store}})))))
        (is (= :conflict (:status (result (stores/land-in-fork! sibling review {:bindings {:late store}})))))
        (close! workspace)
        (fake/collect! store)
        (is (= #{:helper} (stores/view-in sibling :late identity)))
        (is (= @review @(stores/changes sibling [:a]))))
      (finally (doseq [w [run workspace sibling root]] (close! w))))
    (is (empty? (fake/private-branches store)))))

(deftest failed-adoption-leaves-no-binding
  (doseq [mode [:guard :alias :error]]
    (let [root (sp/world)
          a (fake/fake-store :a)
          store (fake/fake-store :late)
          entered (promise)
          resume (promise)
          stale? (atom false)
          staged (assoc store :at (fn [event]
                                    (when (and @stale? (= :view event))
                                      (throw (ex-info "Stale provider accessed" {})))
                                    (when (= :branched event)
                                      (deliver entered true)
                                      (when-not (deref resume 10000 false) (throw (ex-info "Blocked" {})))
                                      (when (= mode :error) (throw (ex-info "Lost reservation reply" {}))))))
          _ (stores/register! root :a a)
          source (stores/fork! root)
          target (stores/fork! root)]
      (try
        (stores/register! source :late store)
        (add! source :late :peer)
        (let [changes (stores/changes source [:a])
              decision (stores/land-in-fork! target changes {:bindings {:late staged}})]
          (is (true? (deref entered 10000 false)))
          (is (not (contains? (stores/versions target) :late)))
          (case mode
            :alias (stores/register! target :alias store)
            :guard (add! target :a :changed)
            :error nil)
          (deliver resume true)
          (is (= (if (= mode :error) :failed :conflict) (:status (result decision))))
          (is (not (contains? (stores/versions target) :late)))
          (reset! stale? true)
          (when-not (= mode :alias) (stores/register! target :late store))
          (is (= #{} (stores/view-in target (if (= mode :alias) :alias :late) identity))))
        (finally
          (deliver resume true)
          (doseq [w [source target root]] (close! w))))
      (is (empty? (fake/private-branches store))))))

(deftest moving-again-during-resolution
  (doseq [failure? [false true]]
    (let [root (sp/world)
          a (fake/fake-store :a)
          _ (stores/register! root :a a)
          source (stores/fork! root)
          target (stores/fork! root)
          entered (promise)
          resume (promise)]
      (try
        (add! source :a :peer)
        (add! target :a :local)
        (let [outcome (stores/prepare! (stores/changes source) target
                                       (fn [ctx]
                                         (deliver entered true)
                                         (when-not (deref resume 10000 false) (throw (ex-info "Blocked" {})))
                                         (combine! ctx)
                                         (when failure? (throw (ex-info "Unresolved" {})))))]
          (is (true? (deref entered 10000 false)))
          (is (= :closing (:status (stores/status (stores/close! source)))))
          (add! target :a :later)
          (deliver resume true)
          (let [{:keys [holder changes status]} (result outcome)]
            (is (= (if failure? :failed :retained) status))
            (when holder
              (try
                (is (= #{:peer :local} (stores/view-change changes :a :after identity)))
                (is (= :conflict (:status (result (stores/land-in-fork! target changes)))))
                (finally (close! holder)))))
          (is (= #{:local :later} (stores/view-in target :a identity))))
        (finally
          (deliver resume true)
          (doseq [w [source target root]] (close! w)))))))

(deftest registration-recovery-and-activation
  (doseq [mode [:attach :write :lost :stale :alias]]
    (testing mode
      (let [writes? (#{:write :lost :stale} mode)
            calls (atom 0)
            a (fake/fake-store :late (fn [event]
                                       (when (= :publish event) (swap! calls inc))
                                       (when (and (= mode :lost) (= event :published))
                                         (throw (ex-info "Reply lost" {})))))
            root (sp/world)
            source (stores/fork! root)
            opts {:bindings {:late a}}]
        (try
          (stores/register! source :late a)
          (when writes? (add! source :late :peer))
          (let [{:keys [changes holder]} (result (stores/retain! (stores/changes source)))
                order (if writes? [:late] [])
                plan (stores/publication-plan changes order)]
            (try
              (close! source)
              (is (thrown? Exception (stores/publication-plan changes (if writes? [] [:late]))))
              (is (= :failed (:status (result (stores/publish! root changes plan)))))
              (is (= :failed (:status (result (stores/recover! root plan)))))
              (is (= :failed (:status (result (stores/recover! root (dissoc plan :format) opts)))))
              (is (= :failed (:status (result (stores/recover! root (update-in plan [:entries :late] dissoc :before) opts)))))
              (when writes?
                (is (= :conflict (:status (result (stores/activate! root changes opts))))))
              (when (= mode :stale) (fake/app-write! a :human))
              (let [outcome (result (stores/publish! root changes plan opts))]
                (is (= (case mode :lost :unknown :stale :conflict :landed) (:status outcome)))
                (is (= (if (= mode :write) [:late] []) (:published outcome)))
                (when (= mode :lost) (is (= :late (:unknown outcome)))))
              (is (empty? (stores/versions root)))
              (let [recovered (result (stores/recover! root plan opts))]
                (try
                  (is (= :recovered (:status recovered)))
                  (is (= {:late (if (= mode :stale) :diverged :included)} (:observations recovered)))
                  (is (nil? (get-in @(:changes recovered) [:late :before])))
                  (is (empty? (stores/versions root)))
                  (is (nil? (stores/holder root)))
                  (close! holder)
                  (fake/collect! a)
                  (when (= mode :alias) (stores/register! root :other a))
                  (if (#{:alias :stale} mode)
                    (is (= :conflict (:status (result (stores/activate! root (:changes recovered) opts)))))
                    (do
                      (dotimes [_ 2]
                        (is (= :landed (:status (result (stores/activate! root (:changes recovered) opts))))))
                      (is (= (if writes? #{:peer} #{}) (stores/view-in root :late identity)))
                      (let [again (result (stores/recover! root plan opts))]
                        (is (= :recovered (:status again)))
                        (close! (:holder again)))))
                  (finally (close! (:holder recovered)))))
              (finally (close! holder))))
          (finally (close! source)
                   (if (stores/holder root) (close! root) (sp/release-world! root))))
        (is (= (if (#{:write :lost} mode) 1 0) @calls))
        (is (empty? (fake/private-branches a)))))))

(deftest prepare-root-and-publish-mixed-review
  (let [root (sp/world)
        a (fake/fake-store :a)
        b (fake/fake-store :b)
        c (fake/fake-store :c)
        _ (stores/register! root :a a)
        source (stores/fork! root)
        opts {:bindings {:b b :c c}}]
    (try
      (stores/register! source :b b)
      (stores/register! source :c c)
      (add! source :a :helper)
      (add! source :b :helper)
      (fake/app-write! a :human)
      (fake/app-write! b :human)
      (let [{:keys [changes holder]} (result (stores/prepare! (stores/changes source) root combine! opts))
            plan (stores/publication-plan changes [:a :b])]
        (try
          (close! source)
          (is (= #{:human} (stores/view-in root :a identity)))
          (is (= (store/-head b) (get-in @changes [:b :after :reg :origin])))
          (is (= {:status :landed :published [:a :b] :remaining []}
                 (result (stores/publish! root changes plan opts))))
          (is (= #{:a} (set (keys (stores/versions root)))))
          (is (= {:status :landed} (result (stores/activate! root changes opts))))
          (doseq [sid [:a :b]] (is (= #{:human :helper} (stores/view-in root sid identity))))
          (is (= #{} (stores/view-in root :c identity)))
          (finally (close! holder))))
      (finally (close! source) (close! root)))
    (is (every? empty? (map fake/private-branches [a b c])))))

(deftest restore-a-protected-version
  (let [a (fake/fake-store :a)
        b (fake/fake-store :b)
        root (sp/world)
        _ (stores/register! root :a a)
        _ (stores/register! root :b b)
        helper (stores/fork! root)]
    (try
      (add! helper :a :prior)
      (fake/app-write! a :canonical)
      (fake/app-write! b :other)
      (stores/refresh! root)
      (let [checkpoint {:identity (store/-identity a) :version (:a (stores/versions helper))}
            child (stores/fork! root {:begin {:a checkpoint}})]
        (try
          (is (= 2 (count (fake/private-branches a))))
          (close! helper)
          (fake/collect! a)
          (is (= #{:prior} (stores/view-in child :a identity)))
          (is (= #{:other} (stores/view-in child :b identity)))
          (is (= #{:canonical} (stores/view-in root :a identity)))
          (is (empty? @(stores/changes child)))
          (add! child :a :new)
          (let [target (stores/fork! root)]
            (try
              (is (= :conflict (:status (result (stores/land-in-fork! target (stores/changes child))))))
              (finally (close! target))))
          (finally (close! child))))
      (finally (close! helper) (close! root)))
    (is (every? empty? (map fake/private-branches [a b])))))

(defn- checkpoints [w providers]
  (into {} (for [[sid v] (stores/versions w)]
             [sid {:identity (store/-identity (providers sid)) :version v}])))

(defn- resume-plan [providers cut basis step]
  (force oracle)
  (let [pairs #(update-vals % (juxt :identity :version))
        plan (resolve 'model/resume-plan)]
    (plan (pairs cut) (pairs basis) (pairs step)
          (fn [[_ sid] head prior] (store/-includes? (providers sid) head prior)))))

(deftest resume-against-model
  (doseq [mode [:exact :moved :guard :sibling :missing :omitted :wrong-store :backwards]]
    (testing mode
      (let [root (sp/world)
            providers {:a (fake/fake-store :a) :b (fake/fake-store :b)}
            _ (doseq [[sid s] providers] (stores/register! root sid s))
            target (stores/fork! root)
            first-run (stores/fork! target)
            original (checkpoints first-run providers)]
        (try
          (add! first-run :a :step)
          (case mode
            (:sibling :moved) (add! target :a :other)
            :guard (add! target :b :other)
            nil)
          (let [cut (checkpoints target providers)
                saved (checkpoints first-run providers)
                basis (case mode
                        :wrong-store (assoc original :a (:b original))
                        :sibling cut
                        :missing (dissoc original :b)
                        :omitted (dissoc original :b)
                        :backwards saved
                        original)
                step (case mode :omitted (dissoc saved :b) :backwards original saved)
                plan (resume-plan providers cut basis step)
                opts {:begin step :review-basis basis}]
            (if-not plan
              (is (= ::stores/invalid-checkpoint
                     (try (stores/fork! target opts)
                          (catch Exception e (:type (ex-data e))))))
              (let [resumed (stores/fork! target opts)]
                (try
                  (close! first-run)
                  (run! fake/collect! (vals providers))
                  (is (= #{:step} (stores/view-in resumed :a identity)))
                  (is (= #{} (stores/view-in resumed :b identity)))
                  (add! resumed :a :later)
                  (let [review (stores/select-changes (stores/changes resumed) [:a])]
                    (is (= (:guards plan) (set (for [[sid {:keys [before after]}] @review
                                                     :when (= before after)] sid))))
                    (is (= #{} (stores/view-change review :a :before identity)))
                    (is (= #{:step :later} (stores/view-change review :a :after identity)))
                    (is (= (if (:lands? plan) :landed :conflict)
                           (:status (result (stores/land-in-fork! target review)))))
                    (is (= (case mode :exact #{:step :later} :moved #{:other} :guard #{})
                           (stores/view-in target :a identity))))
                  (finally (close! resumed))))))
          (finally (close! first-run) (close! target) (close! root)))
        (is (every? empty? (map fake/private-branches (vals providers))))))))

(deftest restore-requires-all-holds
  (let [a (fake/fake-store :a)
        b (fake/fake-store :b)
        root (sp/world)
        va (stores/register! root :a a)
        vb (stores/register! root :b b)
        ca {:identity (store/-identity a) :version va}
        cb {:identity (store/-identity b) :version vb}
        offered (atom 0)]
    (try
      (doseq [begin [{:unregistered ca} {:a cb} {:a ca :b (dissoc cb :version)}
                     {:a ca :b (assoc cb :version :missing)}]]
        (is (thrown? Exception
                     (stores/fork! root {:begin begin :init-state (fn [state _] (swap! offered inc) state)}))))
      (is (zero? @offered))
      (is (= {:a va :b vb} (stores/versions root)))
      (finally (close! root)))
    (is (every? empty? (map fake/private-branches [a b])))))

(deftest abandoned-restore-awaits-the-operation
  (let [entered (promise)
        resume (promise)
        completed (promise)
        a (fake/fake-store :a (fn [step]
                                (when (= :branched step)
                                  (deliver entered true)
                                  (when-not (deref resume 10000 false) (throw (ex-info "Blocked" {}))))))
        root (sp/world)
        version (stores/register! root :a a)
        begin {:a {:identity (store/-identity a) :version version}}
        caller (Thread. ^Runnable
                (fn []
                  (try (deliver completed (stores/fork! root {:begin begin}))
                       (catch InterruptedException _ (deliver completed :interrupted)))))]
    (try
      (.start caller)
      (is (true? (deref entered 10000 false)))
      (.interrupt caller)
      (is (= :interrupted (deref completed 10000 nil)))
      (stores/close! root)
      (is (seq (fake/private-branches a)))
      (is (= :closing (:status (stores/status (stores/holder root)))))
      (finally (deliver resume true) (close! root)))
    (is (empty? (fake/private-branches a)))))

(deftest restore-invalidates-inherited-query
  (let [a (fake/fake-store :a)
        root (sp/world)
        base (stores/register! root :a a)
        ref (stores/store-ref root :a)
        query (sp/with-world root (sp/spin (stores/query ref identity)))]
    (try
      (fake/app-write! a :later)
      (stores/refresh! root)
      (is (= #{:later} (sp/value query 10000 ::timeout)))
      (let [child (stores/fork! root {:begin {:a {:identity (store/-identity a) :version base}}})]
        (try
          (is (identical? ref (stores/store-ref child :a)))
          (is (= #{} (sp/value (sp/in-world child query) 10000 ::timeout)))
          (is (= #{:later} (sp/value query 10000 ::timeout)))
          (finally (close! child))))
      (finally (close! root)))))

(deftest policy-denial-before-acceptance
  (let [root (sp/world)
        forbidden (atom nil)
        _ (stores/set-access-check! root #(not= @forbidden [(:operation %) (:phase %)]))
        a (fake/fake-store :a)
        v (stores/register! root :a a)
        source (stores/fork! root)
        target (stores/fork! root)]
    (try
      (add! source :a :helper)
      (let [cs (stores/changes source)]
        (doseq [phase [:use :deliver]]
          (reset! forbidden [:restore phase])
          (is (= ::stores/denied
                 (try (stores/fork! root {:begin {:a {:version v :identity (store/-identity a)}}})
                      (catch Exception e (:type (ex-data e))))))
          (reset! forbidden [:prepare phase])
          (is (= ::stores/denied (:type (ex-data (:error (result (stores/prepare! cs target combine!)))))))
          (reset! forbidden [:adopt phase])
          (is (= ::stores/denied (:type (ex-data (:error (result (stores/land-in-fork! target cs)))))))
          (is (= #{} (stores/view-in target :a identity)))))
      (finally (doseq [w [source target root]] (close! w))))))

(deftest dispatch-check-preserves-an-acknowledged-prefix
  (let [root (sp/world)
        allowed? (atom true)
        _ (stores/set-access-check! root #(or (not= :publish (:operation %)) @allowed?))
        a (fake/fake-store :a #(when (= :published %) (reset! allowed? false)))
        b (fake/fake-store :b)
        _ (stores/register! root :a a)
        _ (stores/register! root :b b)
        child (stores/fork! root)]
    (try
      (doseq [sid [:a :b]] (add! child sid :new))
      (let [{:keys [changes holder]} (result (stores/retain! (stores/changes child)))]
        (try
          (let [plan (stores/publication-plan changes [:a :b])
                outcome (result (stores/publish! root changes plan))]
            (is (= {:status :incomplete :published [:a] :remaining [:b]} (dissoc outcome :error)))
            (is (= ::stores/denied (:type (ex-data (:error outcome)))))
            (is (= #{:new} (stores/view-in root :a identity)))
            (is (= #{} (stores/view-in root :b identity))))
          (finally (close! holder))))
      (finally (close! child) (close! root)))))

(deftest a-read-guard-needs-only-read-authority
  (let [root (sp/world)
        contexts (atom #{})
        _ (stores/set-access-check! root
                                    (fn [{:keys [sid operation operation-context]}]
                                      (when (= sid :guard) (swap! contexts conj operation-context))
                                      (or (not= :guard sid) (= :read operation))))
        _ (stores/register! root :guard (fake/fake-store :guard))
        store (fake/fake-store :late)
        source (stores/fork! root)
        target (stores/fork! root)
        opts {:bindings {:late store}}]
    (try
      (stores/register! source :late store)
      (add! source :late :peer)
      (let [review (stores/changes source [:guard])
            {:keys [changes holder]} (result (stores/prepare! review root nil opts))]
        (try
          (is (= :landed (:status (result (stores/land-in-fork! target changes opts)))))
          (is (= :landed (:status (result (stores/publish! root changes (stores/publication-plan changes [:late]) opts)))))
          (is (= :landed (:status (result (stores/activate! root changes opts)))))
          (is (= #{:prepare :adopt :publish} @contexts))
          (is (= #{:peer} (stores/view-in root :late identity)))
          (finally (close! holder))))
      (finally (doseq [w [source target root]] (close! w))))))

(deftest many-reads-have-one-cut-and-one-delivery-boundary
  (let [root (sp/world)
        allowed? (atom true)
        events (atom [])
        _ (stores/set-access-check! root
                                    (fn [{:keys [sid operation phase]}]
                                      (swap! events conj [sid operation phase])
                                      (and (= operation :read) (or @allowed? (= sid :b)))))
        _ (stores/register! root :a (fake/fake-store :a))
        _ (stores/register! root :b (fake/fake-store :b))
        a (stores/store-ref root :a)]
    (try
      (is (= {:a #{} :b #{}} (stores/view-many root [a :b :a] identity)))
      (is (= [[:a :read :use] [:b :read :use] [:a :read :deliver] [:b :read :deliver]] @events))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"denied"
                            (stores/view-many root [:a :b] (fn [views] (reset! allowed? false) views))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"denied"
                            (stores/view-many root [:a :b] (fn [_] (is false)))))
      (finally (close! root)))))
