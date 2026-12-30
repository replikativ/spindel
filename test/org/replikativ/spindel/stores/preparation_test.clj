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
