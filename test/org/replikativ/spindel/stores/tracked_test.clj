(ns org.replikativ.spindel.stores.tracked-test
  "V1–V6. Force cuts at the physical callback and compare delivered answers
   with the pure read-set model, independently of engine scheduling."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.fake-store :as fake]
            [org.replikativ.spindel.stores.programs :as programs]
            [org.replikativ.spindel.stores.query-model :as m]
            [org.replikativ.spindel.stores.store :as store]
            [org.replikativ.spindel.testing.verify :as verify]))

(use-fixtures :each programs/closing)

(defn- value [h] (sp/value h 5000 ::timeout))
(defn- wait-for [p] (deref p 5000 ::timeout))
(defn- error-type [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))
(defn- edit! [w sid f] (value (sp/with-world w (sp/task (stores/write sid f)))))
(defn- add! [w sid x] (edit! w sid #(swap! % conj x)))

(defn- held-read
  "Hold exactly the first invocation. Another world or restart may proceed."
  [entered resume]
  (let [started? (atom false)]
    (fn [v]
      (when (compare-and-set! started? false true)
        (deliver entered true)
        (when-not (true? (deref resume 15000 false))
          (throw (ex-info "Read not released" {}))))
      v)))

(defn- retainable [s no-op?]
  (reify store/Store
    (-identity [_] (store/-identity s))
    (-head [_] (store/-head s))
    (-view [_ v f] (store/-view s v f))
    (-attempt! [_ root base f]
      (if no-op?
        (do (store/-branch! s root base) [base (f (atom (fake/content s base)))])
        (store/-attempt! s root base f)))
    (-remove! [_ roots] (store/-remove! s roots))
    (-branches [_] (store/-branches s))
    store/Retainable
    (-retain! [_ root v] (store/-branch! s root v) nil)))

(deftest pending-read-across-an-ordinary-cut
  (let [violations (atom [])
        root (sp/world {:verify? true :hook (verify/checking-hook violations)})
        _ (stores/register! root :s (fake/fake-store :s))
        mem (stores/store-ref root :s)
        parent (stores/fork! root)
        entered (promise) resume (promise) first-answer (promise)
        f (held-read entered resume)
        report (sp/with-world parent (sp/spin {:s (stores/query mem f)}))
        seen (atom [])
        stop (sp/observe! report (fn [x _] (swap! seen conj x) (deliver first-answer x)))
        old (-> m/empty-world (m/commit {:s [0 #{}]}) (m/read-entry :slow :s))
        current (-> old (m/commit {:s [1 #{:new}]}) (m/report :fast [:s]) (m/complete :slow))]
    (try
      (is (true? (wait-for entered)))
      (let [child (sp/fork! parent)]
        (is (= #{:new} (add! parent mem :new)))
        (is (= (first (:answers current)) (wait-for first-answer)))
        (is (= (-> old m/fork (m/report :retry [:s]) :answers first)
               (value (sp/in-world child report))))
        (is (identical? mem (stores/store-ref child :s)))
        (is (= #{} (stores/view-in child mem identity))))
      (finally (deliver resume true) (stop)))
    (is (= (first (:answers current)) (value report)))
    (is (= :deleted (:status (stores/await-closed (stores/close! root) 5000))))
    (is (= (:answers current) @seen))
    (is (empty? @violations))))

(deftest a-batch-landing-during-the-second-read
  (let [root (sp/world)
        _ (doseq [sid [:x :y]] (stores/register! root sid (retainable (fake/fake-store sid) false)))
        source (stores/fork! root)
        target (stores/fork! root)
        entered (promise) resume (promise)
        f (held-read entered resume)
        report (sp/with-world target
                 (sp/spin (let [x (stores/query :x identity) y (stores/query :y f)]
                            {:x x :y y})))
        pending (future (value report))
        old (-> m/empty-world (m/commit {:x [0 #{}] :y [0 #{}]})
                (m/read-entry :slow :x) (m/read-entry :slow :y))
        new (-> old (m/commit {:x [1 #{:a}] :y [1 #{:b}]})
                (m/report :fast [:x :y]) (m/complete :slow))]
    (try
      (is (true? (wait-for entered)))
      (let [before (sp/fork! target)]
        (is (= #{:a} (add! source :x :a)))
        (is (= #{:b} (add! source :y :b)))
        (is (= {:status :landed} (wait-for (stores/land-in-fork! target (stores/changes source)))))
        (is (= (:answers new) [(wait-for pending)]))
        (is (= (-> old m/fork (m/report :retry [:x :y]) :answers first)
               (value (sp/in-world before report))))
        (is (= (first (:answers new)) (value (sp/in-world (sp/fork! target) report)))))
      (finally (deliver resume true)))
    (is (= (first (:answers new)) (value report)))))

(deftest close-waits-for-an-invalidated-operation
  (let [root (sp/world) s (fake/fake-store :s)
        _ (stores/register! root :s s)
        entered (promise) resume (promise)
        f (held-read entered resume)
        q (sp/with-world root (sp/spin (stores/query :s f)))
        pending (future (value q))]
    (try
      (is (true? (wait-for entered)))
      (fake/app-write! s :new)
      (stores/refresh! root)
      (is (= #{:new} (wait-for pending)))
      (let [k (stores/close! root)]
        (is (= :closing (:status (stores/status k))))
        (deliver resume true)
        (is (= :deleted (:status (stores/await-closed k 5000)))))
      (finally (deliver resume true)))))

(deftest compare-entries-and-track-only-what-was-read
  (let [root (sp/world)
        reads (atom 0)
        s (fake/fake-store :s #(when (= :view %) (swap! reads inc)))
        descriptor (stores/register! root :s (retainable s true))
        _ (stores/register! root :other (fake/fake-store :other))
        r (stores/store-ref root :s)
        report (sp/with-world root (sp/spin (stores/query r identity)))
        version (sp/with-world root (sp/spin (stores/track-version r)))]
    (is (= descriptor (value version)))
    (is (zero? @reads))
    (is (= #{} (value report)))
    (stores/refresh! root)
    (is (= #{} (value report)))
    (is (= 1 @reads))
    (let [w (sp/fork! root {:mergeable? true})
          q (sp/in-world w report)]
      (is (= 1 @reads))
      (is (= #{} (value q)))
      (is (= #{:x} (add! w :other :x)))
      (is (= ::failed (error-type #(edit! w r (fn [_] (throw (ex-info "failed" {:type ::failed})))))))
      (is (= #{} (value q)))
      (is (= 1 @reads))
      (is (= :done (edit! w r (constantly :done))))
      (is (= descriptor (value (sp/in-world w version))))
      (is (= #{} (value q)))
      (is (= 2 @reads))
      (sp/seal! w)
      (is (true? (sp/merge! root w)))
      (is (= #{} (value report)))
      (is (= 2 @reads) "L12 does not import dependency changes"))
    (fake/app-write! s :committed)
    (stores/refresh! root)
    (is (= #{:committed} (value report)))
    (is (= (:s (stores/versions root)) (value version)))
    (is (= 3 @reads))))

(deftest membership-and-ref-lineage
  (let [w (sp/world)
        q (sp/with-world w
            (sp/spin (when (contains? (stores/track-ids) :s)
                       (stores/query :s identity))))
        s (fake/fake-store :s)
        _ (is (nil? (value q)))
        before (stores/fork! w)
        other (sp/world)
        _ (stores/register! w :s s)
        r (stores/store-ref w :s)]
    (is (= #{} (value q)))
    (is (nil? (value (sp/in-world before q))))
    (is (= ::stores/wrong-binding (error-type #(stores/view-in before r identity))))
    (doseq [world [before other]]
      (stores/register! world :s s)
      (is (= ::stores/wrong-binding
             (error-type #(value (sp/with-world world (sp/spin (stores/query r identity))))))))
    (is (= ::stores/wrong-binding (error-type #(add! before r :bad))))
    (is (= #{} (value (sp/in-world before q))))
    (is (= ::stores/task-only (error-type #(value (sp/with-world w (sp/spin (stores/write r identity)))))))
    (is (= ::stores/task-only (error-type #(value (sp/with-world w (sp/spin (stores/view r identity)))))))
    (is (= #{} (value (sp/with-world w (sp/task (stores/query r identity))))))
    (is (= #{} (value (sp/with-world w (sp/task (stores/view r identity))))))
    (is (= ::stores/unknown-store (error-type #(stores/store-ref w :absent))))))

(deftest no-provider-shadowing-between-plain-forks
  (let [w (sp/world)
        _ (stores/register! w :base (fake/fake-store :base))
        a (sp/fork! w) b (sp/fork! w)
        s (fake/fake-store :same)]
    (stores/register! a :a s)
    (is (= ::stores/taken (error-type #(stores/register! b :b (fake/fake-store :same)))))
    (is (= ::stores/unknown-store (error-type #(stores/store-ref b :b))))
    (is (= (store/-head s) (stores/register! b :b s)))))

(deftest oracle-rejects-stale-and-mixed-answers
  (let [base (m/commit m/empty-world {:x [0 #{}] :y [0 #{}]})
        pending (m/read-entry base :t :x)
        changed (m/commit pending {:x [0 #{}] :y [1 #{:b}]})
        mixed (m/read-entry changed :t :y)]
    (is (empty? (:answers (m/complete mixed :t))))
    (testing "A version-only guard admits an invalidated ticket"
      (is (= [{:x #{} :y #{:b}}] (:answers (m/complete mixed :t :version)))))
    (testing "A missing invalidation leaves an actual spin stale"
      (let [root (sp/world) s (fake/fake-store :s)
            _ (stores/register! root :s s)
            q (sp/with-world root (sp/spin (stores/query :s identity)))]
        (is (= #{} (value q)))
        (fake/app-write! s :canonical)
        (with-redefs [engine/invalidate-state! (constantly nil)] (stores/refresh! root))
        (is (not= (stores/view-in root :s identity) (value q)))))))

(deftest a-replaced-entry-at-the-cut-invalidates-inherited-reads
  (let [root (sp/world {:budget 1}) s (fake/fake-store :s)
        _ (stores/register! root :s s)
        q (sp/with-world root (sp/spin (stores/query :s identity)))
        _ (is (= #{} (value q)))
        _ (fake/app-write! s :child)
        v (store/-head s)
        ;; The canonical branch protects both versions throughout this
        ;; engine-level test. V9 supplies separate retention on restoration.
        init (fn [state _]
               (let [path [::stores/stores :map :s]
                     entry (assoc (get-in state path) :id ::replacement :version v)
                     dep (get-in state [::stores/stores :dependencies :s])]
                 (engine/with-invalidations (assoc-in state path entry) [dep])))
        ;; Create and fork in one gate item. Both worlds inherit a pending
        ;; start. Even the first task in the child must see the replacement.
        [child t] (sp/host-call! root
                                 (fn []
                                   (let [t (sp/with-world root (sp/task (sp/await q)))]
                                     [(sp/fork! root {:init-state init}) t])))]
    (is (= #{:child} (value (sp/in-world child t))))
    (is (= #{} (value t)))
    (is (= #{:child} (value (sp/in-world child q))))
    (is (= #{} (value q)))))

(deftest a-cut-inherits-the-live-check-and-delivery-can-be-refused
  (let [root (sp/world)
        grants (atom #{(engine/world-id root)})
        events (atom [])
        allow? (fn [event] (swap! events conj event) (contains? @grants (:world-id event)))
        _ (stores/set-access-check! root allow?)
        s (fake/fake-store :s)
        v (stores/register! root :s s)
        mem (stores/store-ref root :s)
        child (sp/fork! root)]
    (is (= ::stores/access-established
           (error-type #(stores/set-access-check! child (constantly true)))))
    (is (= #{} (stores/view-in root mem identity)))
    (is (= [:use :deliver] (mapv :phase @events)))
    (is (every? #(and (= v (:version %)) (= (store/-identity s) (get-in % [:registration :identity]))) @events))
    (doseq [read [#(stores/view-in child mem identity)
                  #(value (sp/with-world child (sp/spin (stores/query mem identity))))
                  #(value (sp/with-world child (sp/spin (stores/track-ids))))
                  #(value (sp/with-world child (sp/spin (stores/track-version mem))))
                  #(value (sp/with-world child (sp/task (stores/view mem identity))))
                  #(add! child mem :x)]]
      (is (= ::stores/denied (error-type read))))
    (is (empty? (fake/private-branches s)))
    (doseq [kind [:host :query :view :write]]
      (reset! events [])
      (swap! grants conj (engine/world-id child))
      (let [entered (promise) resume (promise) block (held-read entered resume)
            attempt (future
                      (error-type
                       (fn []
                         (case kind
                           :host (stores/view-in child mem block)
                           :query (value (sp/with-world child (sp/spin (stores/query mem block))))
                           :view (value (sp/with-world child (sp/task (stores/view mem block))))
                           :write (edit! child mem (fn [h] (block (swap! h conj :denied))))))))]
        (try
          (is (true? (wait-for entered)))
          (swap! grants disj (engine/world-id child))
          (finally (deliver resume true)))
        (is (= ::stores/denied (wait-for attempt)) (str kind))
        (is (= [:use :deliver] (mapv :phase @events)))
        (is (= {:s v} (stores/versions child)))))
    (is (= :deleted (:status (stores/await-closed (stores/close! root) 5000))))
    (is (empty? (fake/private-branches s)))))

(deftest pending-query-retries-check-access-in-the-inheriting-world
  (let [root (sp/world)
        _ (stores/set-access-check! root #(= (engine/world-id root) (:world-id %)))
        _ (stores/register! root :s (fake/fake-store :s))
        entered (promise) resume (promise)
        f (held-read entered resume)
        report (sp/with-world root (sp/spin (stores/query :s f)))
        pending (future (value report))]
    (try
      (is (true? (wait-for entered)))
      (let [child (sp/fork! root)]
        (is (= ::stores/denied (error-type #(value (sp/in-world child report))))))
      (finally (deliver resume true)))
    (is (= #{} (wait-for pending)))))

(deftest a-projected-fork-invalidates-membership-and-reads-without-deleting-the-parent
  (let [root (sp/world)
        events (atom [])
        _ (stores/set-access-check! root
                                    (fn [{:keys [sids operation]}]
                                      (when (= operation :membership) (swap! events conj sids))
                                      true))
        s (fake/fake-store :s)
        v (stores/register! root :s s)
        _ (stores/register! root :kept (fake/fake-store :kept))
        parent (stores/fork! root)
        ref (stores/store-ref root :s)
        names (sp/with-world parent (sp/spin (stores/track-ids)))
        cached (sp/with-world parent (sp/spin (stores/query :s identity)))
        review (stores/changes parent [:s])
        _ (is (= #{:s :kept} (value names)))
        _ (is (= #{} (value cached)))
        child (stores/fork! parent {:exclude #{:s}})
        model (-> m/empty-world (m/commit {:s [v #{}] :kept [:v #{}]}) (m/fork #{:s}))]
    (is (= (set (keys (:entries model))) (value (sp/in-world child names)) (last @events)))
    (is (= ::stores/unknown-store (error-type #(value (sp/in-world child cached)))))
    (is (= ::stores/wrong-binding (error-type #(stores/view-in child ref identity))))
    (is (= {} @(stores/changes child)))
    (is (= #{:s} (set (keys @review))))
    (is (= :conflict (:status (wait-for (stores/land-in-fork! child review)))))
    (is (= #{:edited} (add! child :kept :edited)))
    (is (= :landed (:status (wait-for (stores/land-in-fork! parent (stores/changes child))))))
    (is (= #{:edited} (stores/view-in parent :kept identity)))
    (is (= #{} (stores/view-in parent ref identity)))
    (stores/register! child :s s)
    (is (= #{:s :kept} (value (sp/in-world child names))))
    (is (= ::stores/wrong-binding (error-type #(stores/view-in child ref identity))))
    (doseq [opts [{:exclude [:s]} {:exclude #{:missing}}
                  {:exclude #{:s} :begin {:s {:identity (store/-identity s) :version v}}}]]
      (is (= ::stores/invalid-exclusion (error-type #(stores/fork! root opts)))))))

(deftest a-projected-fork-cannot-deliver-an-in-flight-read
  (let [root (sp/world)
        _ (stores/register! root :s (fake/fake-store :s))
        entered (promise) resume (promise)
        f (held-read entered resume)
        report (sp/with-world root (sp/spin (stores/query :s f)))
        pending (future (value report))]
    (try
      (is (true? (wait-for entered)))
      (let [child (stores/fork! root {:exclude #{:s}})]
        (is (= ::stores/unknown-store (error-type #(value (sp/in-world child report))))))
      (finally (deliver resume true)))
    (is (= #{} (wait-for pending)))))
