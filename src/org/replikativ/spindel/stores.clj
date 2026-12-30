(ns org.replikativ.spindel.stores
  "Versions of external stores in worlds (JVM). The rules are in
   docs/engine-spec.md §9, World stores; V1 to V18 below refer to them.

   A world holds the names of store states, never a connection. A fork has the
   versions of its parent at the cut and costs no store access. A `write` works on
   a new private branch and happens when its task goes on; `view` reads exactly
   the version of the world. `close!` removes every private branch that the
   forks under an anchor (`fork!`) made, when nothing can use them any more."
  (:require [clojure.string :as str]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.stores.holder :as holder]
            [org.replikativ.spindel.stores.store :as store]
            [replikativ.logging :as log])
  (:import [java.util.concurrent Executor Executors ThreadFactory]
           [java.util.concurrent.atomic AtomicLong]))

(set! *warn-on-reflection* true)

;; ---------------------------------------------------------------------------
;; Names and threads

(def ^{:doc "Names this process in the private branches it makes (V18)."} session
  (str/replace (str (random-uuid)) "-" ""))

(defonce ^:private ids (AtomicLong.))
(defn- next-id [] (.incrementAndGet ^AtomicLong ids))
(defn- branch-name [] (str "spindel-" session "-" (next-id)))

(defn- threads [prefix]
  (let [n (AtomicLong.)]
    (reify ThreadFactory
      (newThread [_ r] (doto (Thread. r (str prefix (.incrementAndGet n))) (.setDaemon true))))))

;; Threads of the layer, never handed out, so nobody interrupts them (V9). A full
;; queue of operations must not keep a deletion waiting, so it has its own.
(defn- pool [prefix] (delay (Executors/newFixedThreadPool (Long/getLong "spindel.stores.threads" 16) (threads prefix))))
(defonce ^:private operations-pool (pool "spindel-store-"))
(defonce ^:private deletions-pool (pool "spindel-store-deletion-"))
(defn- run-on! [pool f] (.execute ^Executor @pool ^Runnable (bound-fn* f)) nil)

(def ^:private ^:dynamic *inside* "Whether this thread runs a store function `f` or a host action." false)

(defn- fail [type message data] (ex-info message (assoc data :type type)))
(defn- outside! [op]
  (when *inside* (throw (fail ::reentrant "A store function cannot call the store layer (V6)" {:op op}))))
(defn- host! [op]
  (outside! op)
  (when (engine/in-run?) (throw (fail ::host-only "Only store effects can be used in a body" {:op op}))))
(defn- unknown [sid] (fail ::unknown-store "No store is registered under this sid" {:sid sid}))

(def ^:no-doc contentions "How often an attempt can lose before the layer gives up (V4, V14)." 64)

;; ---------------------------------------------------------------------------
;; The state of a world: {:map {sid entry} :base {sid entry} :holder holder},
;; an entry {:id :reg :version}

(defrecord Holder [id parent state done])
(defmethod print-method Holder [k ^java.io.Writer w] (.write w (str "#<stores/Holder " (:id k) ">")))

(defn- new-holder [parent actions] (->Holder (next-id) parent (atom (holder/initial actions)) (promise)))

(def ^:private session-holder
  "The parent of holders that have no other (V9). It is never sealed, and keeps what is open
   and what is owed reachable."
  (new-holder nil nil))

(defn- stores-of [world] (engine/get-in-world world [::stores]))
(defn- holder-of
  "The holder of `world`, without waiting for the world and also after its release. A world
   gets its holder at its birth or with its first registration, and keeps it."
  [world]
  (get-in (engine/peek-state world) [::stores :holder]))

(defn- same? "Entries are compared by identity (V4, V12)." [a b] (= (:id a) (:id b)))

(deftype StoreRef [sid])

(defn- sid-of [st x]
  (if (instance? StoreRef x)
    (let [sid (.-sid ^StoreRef x)]
      (when-not (identical? x (get-in st [:refs sid]))
        (throw (fail ::wrong-binding "This world did not inherit the registration" {:sid sid})))
      sid)
    x))

(defn store-ref
  "The local binding of `sid` in `world`. Accepted by view-in, view, query,
   track-version and write, here and wherever this registration is inherited.
   A separate installation gets its own ref, even at the same checkpoint."
  [world sid]
  (host! :store-ref)
  (or (get-in (stores-of world) [:refs sid]) (throw (unknown sid))))

(defn set-access-check!
  "Install a live host policy before registration and any cuts. Inherited
   bodies consult the same check with the executing world's id. It must be
   nonblocking and grant by literal true. Checks of unchanged guards carry
   :operation :read and :operation-context naming the enclosing operation.
   Setup, inspection and delivery of
   derived or cached values remain trusted host operations."
  [world check]
  (host! :set-access-check!)
  (when-not (ifn? check) (throw (fail ::invalid-access-check "Expected an access function" {})))
  (engine/host-call!
   world
   (fn []
     (let [{:keys [access membership map]} (stores-of world)]
       (when (or access membership (seq map))
         (throw (fail ::access-established "Install the access check before using stores" {})))
       (engine/swap-world! world assoc-in [::stores :access] check)
       nil))))

(defn- check-access!
  ([world st sid operation phase]
   (check-access! world st sid operation phase (get-in st [:map sid])))
  ([world st sid operation phase entry]
   (check-access! world st sid operation phase entry nil))
  ([world st sid operation phase entry context]
   (when-let [check (:access st)]
     (let [event (cond-> {:world-id (engine/world-id world) :sid sid :operation operation :phase phase}
                   context (assoc :operation-context context))]
       (when-not (true? (binding [*inside* true]
                          (check (cond-> (assoc event :registration (:reg entry) :version (:version entry))
                                   (= operation :membership) (assoc :sids (set (keys (:map st))))))))
         (throw (fail ::denied "Store access denied" event)))))))

(defn- check-entries! [world operation phase entries entry-of]
  (let [st (get-in (engine/peek-state world) [::stores])]
    (when (:access st)
      (doseq [[sid x] entries]
        (let [guard? (and (:before x) (= (:before x) (:after x)))]
          (check-access! world st sid (if guard? :read operation) phase (entry-of x)
                         (when guard? operation)))))))

(defn- commit!
  "One gated comparison and installation. An absent input is expected as nil.
   A first registration installs the holder too. Membership and entry sources
   carry no payload. Only the map has the current version."
  ([world expected new] (commit! world expected new nil))
  ([world expected new first-holder]
   (engine/host-call!
    world
    (fn []
      (let [st (stores-of world)
            old (:map st)]
        (if (every? (fn [[sid e]] (same? e (get old sid))) expected)
          (let [added (remove #(contains? old %) (keys new))
                installed (cond-> (update st :map merge new)
                            (and first-holder (not (:holder st))) (assoc :holder first-holder :base {})
                            (seq added) (update :refs (fnil into {}) (map #(vector % (StoreRef. %)) added)))]
            (engine/swap-world! world assoc ::stores installed)
            (when (and (seq added) (:membership st))
              (engine/invalidate-state! (:membership st)))
            (doseq [[sid entry] new
                    :let [dep (get-in st [:dependencies sid])]
                    :when (and dep (not (same? (get old sid) entry)))]
              (engine/invalidate-state! dep))
            true)
          false))))))

(defn- store-of [k identity]
  (or (get-in @(:state k) [:stores identity])
      (some-> (:parent k) (recur identity))))

;; ---------------------------------------------------------------------------
;; Holders (V9, V10)

(declare delete-soon!)

(defn- closed [k op] (fail ::closed "The holder of this world's stores is closed" {:op op :holder (:id k)}))

(defn- enter! "Admits an operation; its id, or nil." [k what]
  (let [id (next-id)]
    (when (contains? (:operations (swap! (:state k) holder/enter-operation id what)) id) id)))
(defn- leave! [k id]
  (swap! (:state k) holder/leave-operation id)
  (delete-soon! k))

(defn- operate!
  "Runs `(f)` as an operation of `k` and gives `deliver` {:value} or {:error}, as data
   (V5), when it has physically ended. `skip?` is asked before it starts."
  [k what skip? f deliver]
  (if-let [id (enter! k what)]
    (run-on! operations-pool
             (fn []
               (deliver (try (if (skip?)
                               {:error (fail ::cancelled "Cancelled before it began" {:op (first what)})}
                               {:value (binding [*inside* true] (f))})
                             (catch Throwable t {:error t})
                             (finally (leave! k id))))))
    (deliver {:error (closed k (first what))})))

(defn- operate-and-wait!
  "For the host. Interrupting the caller does not end the operation."
  [k what f]
  (let [p (promise)]
    (operate! k what (constantly false) f #(clojure.core/deliver p %))
    (let [{:keys [value error]} @p] (if error (throw error) value))))

(defn- step! [k [step a b]]
  (binding [*inside* true]
    (case step
      (:before :after) (a)
      :remove (store/-remove! (store-of k a) b)
      :finish nil)))

(defn- delete!
  "V10, by the thread that claimed it. The store of a registration can belong to a parent
   holder, which waits for this one."
  [k]
  (let [step (holder/next-step @(:state k))
        error (try (step! k step) nil (catch Throwable t t))]
    (if error
      (do (swap! (:state k) holder/step-failed step error)
          (log/warn ::deletion-step-failed {:holder (:id k) :step (first step) :error error}))
      (do (swap! (:state k) holder/step-done step)
          (if (= :finish (first step))
            (do (swap! (:state (:parent k)) holder/leave-child (:id k))
                (delete-soon! (:parent k))
                (deliver (:done k) true))
            (recur k))))))

(defn- delete-soon! "Claims the deletion of `k` if it is due (V10)." [k]
  (let [[old new] (swap-vals! (:state k) holder/claim)]
    (when (and (:working? new) (not (:working? old))) (run-on! deletions-pool #(delete! k)))))

(defn- anchor-done! [k]
  (swap! (:state k) holder/anchor-done)
  (delete-soon! k))

(defn- refused! "The construction of `k` certainly failed, or is given up (V9)." [k]
  (swap! (:state k) holder/give-up)
  (delete-soon! k))

(defn- anchor! "From now on `k` keeps `world` and learns of its completion, unless it was given up."
  [k world]
  (when (identical? world (:anchor (swap! (:state k) holder/anchor world (engine/world-id world))))
    (engine/on-complete world #(anchor-done! k))
    true))

(defn- child-of! "A new holder, if `parent` admits it." [parent actions]
  (let [k (new-holder parent actions)]
    (if (contains? (:children (swap! (:state parent) holder/enter-child (:id k) k)) (:id k))
      k
      (throw (closed parent :fork!)))))

(defn- retry-below! [k]
  (let [{:keys [children]} (swap! (:state k) holder/retry)]
    (delete-soon! k)
    (run! retry-below! (vals children))))

(defn- close-holder! [k]
  (let [{:keys [anchor]} (swap! (:state k) (comp holder/seal holder/retry))]
    (when anchor (engine/without-inline-turns #(engine/release-world! anchor))) ; does not wait
    (delete-soon! k)
    k))

;; ---------------------------------------------------------------------------
;; The host's side

(defn holder
  "The holder of `world`'s stores, for `status`, `close!` and `await-closed`. Nil if the
   world has no stores."
  [world]
  (host! :holder)
  (holder-of world))

(defn versions "The store map of `world`, {sid version}." [world]
  (host! :versions)
  (update-vals (:map (stores-of world)) :version))

(defn- head [sid store]
  (or (store/-head store) (throw (fail ::no-version "The canonical branch has no version" {:sid sid}))))

(defn- with-root!
  "Record the root before dispatch. A definite collision grants no ownership."
  [k identity reserve]
  (let [branch (branch-name)]
    (swap! (:state k) holder/note-branch identity branch)
    (let [result (reserve branch)]
      (when (= ::store/root-exists result)
        (swap! (:state k) update-in [:branches identity] disj branch)
        (throw (fail ::store/root-exists "Private root already exists" {:root branch})))
      result)))

(defn- commit-registration!
  "One item of `world`: it gets the entry, and `k` as its holder if it has none. ::done, or why not."
  [world k sid store entry]
  (engine/host-call!
   world
   (fn []
     (let [{:keys [map holder]} (stores-of world) identity #(get-in % [:reg :identity])]
       (cond (and holder (not (identical? k holder))) ::again ; another first registration was faster
             (or (contains? map sid) (some #(= (identity entry) (identity %)) (vals map))) ::taken
             (not (or holder (anchor! k world))) ::given-up
             ;; Plain forks can register concurrently in one shared holder.
             ;; A different existing binding cannot serve this provider.
             :else (let [s (swap! (:state k) holder/add-store (identity entry) store)]
                     (when (:deleted? s) (throw (closed k :register)))
                     (if (identical? store (get-in s [:stores (identity entry)]))
                       (do (commit! world {sid nil} {sid entry} k) ::done)
                       ::taken)))))))

(defn register!
  "V1: registers `store` as `sid` in `world` at the present head of its canonical
   branch, and returns that version. The first registration makes a world without
   a holder an anchor, also a root world. From now on, until the holder is deleted, the
   canonical branch may only grow, and no collection may drop its history (V17)."
  [world sid store]
  (host! :register!)
  (when (instance? StoreRef sid)
    (throw (fail ::invalid-sid "A registration ref cannot be used as a store id" {})))
  (let [found (holder-of world)
        k (or found (child-of! session-holder nil))
        [outcome {:keys [reg version]}]
        (try (let [[identity version] (operate-and-wait! k [:register sid] #(vector (store/-identity store) (head sid store)))
                   entry {:id (next-id) :reg {:identity identity :origin version} :version version}]
               [(commit-registration! world k sid store entry) entry])
             (finally (when-not found (refused! k))))]
    (case outcome
      ::again (recur world sid store)
      ::taken (throw (fail ::taken "This sid, or this store, is already registered in the world" {:sid sid :store (:identity reg)}))
      version)))

(defn- at-cut [cut replacements]
  (reduce-kv (fn [m sid e]
               (if (= (:version e) (get-in cut [sid :version]))
                 m
                 (assoc m sid e)))
             cut replacements))

(defn- begin [state holder {:keys [overrides basis]} exclude]
  (let [cut (get-in state [::stores :map] {})
        selected (if (seq exclude) (apply dissoc cut exclude) cut)
        entries (at-cut selected overrides)
        ;; An unchanged guard must have one entry even if its parent moved.
        base (if basis (at-cut entries (at-cut selected basis)) entries)
        initialized (cond-> (update state ::stores assoc :map entries :base base :holder holder :resumed? (some? basis))
                      (seq exclude) (update-in [::stores :refs] #(apply dissoc % exclude)))]
    (if (identical? cut entries)
      initialized
      (let [changed (remove #(same? (cut %) (entries %)) (keys overrides))
            deps (keep (get-in state [::stores :dependencies] {}) (concat changed exclude))
            membership (get-in state [::stores :membership])]
        (engine/with-invalidations initialized
          (cond-> deps (and (seq exclude) membership) (conj membership)))))))

(defn- construct!
  "In one item of world. The child's holder has already entered its parent."
  [world {:keys [init-state] :as opts} k overrides]
  (let [child (try (engine/fork! world (assoc (select-keys opts [:mergeable?])
                                              :init-state (fn [state info]
                                                            ;; the layer's fields are its own, whatever the host makes of the state
                                                            (begin (assoc (if init-state (init-state state info) state) ::stores (::stores state))
                                                                   k overrides (:exclude opts)))))
                   (catch Throwable t
                     ;; F7: the engine reports an accepted child in its exception
                     (if-let [child (when (hs/condition? t :released) (:child (ex-data t)))] (anchor! k child) (refused! k))
                     (throw t)))]
    (try (anchor! k child) (catch Throwable t (close-holder! k) (throw t)))
    child))

(declare protect!)

(defn- checkpoint-entries [cut checkpoints]
  (into {} (for [[sid {:keys [identity version]}] checkpoints
                 :let [reg (get-in cut [sid :reg])]]
             (do (when-not (and reg (= identity (:identity reg)) (some? version))
                   (throw (fail ::invalid-checkpoint "Checkpoint does not match the registration" {:sid sid})))
                 [sid {:reg reg :version version :id (next-id)}]))))

(defn- restore-fork! [world {:keys [begin review-basis exclude] :as opts} accept!]
  ;; V1 makes the parent holder and registrations stable. Versions and
  ;; membership can move while we protect the host's pinned checkpoints.
  (let [{:keys [holder map]} (stores-of world)
        overrides (checkpoint-entries map begin)
        basis (when review-basis (checkpoint-entries map review-basis))
        check! (fn [phase]
                 (check-entries! world :restore phase overrides identity)
                 (when basis (check-entries! world :restore phase basis identity)))
        k (child-of! holder opts)]
    (operate-and-wait!
     k [:begin (vec (keys overrides))]
     (fn []
       (try
         (check! :use)
         (protect! k k overrides nil)
         (doseq [[sid {:keys [reg version]}] overrides]
           (let [s (store-of k (:identity reg))
                 prior (get-in basis [sid :version])]
             (store/-view s version (constantly true))
             (when (and basis (not= prior version))
               ;; The retained step protects its ancestry (V15). A sibling
               ;; snapshot cannot legitimize an arbitrary change of base.
               (when-not (and (satisfies? store/ConditionalPublication s)
                              (true? (store/-includes? s version prior)))
                 (throw (fail ::invalid-checkpoint "Step does not include its review basis" {:sid sid})))
               (store/-view s prior (constantly true)))))
         (engine/host-call!
          world
          (fn []
            (check! :deliver)
            (let [cut (:map (stores-of world))]
              (when (and basis (not= (set (keys basis)) (set (keys (apply dissoc cut exclude)))))
                (throw (fail ::invalid-checkpoint "Resume requires the complete authorized cut" {})))
              (accept! k {:overrides overrides :basis basis}))))
         ;; A caller interrupted before the fork can give it up while
         ;; retention is running. Only this worker may abandon the holder.
         (finally (refused! k)))))))

(defn fork!
  "V9: a host fork of `world` that is an anchor. It has a holder of its own, so
   `close!` removes the branches made in it and in the forks below it. Options:
     :init-state, :mergeable?   as for `spindel.core/fork!`
     :exclude  a set of existing sids absent in this new cut and its base.
               Prior knowledge and already prepared guards are unaffected.
     :begin    {sid {:identity physical-key :version checkpoint}}. Restore
               existing names from authorized, independently pinned versions.
               Each must be retainable and readable before the fork.
     :review-basis   Resume the original cut from a trusted host record.
               Same format as :begin. Both maps must cover the complete
               nonempty cut. Each :begin step must include its basis.
               Unchanged members become mandatory review guards.
     :before   a function without arguments, run when the fork has completed and
               nothing uses its stores any more, before its branches are removed
     :after    one that is run after that
   Both run once; one that throws is owed until `close!` or `retry!` is called."
  ([world] (fork! world nil))
  ([world opts]
   (host! :fork!)
   (when-let [unknown (seq (remove #{:init-state :mergeable? :before :after :begin :review-basis :exclude} (keys opts)))]
     (throw (fail ::unknown-options "Unknown options" {:options (vec unknown)})))
   (when (and (contains? opts :begin) (not (map? (:begin opts))))
     (throw (fail ::invalid-checkpoint "Expected a checkpoint map" {})))
   (when (contains? opts :review-basis)
     (let [{:keys [begin review-basis]} opts]
       (when-not (and (seq begin) (map? review-basis) (= (set (keys begin)) (set (keys review-basis))))
         (throw (fail ::invalid-checkpoint "Resume needs matching step and review basis maps" {})))))
   (when (contains? opts :exclude)
     (let [exclude (:exclude opts)
           cut (:map (stores-of world))]
       ;; V1 registrations are monotone within the parent. Validate before
       ;; any retention, including a possible overlapping checkpoint.
       (when-not (and (set? exclude)
                      (every? #(and (contains? cut %) (not (contains? (:begin opts) %))) exclude))
         (throw (fail ::invalid-exclusion "Exclude present sids disjoint from :begin" {})))))
   ;; The item goes on when its caller stops waiting. Who is first decides: the item, with the
   ;; holder, or the caller, and then nobody gets the fork and the layer closes it.
   (let [decided (atom nil)
         accept! (fn [k overrides]
                   (when-not @decided
                     (let [child (construct! world opts k overrides)]
                       (when-not (compare-and-set! decided nil k) (close-holder! k))
                       child)))]
     (try
       (if (seq (:begin opts))
         (restore-fork! world opts accept!)
         (engine/host-call! world
                            #(when-not @decided
                               (let [k (child-of! (or (:holder (stores-of world)) session-holder) opts)]
                                 (or (accept! k nil) (refused! k))))))
       (catch Throwable t
         (when-not (compare-and-set! decided nil ::given-up) (close-holder! @decided))
         (throw t))))))

(defn view-in
  "V3 for the host: `(f view)` on the version that `world` has of `sid`. See `view`."
  [world sid f]
  (host! :view-in)
  (let [{:keys [map holder] :as st} (stores-of world)
        sid (sid-of st sid)
        {:keys [reg version]} (or (get map sid) (throw (unknown sid)))]
    (try
      (operate-and-wait! holder [:view sid]
                         #(do (check-access! world st sid :read :use)
                              (store/-view (store-of holder (:identity reg)) version f)))
      (finally (check-access! world st sid :read :deliver)))))

(defn view-many
  "V3 for the host. Invoke f with {sid view} from one immutable world map.
   All views remain scoped to this callback, including the first while
   opening the last. As with view-in, realize the result before returning
   and do not re-enter Spindel. Accepts ids or inherited store refs."
  [world sids f]
  (host! :view-many)
  (let [{:keys [holder] :as st} (stores-of world)
        ids (distinct (mapv #(sid-of st %) sids))
        entries (mapv (fn [sid] [sid (or (get (:map st) sid) (throw (unknown sid)))]) ids)]
    (letfn [(open [remaining views]
              (if-let [[sid {:keys [reg version]}] (first remaining)]
                (store/-view (store-of holder (:identity reg)) version
                             #(open (next remaining) (assoc views sid %)))
                (f views)))]
      (if (seq entries)
        (try
          (operate-and-wait! holder [:view-many (mapv first entries)]
                             #(do (doseq [[sid entry] entries] (check-access! world st sid :read :use entry))
                                  (open entries {})))
          (finally (doseq [[sid entry] entries] (check-access! world st sid :read :deliver entry))))
        (binding [*inside* true] (f {}))))))

;; A change set borrows the source holder. Dereferencing it gives just the
;; reviewed data. Later writes in the source do not change this value.
(deftype ChangeSet [holder entries]
  clojure.lang.IDeref
  (deref [_] entries))

(defn changes
  "V11. Freeze changes in an anchor relative to its fork, optionally requiring
   unmodified sids as read dependencies. An explicit resume guards every
   unchanged original member. Keep the source open until admission."
  ([world] (changes world []))
  ([world unchanged]
   (host! :changes)
   (let [{:keys [holder base map resumed?]} (stores-of world)]
     (when-not (and holder (engine/derived? world) (= (engine/world-id world) (:world @(:state holder))))
       (throw (fail ::not-an-anchor "Review a stores/fork! anchor" {})))
     (let [guards (set unchanged)]
       (doseq [sid guards]
         (when-not (and (contains? base sid) (same? (base sid) (map sid)))
           (throw (fail ::invalid-guard "A dependency must be inherited and unchanged" {:sid sid}))))
       (ChangeSet. holder
                   (into {} (for [[sid after] map
                                  :let [before (base sid)]
                                  :when (or resumed? (contains? guards sid) (not (same? before after)))]
                              [sid {:before before :after after}])))))))

(defn select-changes
  "Choose changed sids for one decision. All unchanged dependencies follow."
  [^ChangeSet reviewed sids]
  (let [selected (set sids)]
    (doseq [sid selected]
      (when-not (contains? @reviewed sid) (throw (unknown sid))))
    (ChangeSet. (.-holder reviewed)
                (into {} (filter (fn [[sid {:keys [before after]}]]
                                   (or (contains? selected sid) (same? before after)))) @reviewed))))

(defn- additions [entries]
  (into #{} (keep (fn [[sid pair]] (when (nil? (:before pair)) sid))) entries))

(defn- distinct-stores? [current entries]
  (let [m (merge current (update-vals entries :after))]
    (= (count m) (count (into #{} (map #(get-in % [:reg :identity])) (vals m))))))

(defn- matches-base? [entries current]
  (and (every? (fn [[sid {:keys [before]}]] (same? before (get current sid))) entries)
       (distinct-stores? current entries)))

(defn- check-bindings! [entries bindings]
  (when-not (= (additions entries) (set (keys bindings)))
    (throw (fail ::unsupported "Supply a target binding for each new registration" {})))
  (doseq [[sid s] bindings]
    (when-not (= (store/-identity s) (get-in entries [sid :after :reg :identity]))
      (throw (fail ::wrong-store "Binding names another store" {:sid sid})))))

(defn- provider [k bindings sid entry]
  (or (get bindings sid) (store-of k (get-in entry [:reg :identity]))))

(defn- protect! [source k entries bindings]
  ;; Check support for the whole set before the first allocation. An
  ;; independent holder must be able to remove its roots without its source.
  (let [stores (into {} (for [[sid e] entries
                              :let [s (provider source bindings sid e)]]
                          (do (when-not (satisfies? store/Retainable s)
                                (throw (fail ::unsupported "Store cannot retain a version" {:sid sid})))
                              [sid s])))]
    (doseq [[sid {:keys [reg version]}] entries]
      (let [identity (:identity reg)
            s (stores sid)]
        (when-not (identical? source k)
          (swap! (:state k) holder/add-store identity s))
        (with-root! k identity #(store/-retain! s % version))))))

(defn- with-review! [what make-entries finish]
  (let [k (child-of! session-holder {:unanchored? true})
        id (enter! k what)]
    (try
      (let [entries (make-entries k)]
        (finish k (ChangeSet. k entries)))
      (catch Throwable t
        (refused! k)
        (throw t))
      (finally (leave! k id)))))

(defn- retain-entries! [source entries bindings what finish]
  (with-review! what (fn [k] (protect! source k (update-vals entries :after) bindings) entries) finish))

(defn- retained [k changes] {:status :retained :holder k :changes changes})

(defn- retained-roots [k entries]
  (let [branches (:branches @(:state k))]
    (update-vals entries #(get branches (get-in % [:after :reg :identity])))))

(defn- submit-review! [source what run]
  (let [result (promise)]
    (operate! source what (constantly false) run
              (fn [{:keys [value error]}]
                (deliver result (if error {:status :failed :error error} value))))
    result))

(defn retain!
  "V15. Returns a promise of {:status :retained :holder k :changes reviewed}
   or {:status :failed :error t}. Close k when the review and all its parts
   are done. Keep the underlying stores open until k has been deleted."
  [^ChangeSet reviewed]
  (host! :retain!)
  (let [source (.-holder reviewed)
        what [:retain (vec (keys @reviewed))]]
    (submit-review! source what
                    #(retain-entries! source @reviewed nil what retained))))

(defn view-change
  "Read :before, :after or the registration's :origin through the holder.
   A late registration has an origin even when it has no entry before."
  [^ChangeSet reviewed sid side f]
  (host! :view-change)
  (when-not (#{:before :after :origin} side)
    (throw (fail ::invalid-side "Expected :before, :after or :origin" {:side side})))
  (let [k (.-holder reviewed)
        entry (get-in @reviewed [sid (if (= :origin side) :after side)])
        reg (:reg (or entry (throw (unknown sid))))
        version (if (= :origin side) (:origin reg) (:version entry))]
    (operate-and-wait! k [:view-change sid side]
                       #(store/-view (store-of k (:identity reg)) version f))))

(defn- submit-target!
  "Admit both inputs through physical completion. A root with no registrations
   yet gets a provisional holder. Only activation can anchor it."
  [target ^ChangeSet reviewed what failure run]
  (let [found (holder-of target)
        k (or found (child-of! session-holder nil))
        result (promise)
        failed #(assoc failure :status :failed :error %)]
    (if-let [id (enter! k what)]
      (operate! (.-holder reviewed) what (constantly false)
                #(run k)
                (fn [{:keys [value error]}]
                  (when-not found (refused! k))
                  (leave! k id)
                  (deliver result (if error (failed error) value))))
      (deliver result (failed (closed k (first what)))))
    result))

(defn- target-map [target k]
  (let [{:keys [holder map]} (stores-of target)]
    (when (and holder (not (identical? holder k)))
      (throw (fail ::contention "Another first registration won" {})))
    map))

(defn- accept-bindings [state stores branches]
  ;; Another world can share this holder. Check all local bindings in the
  ;; same swap that takes responsibility for the staged roots.
  (doseq [[identity s] stores
          :let [existing (get-in state [:stores identity])]]
    (when (and existing (not (identical? existing s)))
      (throw (fail ::taken "A different provider owns this binding" {:identity identity}))))
  (-> state
      (update :stores merge stores)
      (update :branches #(merge-with into % branches))))

(defn- adopt! [target k entries bindings]
  (check-entries! target :adopt :use entries :after)
  (check-bindings! entries bindings)
  (if-not (matches-base? entries (target-map target k))
    :conflict
    (let [writes (into {} (for [[sid {:keys [before after]}] entries
                                :when (not (same? before after))]
                            [sid after]))
          stage (when (seq bindings) (child-of! k {:unanchored? true}))]
      (try
        (protect! k k (apply dissoc writes (keys bindings)) nil)
        (when stage
          (protect! k stage (select-keys writes (keys bindings)) bindings))
        (engine/host-call!
         target
         (fn []
           (if (matches-base? entries (target-map target k))
             (do
               (check-entries! target :adopt :deliver entries :after)
               (when stage
                 (let [{:keys [stores branches]} @(:state stage)]
                   (swap! (:state k) accept-bindings stores branches)
                   (swap! (:state stage) assoc :branches {})))
               (commit! target (update-vals entries :before) writes)
               :landed)
             :conflict)))
        (finally (when stage (refused! stage)))))))

(defn land-in-fork!
  "V12. Returns a promise of {:status :landed}, {:status :conflict} or
   {:status :failed :error t}. For new registrations supply :bindings
   {sid target-provider}. Keep them open through target deletion.
   Neither a timeout nor closing the source cancels an admitted operation."
  ([target reviewed] (land-in-fork! target reviewed {}))
  ([target reviewed {:keys [bindings]}]
   (host! :land-in-fork!)
   (when-not (engine/derived? target)
     (throw (fail ::root "Canonical publication is a different operation" {})))
   (when-not (holder-of target)
     (throw (fail ::not-an-anchor "Target needs a holder" {})))
   (submit-target! target reviewed [:land (vec (keys @reviewed))] {}
                   (fn [k] {:status (adopt! target k @reviewed bindings)}))))

;; Keep the world calls on the coordinator. Only the head reads are store
;; operations. Publication already holds admission for its entire refresh.
(defn- refresh-world! [world read-heads]
  (loop [n 0]
    (let [{entries :map holder :holder} (stores-of world)
          heads (when holder
                  (read-heads holder
                              #(into {} (for [[sid {:keys [reg]}] entries]
                                          [sid (head sid (store-of holder (:identity reg)))]))))
          new (into {} (for [[sid version] heads :when (not= version (:version (entries sid)))]
                         [sid (assoc (entries sid) :id (next-id) :version version)]))]
      (cond (or (empty? new) (commit! world entries new)) (update-vals (:map (stores-of world)) :version)
            (< n contentions) (recur (inc n))
            :else (throw (fail ::contention "Others changed the world's stores each time" {:op :refresh!}))))))

(defn refresh!
  "V14: sets the entries of the root world `world` to the present heads of their
   canonical branches, and returns its versions. The heads are read one after another."
  [world]
  (host! :refresh!)
  (when (engine/derived? world) (throw (fail ::not-a-root "Only a root world follows the canonical branches" {})))
  (refresh-world! world #(operate-and-wait! %1 [:refresh] %2)))

(defn- preparation [entries current bindings requested]
  (when (and (distinct-stores? current entries)
             (every? #(contains? entries %) requested))
    (reduce-kv
     (fn [plan sid {:keys [before after]}]
       (let [t (get current sid)
             force? (contains? requested sid)]
         (cond
           (and t (not= (:reg t) (:reg after))) (reduced nil)
           (and before (nil? t)) (reduced nil)
           (same? before after) (if (and (not force?) (same? before t)) plan (reduced nil))
           (nil? t) (let [v (head sid (get bindings sid))]
                      (if (or force? (not= v (get-in after [:reg :origin])))
                        (assoc plan sid {:version v :reg (assoc (:reg after) :origin v)})
                        plan))
           (and (nil? before) (not force?)) (reduced nil)
           (or force? (not (same? t before))) (assoc plan sid t)
           :else plan)))
     {} entries)))

(defn- resolve-change! [k source s sid {:keys [before after]} base resolve!]
  (let [{:keys [reg version]} base
        identity (:identity reg)
        original (store-of source identity)
        attempt (fn [old proposed target]
                  (with-root! k identity
                    #(store/-attempt! s % version
                                      (fn [writer]
                                        (resolve! (cond-> {:sid sid :writer writer :before (when before old)
                                                           :after proposed :target target}
                                                    (nil? before) (assoc :origin old)))))))
        views (fn [old]
                (store/-view original (:version after)
                             (fn [proposed] (store/-view s version #(attempt old proposed %)))))]
    (swap! (:state k) holder/add-store identity s)
    (let [original-base (if before (:version before) (get-in after [:reg :origin]))
          [v _] (store/-view original original-base views)]
      {:before (when (:id base) base)
       :after {:id (next-id) :reg reg :version v}})))

(defn prepare!
  "V16. Prepare a new independently retained review against one target snapshot.
   For a moved entry (or a sid named in :merge), resolve! takes a map of :sid,
   immutable views :before (nil for a new registration), :after, :target and a
   private :writer at the target. A new registration adds an :origin view of
   its original canonical version. Throw to refuse. A changed read guard conflicts.
   Supply :bindings as for land-in-fork!. Returns a promise as for retain! or
   {:status :conflict}. Keep all providers open through holder deletion."
  ([reviewed target resolve!] (prepare! reviewed target resolve! {}))
  ([^ChangeSet reviewed target resolve! {:keys [bindings merge]}]
   (host! :prepare!)
   (let [entries @reviewed
         what [:prepare (vec (keys entries))]]
     (submit-target!
      target reviewed what {}
      (fn [target-k]
        (check-entries! target :prepare :use entries :after)
        (check-bindings! entries bindings)
        (when (and (not (engine/derived? target)) (identical? target-k (holder-of target)))
          (refresh-world! target (fn [_ f] (f))))
        (let [current (target-map target target-k)
              merges (preparation entries current bindings (set merge))]
          (if (or (nil? merges) (and (seq merges) (nil? resolve!)))
            {:status :conflict}
            (with-review!
              what
              (fn [k]
                (let [carried (apply dissoc entries (keys merges))]
                  (protect! target-k k (update-vals carried :after) bindings)
                  (reduce-kv (fn [cs sid base]
                               (let [s (if (:id base)
                                         (store-of target-k (get-in base [:reg :identity]))
                                         (get bindings sid))]
                                 (assoc cs sid (resolve-change! k (.-holder reviewed) s sid
                                                                (entries sid) base resolve!))))
                             carried merges)))
              (fn [k changes]
                (check-entries! target :prepare :deliver @changes :after)
                (retained k changes))))))))))

(defn- require-retained! [^ChangeSet reviewed]
  (let [k (.-holder reviewed)]
    (when-not (and (nil? (:world @(:state k))) (:anchor-done? @(:state k)))
      (throw (fail ::not-retained "Retain the change set before publication" {})))
    k))

(defn- base-version [{:keys [before after]}]
  (if before (:version before) (get-in after [:reg :origin])))

(defn- valid-order? [entries order]
  (let [writes (into #{} (keep (fn [[sid {:keys [before after] :as pair}]]
                                 (when (if before
                                         (not (same? before after))
                                         (not= (base-version pair) (:version after)))
                                   sid))) entries)]
    (and (vector? order) (or (seq writes) (seq (additions entries)))
         (= writes (set order)) (= (count writes) (count order)))))

(defn publication-plan
  "V13. Freeze the order and exact retained entries to authorize and record.
   Order only backend moves. A pure attachment needs no backend move."
  [reviewed order]
  (host! :publication-plan)
  (let [entries @reviewed
        k (require-retained! reviewed)]
    (when-not (valid-order? entries order)
      (throw (fail ::invalid-order "Order each backend move exactly once" {})))
    {:format 2 :session session :entries entries :order order :roots (retained-roots k entries)}))

(defn- compatible? [current sid {:keys [before after]}]
  (let [reg (get-in current [sid :reg])]
    ;; A root reopened after a crash may have registered its existing
    ;; stores at newer origins. An adoption must keep its approved origin.
    (if before
      (= (:identity reg) (get-in after [:reg :identity]))
      (or (nil? reg) (= reg (:reg after))))))

(defn- publishable? [s]
  (and (satisfies? store/ConditionalPublication s) (store/-can-publish? s)))

(defn- includes-version? [s actual version]
  (or (= actual version) (store/-includes? s actual version)))

(defn- verify-record! [source current {:keys [entries order session roots] :as plan} bindings]
  (when-not (and (map? entries) (map? roots)
                 (or (= 2 (:format plan))
                     (and (not (contains? plan :format)) (every? :before (vals entries))))
                 (every? #(and (map? %) (contains? % :before)) (vals entries))
                 (string? session) (re-matches #"[0-9a-f]{32}" session)
                 (= (set (keys entries)) (set (keys roots)))
                 (valid-order? entries order) (distinct-stores? current entries))
    (throw (fail ::invalid-plan "Incomplete publication record" {})))
  (check-bindings! entries bindings)
  (let [writes (set order)]
    (doseq [[sid {:keys [before after] :as pair}] entries]
      (let [s (provider source bindings sid after)
            names (get roots sid)]
        (when-not (and s (get-in after [:reg :identity])
                       (some? (get-in after [:reg :origin]))
                       (compatible? current sid pair)
                       (or (nil? before) (= (:reg before) (:reg after)))
                       (every? #(and (integer? (:id %)) (some? (:version %)))
                               (if before [before after] [after]))
                       (set? names) (seq names)
                       (every? #(and (string? %)
                                     (= session (second (re-matches #"spindel-([0-9a-f]{32})-\d+" %)))) names))
          (throw (fail ::invalid-plan "Registration or protection does not match" {:sid sid})))
        (if (contains? writes sid)
          (when-not (and (publishable? s) (includes-version? s (:version after) (base-version pair)))
            (throw (fail ::invalid-plan "Cannot verify the recorded publication lineage" {:sid sid})))
          (when (and before (not= before after))
            (throw (fail ::invalid-plan "A read dependency changed in the record" {:sid sid}))))))))

(defn- observe [k sid {:keys [before after] :as pair}]
  (let [s (store-of k (get-in after [:reg :identity]))]
    (try
      (let [actual (head sid s)]
        (cond
          (same? before after) (if (= actual (:version before)) :unchanged :diverged)
          (includes-version? s actual (:version after)) :included
          (= actual (base-version pair)) :pending
          :else :diverged))
      (catch Exception _ :unknown))))

(defn- fresh-entries [{:keys [before after]}]
  ;; Never compare a dead process's numeric IDs with those of a live fork.
  (let [base (when before (assoc before :id (next-id)))]
    {:before base :after (if (same? before after) base (assoc after :id (next-id)))}))

(defn recover!
  "V18. Rebind a trusted journal record after physical quiescence, while
   old protections remain live. Supply :bindings for new registrations.
   Returns independent holds and per-store observations. Does not dispatch,
   activate a registration, release old roots or confer a new approval."
  ([root plan] (recover! root plan {}))
  ([root plan {:keys [bindings]}]
   (host! :recover!)
   (when (engine/derived? root)
     (throw (fail ::not-a-root "Recovery requires a canonical root" {})))
   (let [source (or (holder-of root) session-holder)
         what [:recover (:order plan)]]
     (submit-review!
      source what
      (fn []
        (verify-record! source (target-map root source) plan bindings)
        (let [entries (update-vals (:entries plan) fresh-entries)]
          (retain-entries! source entries bindings what
                           (fn [k changes]
                             {:status :recovered :holder k :changes changes
                              :roots (retained-roots k entries)
                              :observations (into {} (for [[sid pair] entries]
                                                       [sid (observe k sid pair)]))}))))))))

(defn- publish-ordered! [target stores entries order]
  (when (empty? order) (check-entries! target :publish :deliver entries :after))
  (loop [published [] todo order]
    (if (empty? todo)
      {:status :landed :published published :remaining []}
      (let [sid (first todo)
            pair (get entries sid)
            prepared (get-in pair [:after :version])
            denied (try (check-entries! target :publish :deliver entries :after)
                        (catch Throwable t t))
            result (when-not denied
                     (try (store/-publish! (get stores sid) (base-version pair) prepared)
                          (catch Throwable t t)))]
        (cond
          denied
          {:status (if (seq published) :incomplete :failed) :published published :remaining todo :error denied}

          (= ::store/stale-head result)
          {:status (if (seq published) :incomplete :conflict) :published published :remaining todo}

          (= prepared result)
          (recur (conj published sid) (subvec todo 1))

          :else
          {:status :unknown :published published :unknown sid :remaining (subvec todo 1)
           :error (if (instance? Throwable result) result
                      (fail ::invalid-outcome "Store did not acknowledge the prepared version" {:sid sid}))})))))

(defn- publish-reviewed! [target k {:keys [entries order]} bindings]
  (check-entries! target :publish :use entries :after)
  (check-bindings! entries bindings)
  (let [current (target-map target k)
        stores (into {} (for [[sid {:keys [after]}] entries]
                          [sid (provider k bindings sid after)]))]
    (if-not (and (matches-base? entries current)
                 (every? (fn [[sid s]] (= (base-version (get entries sid)) (head sid s))) stores))
      {:status :conflict :published [] :remaining order}
      (do
        (doseq [sid order]
          (when-not (publishable? (get stores sid))
            (throw (fail ::unsupported "Store cannot compare and publish a canonical version" {:sid sid}))))
        (let [outcome (publish-ordered! target stores entries order)]
          ;; A refresh failure must preserve the known physical outcomes.
          (if (and (seq (:published outcome)) (identical? k (holder-of target)))
            (try
              (refresh-world! target (fn [_ f] (f)))
              outcome
              (catch Throwable t
                (assoc outcome :refresh-error t
                       :status (if (= :unknown (:status outcome)) :unknown :incomplete))))
            outcome))))))

(defn publish!
  "V13. Record and authorize the plan durably. Exclude changes to grants,
   registrations and read dependencies. Supply :bindings for new registrations.
   Dispatch does not install them. Keep the promise and the review open
   until physical completion and reconciliation. Never retries a publication."
  ([target reviewed approved] (publish! target reviewed approved {}))
  ([target reviewed approved {:keys [bindings]}]
   (host! :publish!)
   (when (engine/derived? target)
     (throw (fail ::not-a-root "Publish only to a canonical root" {})))
   (let [plan (publication-plan reviewed (:order approved))]
     (when-not (= approved plan)
       (throw (fail ::unapproved "Publication plan does not match the retained review" {})))
     (submit-target! target reviewed [:publish (:order plan)] {:published [] :remaining (:order plan)}
                     #(publish-reviewed! target % plan bindings)))))

(defn- activate-reviewed! [root k entries bindings]
  (check-entries! root :adopt :use entries :after)
  (check-bindings! entries bindings)
  (let [current (target-map root k)]
    (if-not (and (distinct-stores? current entries)
                 (every? (fn [[sid pair]] (compatible? current sid pair)) entries))
      :conflict
      (let [heads (into {} (for [[sid {:keys [after]}] entries
                                 :let [s (provider k bindings sid after)]]
                             [sid (head sid s)]))
            included? (fn [[sid {:keys [before after]}]]
                        (if (same? before after)
                          (= (:version before) (heads sid) (get-in current [sid :version]))
                          (includes-version? (provider k bindings sid after) (heads sid) (:version after))))]
        (if-not (every? included? entries)
          :conflict
          (let [missing (remove #(contains? current %) (keys bindings))
                writes (into {} (for [sid missing]
                                  [sid (assoc (get-in entries [sid :after]) :id (next-id) :version (heads sid))]))
                stores (into {} (for [[sid e] writes] [(get-in e [:reg :identity]) (bindings sid)]))
                expected (into {} (for [sid (keys entries)] [sid (get current sid)]))]
            (engine/host-call!
             root
             (fn []
               (let [m (target-map root k)]
                 (check-entries! root :adopt :deliver
                                 (reduce-kv (fn [m sid e] (assoc-in m [sid :after] e)) entries writes)
                                 :after)
                 (cond
                   (or (not (distinct-stores? m entries))
                       (not-every? (fn [[sid e]] (same? e (get m sid))) expected)) :conflict
                   (empty? writes) :landed
                   (or (holder-of root) (anchor! k root))
                   (do (swap! (:state k) accept-bindings stores {})
                       (commit! root expected writes k)
                       :landed)
                   :else :conflict))))))))))

(defn activate!
  "V13. Only after the host's durable membership decision. Install the new
   registrations of a retained or recovered review, together, at canonical
   heads including their results. Already installed registrations are accepted
   if they match. No backend writes. Returns a promise as for land-in-fork!."
  [root reviewed {:keys [bindings]}]
  (host! :activate!)
  (when (engine/derived? root)
    (throw (fail ::not-a-root "Activate only in a canonical root" {})))
  (require-retained! reviewed)
  (when-not (seq (additions @reviewed))
    (throw (fail ::invalid-plan "No new registrations to activate" {})))
  (submit-target! root reviewed [:activate (vec (keys bindings))] {}
                  (fn [k] {:status (activate-reviewed! root k @reviewed bindings)})))

(defn close!
  "V10: `x` is an anchor (`fork!`, or a world that registered the first store) or its
   holder. Releases the world. When it has completed, no operation is running and the
   anchors below it are gone, the private branches are removed. Does not wait. Called
   again, it tries again what failed in this holder. Returns the holder."
  [x]
  (host! :close!)
  (if (instance? Holder x)
    (close-holder! x)
    (let [k (holder-of x)]
      (when-not (and k (= (engine/world-id x) (:world @(:state k))))
        (throw (fail ::not-an-anchor "This world shares the holder of another one" {:holder (:id k)})))
      (close-holder! k))))

(defn retry!
  "V10: tries again what failed, in holder `k` and those below it, or in
   all of this session, also where a construction that failed gave nobody its holder."
  ([] (retry! session-holder))
  ([k] (host! :retry!) (retry-below! k)))

(defn status
  "What the deletion of holder `k` waits for: {:status :open, :closing, :failed or :deleted,
   and what there is of :anchor (the world has not completed), :operations, :children (their
   status by id), :branches (how many) and :failure}. Without `k`, all that is open or owed
   in this session, as :children."
  ([] (status session-holder))
  ([k]
   (host! :status)
   (let [{:keys [sealed? deleted? failure anchor operations children branches]} @(:state k)]
     (cond-> {:status (cond deleted? :deleted failure :failed sealed? :closing :else :open)}
       anchor (assoc :anchor (engine/world-id anchor))
       (seq operations) (assoc :operations (vec (vals operations)))
       (seq children) (assoc :children (update-vals children status))
       (seq branches) (assoc :branches (reduce + (map count (vals branches))))
       failure (assoc :failure failure)))))

(defn await-closed
  "Waits until holder `k` is deleted, at most `ms` milliseconds, and returns its `status`.
   The deadline ends the waiting, not the obligation."
  [k ms]
  (host! :await-closed)
  (deref (:done k) ms nil)
  (status k))

;; ---------------------------------------------------------------------------
;; After a crash (V18)

(defn leftovers
  "The private branches in `store` by the session that made them, this one included."
  [store]
  (host! :leftovers)
  (dissoc (group-by #(second (re-matches #"spindel-([0-9a-f]{32})-\d+" %)) (store/-branches store)) nil))

(defn remove-session!
  "Removes the private branches of a session that has physically ended. The host has
   settled what it recorded for it before."
  [store ended]
  (host! :remove-session!)
  (when (= session ended) (throw (fail ::own-session "This session has not ended" {:session ended})))
  (store/-remove! store (get (leftovers store) ended)))

;; ---------------------------------------------------------------------------
;; The effects (V3 to V6)

(defn ^:no-doc dependency!
  "Resolve a V3 source before T7. The whole operation is inside the slice.
   This does not read the entry for the continuation (T9 may reuse it)."
  [membership? x]
  (outside! :track)
  (when-not (engine/in-run?) (throw (fail ::outside-body "A tracked read requires a body" {})))
  (let [world (engine/current-world)
        st (stores-of world)
        path (if membership?
               [:membership]
               (let [sid (sid-of st x)]
                 (when-not (contains? (:map st) sid) (throw (unknown sid)))
                 [:dependencies sid]))
        dep (or (get-in st path)
                (let [d (engine/state-dependency!)]
                  (engine/swap-world! world update ::stores assoc-in path d)
                  d))]
    (engine/dependency-handle dep)))

(defn ^:no-doc snapshot [membership? x]
  (outside! :snapshot)
  (let [world (engine/current-world)
        st (stores-of world)
        sid (when-not membership? (sid-of st x))
        op (if membership? :membership :read)
        entry (when-not membership? (or (get-in st [:map sid]) (throw (unknown sid))))]
    (check-access! world st sid op :use entry)
    (let [v (if membership? (set (keys (:map st))) (:version entry))]
      (check-access! world st sid op :deliver entry)
      v)))

(defmacro track-ids
  "The set of registered sids. A spin depends on membership, even when empty."
  []
  `(do (when-not (engine/in-task?) (engine/track (dependency! true nil)))
       (snapshot true nil)))

(defmacro track-version
  "The immutable checkpoint descriptor, without a backend read. A spin
   depends on the entry, even when another write returns the same version."
  [sid]
  `(let [sid# ~sid]
     (when-not (engine/in-task?) (engine/track (dependency! false sid#)))
     (snapshot false sid#)))

(defn ^:no-doc begin!
  "Begins an attempt: the entry it starts from and the operation to await."
  [kind sid f]
  (outside! kind)
  (when-not (if (= :query kind) (engine/in-run?) (engine/in-task?))
    (throw (fail ::task-only "Stores are used in task bodies: a computation can run again" {:op kind})))
  (let [world (engine/current-world)
        {:keys [map holder] :as st} (stores-of world)
        sid (sid-of st sid)
        {:keys [reg version] :as entry} (or (get map sid) (throw (unknown sid)))
        identity (:identity reg)
        store (store-of holder identity)
        run (case kind
              (:view :query) #(store/-view store version f)
              :write (do (when-not (engine/derived? world)
                           (throw (fail ::root "A root world follows the canonical branches and does not write (V13)" {:sid sid})))
                         (fn [] (with-root! holder identity #(store/-attempt! store % version f)))))
        run (if (:access st)
              (fn []
                (check-access! world st sid (if (= kind :write) :write :read) :use entry)
                (run))
              run)]
    [entry
     (fn [resolve _]
       (let [cancelled? (volatile! false)]
         (engine/on-cancel! #(vreset! cancelled? true))
         (operate! holder [kind sid] #(deref cancelled?) run resolve)))
     (get-in st [:refs sid])]))

(defn ^:no-doc interrupted
  "What `await-op` threw: the engine's `forked` begins a new attempt (V5). Anything else
   goes on, also what only looks like it."
  [t]
  (if (hs/condition? t :forked) ::again (throw t)))

(defn ^:no-doc result!
  "Check delivery in the world actually resuming the effect. The attempt
   can also be inherited after it fired and before its continuation ran."
  [x op [entry {:keys [value error]} binding]]
  (let [world (engine/current-world)
        st (stores-of world)
        sid (sid-of st x)]
    (when-not (identical? binding (get-in st [:refs sid]))
      (throw (fail ::wrong-binding "The resuming world lost this registration" {:sid sid})))
    (when (:access st)
      (check-access! world st sid op :deliver entry))
    (if error (throw error) value)))

(defn ^:no-doc written!
  "V4.3, in the slice that goes on and in the world that executes it."
  [sid entry version]
  (let [sid (sid-of (stores-of (engine/current-world)) sid)]
    (commit! (engine/current-world) {sid entry} {sid (assoc entry :id (next-id) :version version)})))

(defn ^:no-doc contended! [sid n]
  (throw (fail ::contention "Others wrote the store each time" {:sid sid :attempts n})))

(defmacro query
  "A tracked, repeatable read. In a spin an entry change invalidates the
   computation, including pending reads. In a task this is a snapshot.
   `f` runs on a store worker and must return realized data."
  [sid f]
  `(let [sid# ~sid f# ~f]
     (when-not (engine/in-task?) (engine/track (dependency! false sid#)))
     (loop []
       (let [r# (try (let [[entry# op# binding#] (begin! :query sid# f#)] [entry# (engine/await-op op# {:join-before-resume? true}) binding#])
                     (catch Throwable t# (interrupted t#)))]
         (if (= ::again r#) (recur) (result! sid# :read r#))))))

(defmacro view
  "An effect of a task: `(f view)` on an immutable view of the version that this
   world has of the store `sid`. `f` is a plain function that returns plain data. It
   can run more than once and runs on another thread."
  [sid f]
  `(let [sid# ~sid f# ~f]
     (loop []
       (let [r# (try (let [[entry# op# binding#] (begin! :view sid# f#)] [entry# (engine/await-op op# {:join-before-resume? true}) binding#])
                     (catch Throwable t# (interrupted t#)))]
         (if (= ::again r#) (recur) (result! sid# :read r#))))))

(defmacro write
  "An effect of a task in a fork: `(f handle)` on a new private branch at the version
   that this world has of the store `sid`. When the task goes on, the world has the new
   version. If another task was faster, `f` runs again on its version, at most
   `:contentions` times (64), then `::contention` is thrown. Returns what `f` returned.
   `f` is a plain function; it uses only the handle, waits for all it begins, commits what
   it changes, returns plain data, and expects to run more than once."
  ([sid f] `(write ~sid ~f nil))
  ([sid f opts]
   `(let [sid# ~sid f# ~f limit# (:contentions ~opts contentions)]
      (loop [n# 0]
        (let [r# (try (let [[entry# op# binding#] (begin! :write sid# f#)] [entry# (engine/await-op op# {:join-before-resume? true}) binding#])
                      (catch Throwable t# (interrupted t#)))]
          (if (= ::again r#)
            (recur n#)
            (let [[version# value#] (result! sid# :write r#)]
              (cond (written! sid# (nth r# 0) version#) value#
                    (< n# limit#) (recur (inc n#))
                    :else (contended! sid# (inc n#))))))))))
