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
(defonce ^:private operations-pool
  (delay (Executors/newFixedThreadPool (Long/getLong "spindel.stores.threads" 16) (threads "spindel-store-"))))
(defonce ^:private deletions-pool (delay (Executors/newCachedThreadPool (threads "spindel-store-deletion-"))))
(defn- run-on! [pool f] (.execute ^Executor @pool ^Runnable (bound-fn* f)) nil)

(def ^:private ^:dynamic *inside* "Whether this thread runs a store function `f` or a host action." false)

(defn- fail [type message data] (ex-info message (assoc data :type type)))
(defn- outside! [op]
  (when *inside* (throw (fail ::reentrant "A store function cannot call the store layer (V6)" {:op op}))))
(defn- host! [op]
  (outside! op)
  (when (engine/in-run?) (throw (fail ::host-only "Only `view` and `write` can be used in a body" {:op op}))))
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

(defn- commit!
  "One commit of `world`'s store map (V2): sets the entries `new` if the entries at
   the sids of `expected` are still those. Whether it did."
  [world expected new]
  (let [as-expected? (fn [st] (every? (fn [[sid e]] (same? e (get-in st [:map sid]))) expected))
        state (engine/swap-world! world update ::stores (fn [st] (if (as-expected? st) (update st :map merge new) st)))]
    (every? (fn [[sid e]] (same? e (get-in state [::stores :map sid]))) new)))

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
    (try
      (run-on! operations-pool
               (fn []
                 (deliver (try (if (skip?)
                                 {:error (fail ::cancelled "Cancelled before it began" {:op (first what)})}
                                 {:value (binding [*inside* true] (f))})
                               (catch Throwable t {:error t})
                               (finally (leave! k id))))))
      (catch Throwable t (leave! k id) (deliver {:error t})))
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
    (when (and (:working? new) (not (:working? old)))
      (try (run-on! deletions-pool #(delete! k))
           (catch Throwable t (swap! (:state k) holder/step-failed [:start] t))))))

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

(defn- child-of! "A new holder that has entered `parent`." [parent actions]
  (let [k (new-holder parent actions)]
    (when-not (contains? (:children (swap! (:state parent) holder/enter-child (:id k) k)) (:id k))
      (refused! k)
      (throw (closed parent :fork!)))
    k))

(defn- retry-below! [k]
  (let [{:keys [anchor children] :as state} (swap! (:state k) holder/retry)]
    (when (holder/owes-release? state)
      (engine/release-world! anchor)
      ;; if the engine found no thread for the release, this item gets it going again
      (engine/on-complete anchor #(anchor-done! k)))
    (delete-soon! k)
    (run! retry-below! (vals children))))

(defn- close-holder! [k]
  (swap! (:state k) holder/seal)
  (retry-below! k)
  k)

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

(defn- new-branch! "V8, V9: records a new name in `k` and makes the branch at `version`." [k identity store version]
  (let [branch (branch-name)]
    (swap! (:state k) holder/note-branch identity branch)
    (store/-branch! store branch version)
    branch))

(defn- commit-registration!
  "One item of `world`: it gets the entry, and `k` as its holder if it has none. ::done, or why not."
  [world k sid entry]
  (engine/host-call!
   world
   (fn []
     (let [{:keys [map holder]} (stores-of world) identity #(get-in % [:reg :identity])]
       (cond (and holder (not (identical? k holder))) ::again ; another first registration was faster
             (or (contains? map sid) (some #(= (identity entry) (identity %)) (vals map))) ::taken
             (not (or holder (anchor! k world))) ::given-up
             :else (do (engine/swap-world! world update ::stores #(assoc-in (or % {:map {} :base {} :holder k}) [:map sid] entry))
                       ::done))))))

(defn register!
  "V1: registers `store` as `sid` in `world` at the present head of its canonical
   branch, and returns that version. In a fork, `version` can name another one that is protected
   until this returns. The first registration makes a world without a holder an
   anchor. From now on, until the holder is deleted, the canonical branch may only grow,
   and no collection may drop its history (V17)."
  ([world sid store] (register! world sid store nil))
  ([world sid store version]
   (host! :register!)
   (when (and version (not (engine/derived? world)))
     (throw (fail ::root "A root world follows the canonical branches" {:sid sid})))
   (let [identity (store/-identity store)
         found (holder-of world)
         k (or found (child-of! session-holder nil))
         [outcome v] (try
                       (let [v (operate-and-wait! k [:register sid]
                                                  #(do (swap! (:state k) holder/add-store identity store)
                                                       (if version (do (new-branch! k identity store version) version) (head sid store))))]
                         [(commit-registration! world k sid {:id (next-id) :reg {:identity identity :origin v} :version v}) v])
                       (finally (when-not found (refused! k))))]
     (case outcome
       ::again (recur world sid store version)
       ::taken (throw (fail ::taken "This sid, or this store, is already registered in the world" {:sid sid :store identity}))
       v))))

(defn- begin [state holder]
  (let [entries (get-in state [::stores :map] {})]
    (assoc state ::stores {:map entries :base entries :holder holder})))

(defn- construct!
  "In an item of `world`: the fork and its holder, which first enters its parent."
  [world {:keys [init-state] :as opts}]
  (let [k (child-of! (or (:holder (stores-of world)) session-holder) opts)
        child (try (engine/fork! world (assoc (select-keys opts [:mergeable?])
                                              :init-state (fn [state info]
                                                            ;; the layer's fields are its own, whatever the host makes of the state
                                                            (begin (assoc (if init-state (init-state state info) state) ::stores (::stores state)) k))))
                   (catch Throwable t
                     ;; F7: the engine reports an accepted child in its exception
                     (if-let [child (when (hs/condition? t :released) (:child (ex-data t)))] (anchor! k child) (refused! k))
                     (throw t)))]
    (try (anchor! k child) (catch Throwable t (close-holder! k) (throw t)))
    [k child]))

(defn fork!
  "V9: a host fork of `world` that is an anchor. It has a holder of its own, so
   `close!` removes the branches made in it and in the forks below it. Options:
     :init-state, :mergeable?   as for `spindel.core/fork!`
     :before   a function without arguments, run when the fork has completed and
               nothing uses its stores any more, before its branches are removed
     :after    one that is run after that
   Both run once; one that throws is owed until `close!` or `retry!` is called."
  ([world] (fork! world nil))
  ([world opts]
   (host! :fork!)
   (when-let [unknown (seq (remove #{:init-state :mergeable? :before :after} (keys opts)))]
     (throw (fail ::unknown-options "Unknown options" {:options (vec unknown)})))
   ;; The item goes on when its caller is interrupted. Who is first decides: the item, with the
   ;; holder, or the caller, and then nobody gets the fork and the layer closes it.
   (let [decided (atom nil)]
     (try (engine/host-call! world
                             #(when-not @decided
                                (let [[k child] (construct! world opts)]
                                  (when-not (compare-and-set! decided nil k) (close-holder! k))
                                  child)))
          (catch InterruptedException e
            (when-not (compare-and-set! decided nil ::given-up) (close-holder! @decided))
            (throw e))))))

(defn view-in
  "V3 for the host: `(f view)` on the version that `world` has of `sid`. See `view`."
  [world sid f]
  (host! :view-in)
  (let [{:keys [map holder]} (stores-of world)
        {:keys [reg version]} (or (get map sid) (throw (unknown sid)))]
    (operate-and-wait! holder [:view sid] #(store/-view (store-of holder (:identity reg)) version f))))

(defn refresh!
  "V14: sets the entries of the root world `world` to the present heads of their
   canonical branches, and returns its versions. The heads are read one after another."
  [world]
  (host! :refresh!)
  (when (engine/derived? world) (throw (fail ::not-a-root "Only a root world follows the canonical branches" {})))
  (loop [n 0]
    (let [{:keys [map holder]} (stores-of world)
          heads (when holder
                  (operate-and-wait! holder [:refresh]
                                     #(into {} (for [[sid {:keys [reg]}] map] [sid (head sid (store-of holder (:identity reg)))]))))
          new (into {} (for [[sid version] heads :when (not= version (:version (map sid)))]
                         [sid (assoc (map sid) :id (next-id) :version version)]))]
      (cond (or (empty? new) (commit! world map new)) (versions world)
            (< n contentions) (recur (inc n))
            :else (throw (fail ::contention "Others changed the world's stores each time" {:op :refresh!}))))))

(defn close!
  "V10: `x` is an anchor (`fork!`, or a world that registered the first store) or its
   holder. Releases the world. When it has completed, no operation is running and the
   anchors below it are gone, the private branches are removed. Does not wait. Called
   again, it does what `retry!` does. Returns the holder."
  [x]
  (host! :close!)
  (if (instance? Holder x)
    (close-holder! x)
    (let [k (holder-of x)]
      (when-not (and k (= (engine/world-id x) (:world @(:state k))))
        (throw (fail ::not-an-anchor "This world shares the holder of another one" {:holder (:id k)})))
      (close-holder! k))))

(defn retry!
  "V10: tries again what failed or found no thread, in holder `k` and those below it, or in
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

(defn ^:no-doc begin!
  "Begins an attempt: the entry it starts from and the operation to await."
  [kind sid f]
  (outside! kind)
  (when-not (engine/in-task?) (throw (fail ::task-only "Stores are used in task bodies: a computation can run again" {:op kind})))
  (let [world (engine/current-world)
        {:keys [map holder]} (stores-of world)
        {:keys [reg version] :as entry} (or (get map sid) (throw (unknown sid)))
        identity (:identity reg)
        store (store-of holder identity)
        run (case kind
              :view #(store/-view store version f)
              :write (do (when-not (engine/derived? world)
                           (throw (fail ::root "A root world follows the canonical branches and does not write (V13)" {:sid sid})))
                         #(store/-write! store (new-branch! holder identity store version) f)))]
    [entry
     (fn [resolve _]
       (let [cancelled? (volatile! false)]
         (engine/on-cancel! #(vreset! cancelled? true))
         (operate! holder [kind sid] #(deref cancelled?) run resolve)))]))

(defn ^:no-doc interrupted
  "What `await-op` threw: the engine's `forked` begins a new attempt (V5). Anything else
   goes on, also what only looks like it."
  [t]
  (if (hs/condition? t :forked) ::again (throw t)))

(defn ^:no-doc result! [{:keys [value error]}] (if error (throw error) value))

(defn ^:no-doc written!
  "V4.3, in the slice that goes on and in the world that executes it."
  [sid entry version]
  (commit! (engine/current-world) {sid entry} {sid (assoc entry :id (next-id) :version version)}))

(defn ^:no-doc contended! [sid n]
  (throw (fail ::contention "Others wrote the store each time" {:sid sid :attempts n})))

(defmacro view
  "An effect of a task: `(f view)` on an immutable view of the version that this
   world has of the store `sid`. `f` is a plain function that returns plain data. It
   can run more than once and runs on another thread."
  [sid f]
  `(let [sid# ~sid f# ~f]
     (loop []
       (let [r# (try (let [[_# op#] (begin! :view sid# f#)] (engine/await-op op#))
                     (catch Throwable t# (interrupted t#)))]
         (if (= ::again r#) (recur) (result! r#))))))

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
        (let [r# (try (let [[entry# op#] (begin! :write sid# f#)] [entry# (engine/await-op op#)])
                      (catch Throwable t# (interrupted t#)))]
          (if (= ::again r#)
            (recur n#)
            (let [[version# value#] (result! (nth r# 1))]
              (cond (written! sid# (nth r# 0) version#) value#
                    (< n# limit#) (recur (inc n#))
                    :else (contended! sid# (inc n#))))))))))
