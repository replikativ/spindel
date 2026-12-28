(ns org.replikativ.spindel.yggdrasil
  "Yggdrasil systems in worlds (not engine core): which stores a world
   holds, forks that record each store's base and branch it lazily, and their
   affine settlement (merge, discard, transfer, partition) with a journal the
   caller makes durable.

   State. A world's state holds plain data only: `[::holder]`, the key of its
   host entry, `[::anchor]` in a lazily managed world (below), and
   `[::systems sid]` = `{:base b :head v :meta m}`: `b` nil in the world that
   registered the system and holds its canonical handle, else `{:snapshot
   id}` or `{:checkpoint origin}`; `v` the version the world sees, in the same
   shape (the `:head` policy's `(f handle)`, by default the handle's snapshot
   id), recorded at registration, at a branch, by `write!` and `sync-heads!`.
   Handles, overlays, policies and settlement records live in host registries
   keyed by that holder key; a world is *managed* when it is the world its
   holder entry names.

   An engine fork the layer did not make (`core/fork!`, savepoint instances
   and copies) inherits its parent's state, so it reads every system at the
   version recorded there at the fork (`view`). Its first write (`system`,
   `write!`, a body's `offload-write!`) makes it managed lazily (F10): a
   settlement record under its *anchor*, the nearest ancestor the layer made
   with `fork!` or registered in, and an overlay at the inherited version on
   the nearest handle of the anchor's line. Such a record settles by discard
   only: its anchor's end or discard discards it (F11), or `discard!` of
   `(fork-of w)`; a world that never writes pays nothing. It cannot
   `register!` a system or `fork!` (`::lazy-world`). Heads carry an order
   number (`:head-seq`): a later one is never replaced by an earlier one.

   Settlement records are host atoms (`Fork`'s `:record`), plain data plus a
   few closures under this namespace's keys. Statuses: `:open`, `:settling`,
   `:incomplete`, `:merged`, `:discarded`, `:transferred` (settled by its
   `:owner` only) and `:partitioned` (settled through its leaves). A record
   is unsettled while the registry lists it; it leaves the registry when it
   is terminal (a partitioned one when every leaf is).

   Resolution and settlement do I/O on the caller's thread and are JVM host
   operations: refused in a body or while the thread processes a world (B7).
   A body uses `offload-write!` and `offload-view`, which read and record
   the world's state in the body and run only the store's I/O in an offload
   (spec §5.0)."
  (:require [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [yggdrasil.convergent.overlay :as ovl]
            [yggdrasil.protocols :as yp]))

;; ---------------------------------------------------------------------------
;; Host registries (process-wide)

(defonce ^:private holders (atom {}))       ; holder key -> entry atom
(defonce ^:private policies (atom {}))      ; [holder key, sid] -> policy map
(defonce ^:private settlements (atom {}))   ; fork id -> record atom, unsettled only
(defonce ^:private live-scopes (atom #{}))  ; ids of `scope!` worlds not yet complete
(defonce ^:private head-clock (atom 0))     ; orders recorded heads (`next-head!`)
(defonce ^:private world-holders            ; managed world -> its holder key
  #?(:clj (java.util.Collections/synchronizedMap (java.util.WeakHashMap.))
     :cljs (js/WeakMap.)))
(defonce ^:private executor
  (atom #?(:clj (fn [f] (future-call f) nil)
           :cljs (fn [f] (js/setTimeout f 0) nil))))

;; every decision that reads more than one record (claims, child adds,
;; parent-ended) is taken under this lock; it guards no I/O
(defonce ^:private claim-lock #?(:clj (Object.) :cljs #js {}))

;; a world gets its holder once: the check, the mint and the state write are
;; one step (review 6)
(defonce ^:private holder-lock #?(:clj (Object.) :cljs #js {}))

;; a lazily managed world gets its holder once (`writing-holder!`). Separate
;; from `holder-lock`, whose holders call worlds synchronously: an offload
;; that mints waits only for other mints, which call no world (§5.0)
(defonce ^:private lazy-lock #?(:clj (Object.) :cljs #js {}))

(def ^:private default-deadline-ms 30000)

(defrecord Fork [id world record])

(defn set-executor!
  "The executor that runs the layer's lifecycle work (cleanup and discards
   after a world completed): `(f thunk)` runs `thunk` on a host thread. The
   engine's `on-complete` callbacks only hand work to it. When `f` throws
   (a refusing or shut-down pool), the work runs once on a fresh thread
   (JVM) or as a macrotask (JS) instead."
  [f]
  (reset! executor f)
  nil)

(defn- run-later!
  "Lifecycle work off the gate, once: handed to the layer's executor, or,
   when handing it over throws, run on a fresh thread (JVM, through
   `hs/execute-surely-or!`'s once-only claim and failure rule) or as a
   macrotask (JS, the same claim). An executor that queued the work and
   then threw never runs it twice. The work's own throw is dropped."
  [thunk]
  (let [work (fn [] (try (thunk) (catch #?(:clj Throwable :cljs :default) _ nil)))]
    #?(:clj (hs/execute-surely! (reify java.util.concurrent.Executor
                                  (execute [_ r] (@executor #(.run ^Runnable r))))
                                work)
       :cljs (let [claim (volatile! false)
                   run (fn [] (when-not @claim (vreset! claim true) (work)))]
               (try (@executor run)
                    (catch :default _ (hs/macrotask! run)))))
    nil))

(defn- refusal [type msg data]
  (ex-info msg (assoc data :type type)))

(defn- weak [w] #?(:clj (java.lang.ref.WeakReference. w) :cljs (js/WeakRef. w)))
(defn- deref-weak [r] (when r #?(:clj (.get ^java.lang.ref.WeakReference r) :cljs (.deref r))))

(defn- host-only! [op]
  (when (or (engine/in-run?) (engine/processing-world))
    (throw (refusal ::not-host (str op ": a host operation, refused in a body or while processing a world (B7)")
                    {:op op}))))

(defn- entry [hk] (when hk (get @holders hk)))
(defn- entry-world [e] (some-> e deref :world deref-weak))
(defn- own-holder [w] #?(:clj (.get ^java.util.Map world-holders w) :cljs (.get world-holders w)))

(defn- released-ex? [e] (hs/condition? e :released))

(defn- released? [w]
  (try (engine/world-state w) false
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
         (if (released-ex? e) true (throw e)))))

(defn- inherited-holder
  "The holder key in `w`'s state (its own, or inherited by an engine fork),
   nil when it has none or `w` is released."
  [w]
  (try (get (engine/world-state w) ::holder)
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
         (if (released-ex? e) nil (throw e)))))

(defn- record-data
  "The record without the layer's closures: what `status` and the journal see."
  [r]
  (into {} (remove (fn [[k _]] (= (namespace k) (namespace ::x)))) r))

(defn- unsettled? [id] (contains? @settlements id))

(defn- records-where [k v]
  (filter #(= v (get @% k)) (vals @settlements)))

;; ---------------------------------------------------------------------------
;; Holders and world completion

(declare world-completed! discard-internal!)
#?(:clj (declare discard-scope!))
;; settlement (and its pending cleanup) is JVM-only
#?(:clj (declare finish-pending-cleanup!))

(defn- publish-holder! [w hk]
  #?(:clj (.put ^java.util.Map world-holders w hk) :cljs (.set world-holders w hk)))

(defn- mint-holder!
  "A new holder entry for `w`, with `systems`. `w` becomes managed when the
   entry is published (`publish-holder!`): at once, unless `publish?` is
   false. Its completion is observed once (`world-completed!`)."
  [w fork-id parent-hk rec systems publish?]
  (let [hk (random-uuid)
        e (atom {:key hk :world (weak w) :fork-id fork-id :parent parent-hk :record rec
                 :systems systems :handles {} :overlays {} :pending {} :obligations {}
                 :complete? false})]
    (swap! holders assoc hk e)
    (when publish? (publish-holder! w hk))
    (engine/on-complete w (fn [] (run-later! #(world-completed! hk))))
    hk))

(defn- drop-holder! [hk]
  (swap! holders dissoc hk)
  (swap! policies #(into {} (remove (fn [[[k _] _]] (= k hk))) %)))

(defn- maybe-drop-holder!
  "Drops a holder whose world completed, with no unsettled record of it and
   no cleanup still to run (§2.2 retention)."
  [hk]
  (when-let [e (entry hk)]
    (locking claim-lock
      (let [m @e
            rec (:record m)]
        (when (and (or (nil? rec) (:acknowledged? @rec))
                   (empty? (:obligations m))
                   (or (:complete? m) (some-> (deref-weak (:world m)) engine/complete-mark?)
                       (nil? (entry-world e))))
          (drop-holder! hk))))))

;; A join installs a one-shot signal on its exact holder. Notify its ancestor
;; joins as well, since a descendant may be the outstanding writer.
(defn- signal-progress! [hk]
  #?(:clj
     (loop [hk hk]
       (when-let [e (entry hk)]
         (locking e
           (when-let [signal (::progress @e)]
             (swap! e dissoc ::progress)
             (deliver signal true)))
         (recur (:parent @e))))))

(defn- observe-progress! [rec]
  (add-watch rec ::progress
             (fn [_ _ old new]
               (when (not= old new) (signal-progress! (:parent new)))))
  rec)

(defn- parent-live? [r]
  (let [pe (entry (:parent r))
        pw (entry-world pe)]
    (and pe pw (not (:complete? @pe)) (not (engine/complete-mark? pw)))))

(defn- parent-ended!
  "§2.5: the end of the parent's world (or a discard of the parent) discards
   an unsettled fork (F11). The record is flagged first: one mid-operation is
   discarded when that operation lets go of it."
  [rec reason]
  (let [run? (locking claim-lock
               (swap! rec assoc ::parent-ended reason)
               (contains? #{:open :transferred :incomplete} (:status @rec)))]
    (when run?
      (try (discard-internal! rec reason)
           (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
             ;; claimed meanwhile: the flag discards it when it is let go
             (when-not (= ::settling (:type (ex-data e))) (throw e)))))))

(defn- world-completed! [hk]
  (some-> (entry hk) (swap! assoc :complete? true))
  ;; the records name the parent by key: they are found after its holder went
  (doseq [rec (records-where :parent hk)]
    (try (parent-ended! rec :parent-ended)
         (catch #?(:clj Throwable :cljs :default) _ nil)))
  #?(:clj (finish-pending-cleanup! hk))
  (maybe-drop-holder! hk))

;; ---------------------------------------------------------------------------
;; Policies and the journal

(defn- policy-of
  "The policy registered for `sid` at `hk` or the nearest ancestor holder."
  [hk sid]
  (loop [k hk n 0]
    (when (and k (< n 10000))
      (or (get @policies [k sid])
          (recur (some-> (entry k) deref :parent) (inc n))))))

(defn- branch-name [h]
  (when (satisfies? yp/Branchable h)
    (try (yp/current-branch h) (catch #?(:clj Throwable :cljs :default) _ nil))))

(defn- scope
  "The systems a record settles: its partition's, else every system of the
   child world."
  [r ce]
  (or (:systems r) (set (keys (:systems ce)))))

(defn- located
  "What the `:locate` policy (or, by default, the adapter's branch name)
   says identifies a branched system's overlay for a cleanup after a crash."
  [hk sid h meta]
  (if-let [f (:locate (policy-of hk sid))]
    (try (f {:sid sid :handle h :meta meta})
         (catch #?(:clj Throwable :cljs :default) _ nil))
    (when-let [b (branch-name h)] {:branch b})))

(defn- locators* [r]
  (when-let [e (entry (:child r))]
    (let [ce @e]
      (into {}
            (keep (fn [sid]
                    (when-let [{:keys [base meta]} (get-in ce [:systems sid])]
                      [sid (cond
                             (nil? base) {:base nil :child-only true :meta meta}
                             (get-in ce [:overlays sid])
                             (merge {:base base} (located (:child r) sid (get-in ce [:handles sid]) meta))
                             :else {:base base})])))
            (scope r ce)))))

(defn locators
  "F6a: per system of `fork`, what a durable fork row needs to clean up after
   a crash: `{sid {:base b}}`, plus, once branched, what the system's
   `:locate` policy returns (`(f {:sid :handle :meta})`, a map merged into
   the locator; e.g. a workspace id), by default `{:branch (yp/current-branch
   overlay)}`; or `{:base nil :child-only true :meta m}` for a system
   registered in the fork (its store config is the registrant's, in `meta`)."
  [fork]
  (locators* @(:record fork)))

(defn- descriptor [r]
  (let [msg (fn [x] (if (instance? #?(:clj Throwable :cljs js/Error) x) (ex-message x) x))]
    (-> (record-data r)
        (dissoc :hook-error)
        (update :last-error msg)
        (update :restart-error msg)
        (update :journal-error msg)
        (as-> d (cond-> d (:head-errors d) (update :head-errors update-vals msg)))
        (update :close-report #(if (map? %) (update % :error msg) %))
        (assoc :locators (locators* r)))))

(defn describe
  "A plain-data descriptor of `fork` the caller can persist as EDN:
   `:fork/id`, `:parent-world-id`/`:child-world-id` (`core/world-id`, unique
   within the family), `:status`, `:phase`, `:operation`, `:plan`, `:done`,
   `:cleaned`, `:owner`, `:meta`, `:leaves`/`:leaf-spec` (a partitioned
   fork), `:partition-of`/`:leaf`/`:systems` (a leaf), `:hook-status`,
   errors as messages and `:locators` (F6a). The journal hook receives the
   same map with `:event`."
  [fork]
  (descriptor @(:record fork)))

(defn- journal-data [r event]
  (assoc (descriptor r) :event event))

(defn- journal!
  "Calls the caller's `:journal` hook with the record's data (F6a). A throw
   is the failure of the step it records."
  ([rec event] (journal! rec event @rec))
  ([rec event r]
   (when-let [f (::journal @rec)] (f (journal-data r event)))))

(defn- journal-quietly!
  "journal! after the outcome is fixed: a failure is kept, not raised."
  [rec event]
  (try (journal! rec event)
       (catch #?(:clj Throwable :cljs :default) t (swap! rec assoc :journal-error t))))

;; ---------------------------------------------------------------------------
;; Registration

(defn- check-forkable! [sys sid]
  (when-not (or (yp/supports-snapshot-overlay? sys) (yp/supports-checkpoint-overlay? sys))
    (throw (refusal ::unsupported-system
                    "register!: the system supports neither snapshot nor checkpoint overlays" {:sid sid}))))

(defn- check-record-open! [rec op]
  (when (and rec (not= :open (:status @rec)))
    (throw (refusal ::fork-not-open (str op ": the fork's settlement is not open")
                    {:fork/id (:fork/id @rec) :status (:status @rec)}))))

(defn- head-of
  "The version handle `h` of `sid` is at, as a base: the `:head` policy's
   `(f h)` (registered at `hk` or an ancestor), by default `{:snapshot id}`.
   Nil when the system has no policy and no snapshot id. A policy that
   throws throws here: a write whose version is unknown must not look
   recorded."
  [hk sid h]
  (if-let [f (:head (policy-of hk sid))]
    (f h)
    (when (satisfies? yp/Snapshotable h)
      ;; a handle that declares the protocol without the method has no
      ;; version (unsupported); any other failure is the store's and throws
      (some->> (try (yp/snapshot-id h)
                    (catch #?(:clj AbstractMethodError :cljs js/TypeError) _ nil))
               str (hash-map :snapshot)))))

(defn- next-head!
  "`[head n reg]`: the version `h` is at, read under the holder's lock, its
   order `n` among all heads read, and the registration `reg` it belongs
   to. Of two heads of one system, the later read has the larger `n` and is
   at least as new. Nil when `h` is no longer the holder's handle of `sid`
   (registered again meanwhile): its head belongs to no registration the
   world names. With `reg` given, for a handle not installed yet
   (adoption), that identity is used as is."
  ([hk sid h]
   (when-let [e (entry hk)]
     (locking e
       ;; handle and registration from one snapshot: a registration may
       ;; replace both while the head is read
       (let [es @e]
         (when (identical? h (get-in es [:handles sid]))
           (when-let [head (head-of hk sid h)]
             [head (swap! head-clock inc) (get-in es [:systems sid :reg])]))))))
  ([hk sid h reg]
   (locking (or (entry hk) head-clock)
     (when-let [head (head-of hk sid h)]
       [head (swap! head-clock inc) reg]))))

(defn- with-head
  "`state` with `head` (order `n`) recorded for `sid`, unless a later head
   is recorded already, or `sid` names another registration than `reg` (a
   head read before `sid` was registered again, F10)."
  [state sid head n reg]
  (let [s (get-in state [::systems sid])]
    (if (and s (= reg (:reg s)) (or (nil? (:head-seq s)) (< (:head-seq s) n)))
      (update-in state [::systems sid] assoc :head head :head-seq n)
      state)))

(defn- installed-reg
  "The registration of `sid` in holder `hk` when `h` is its installed
   handle, else nil."
  [hk sid h]
  (when-let [e (entry hk)]
    (let [es @e]
      (when (identical? h (get-in es [:handles sid]))
        (get-in es [:systems sid :reg])))))

(defn- stamp-head!
  "Records in `w`'s state the version `w` sees of `sid` (`:head`): what an
   engine fork made after this inherits and branches at (F10). Host only.
   With `required?`, an installed handle that names no version fails
   (`::no-head`) instead of leaving the recorded version as it was."
  ([w hk sid h] (stamp-head! w hk sid h false))
  ([w hk sid h required?]
   (if-let [[head n reg] (next-head! hk sid h)]
     (engine/swap-world! w with-head sid head n reg)
     (when (and required? (installed-reg hk sid h))
       (throw (refusal ::no-head "stamp: the system names no version" {:sid sid}))))))

(defn- without-head
  "`state` with no version recorded for `sid` (`reg`): a stamp failed after
   the store changed, so the recorded version is stale. Engine forks refuse
   the system (`::no-frozen-base`) until a later stamp (`sync-heads!`)."
  [state sid n reg]
  (let [s (get-in state [::systems sid])]
    (if (and s (= reg (:reg s)) (or (nil? (:head-seq s)) (< (:head-seq s) n)))
      (update-in state [::systems sid] assoc :head nil :head-seq n)
      state)))

(defn- version-of
  "The version a state's system entry `s` names: its recorded `:head`, which
   may be nil (unknown), else, for entries without one, its `:base`."
  [s]
  (if (contains? s :head) (:head s) (:base s)))

(defn- anchor-key
  "The holder key of the durable world an unmanaged `w` settles under: the
   nearest ancestor the layer made with `fork!` or registered in (F10)."
  [state]
  (or (::anchor state) (::holder state)))

(defn- lazy-systems
  "The systems a lazily managed world starts with: each at the version its
   state records (`:head`, else its `:base`). A system with neither is left
   out: it has no version to branch at."
  [state]
  (into {} (keep (fn [[sid {:keys [meta reg] :as s}]]
                   (when-let [b (version-of s)] [sid {:base b :meta meta :reg reg}])))
        (::systems state)))

(defn- lazy-holder!
  "Makes the unmanaged world `w` managed on its first write (F10): a
   settlement record under its anchor, with the anchor record's `:meta` and
   `:journal` (not its `:before-cleanup` or `:on-discard`, which act on the
   anchor's runtime), at the versions `state` (`w`'s, read by the caller)
   records. Returns the holder key; the caller records it in `w`'s state
   (`lazy-state`). Calls no world: an offload may run it. Called under
   `lazy-lock` with `w` holding no holder of its own."
  [w state op]
  (let [ahk (anchor-key state)
        ae (entry ahk)
        aw (entry-world ae)]
    (when-not (and ae aw (engine/descendant? w aw))
      (throw (refusal ::no-managed-ancestor (str op ": the world's anchor is gone (F10)") {})))
    (let [arec (:record @ae)
          id (random-uuid)
          syss (lazy-systems state)
          rec (atom {:fork/id id :parent ahk :parent-fork (:fork-id @ae) :status :constructing
                     :lazy? true :derived-from (::holder state) :scope (::scope state)
                     :parent-world-id (engine/world-id aw) :child-world-id (engine/world-id w)
                     :plan nil :done #{} :cleaned #{} :children #{} :owner nil
                     ;; the anchor's data and journal, so the caller's rows find
                     ;; a lazy branch; not its `:before-cleanup` or `:on-discard`,
                     ;; which act on the anchor's own runtime
                     :meta (some-> arec deref :meta)
                     ::journal (some-> arec deref ::journal)})
          hk (volatile! nil)]
      (locking claim-lock
        (when (or (:complete? @ae) (engine/complete-mark? aw))
          (throw (refusal ::parent-ended (str op ": the anchor's world ended") {})))
        (when-let [sc (::scope state)]
          (when-not (contains? @live-scopes sc)
            (throw (refusal ::scope-ended (str op ": the world's scope ended") {}))))
        (check-record-open! arec op)
        (swap! ae assoc-in [:obligations id] (observe-progress! rec)))
      (let [[k ended]
            (try
              ;; `w` is published as managed only once its record is open:
              ;; a concurrent writer waits on `holder-lock` instead of
              ;; finding a holder under construction
              (let [k (vreset! hk (mint-holder! w id ahk rec syss false))]
                (swap! rec assoc :child k)
                (journal! rec :created (assoc @rec :status :open))
                ;; as `fork!`: an anchor discarded meanwhile flagged this
                ;; record (`discard-children!`), and an anchor or scope that
                ;; ended found no record to discard, so this one discards
                ;; itself and the write is refused
                [k (locking claim-lock
                     (when (and arec (unsettled? (:fork/id @arec)))
                       (swap! arec update :children conj id))
                     (swap! rec assoc :status :open)
                     (swap! settlements assoc id rec)
                     (cond
                       (::parent-ended @rec) (::parent-ended @rec)
                       (or (:complete? @ae) (engine/complete-mark? aw)) :parent-ended
                       (and (::scope state) (not (contains? @live-scopes (::scope state))))
                       :scope-ended))])
              (catch #?(:clj Throwable :cljs :default) t
                (some-> @hk drop-holder!)
                (locking claim-lock (swap! ae update :obligations dissoc id))
                (signal-progress! ahk)
                (throw t)))]
        (when ended
          ;; a scope's end goes through its retrying discard (`discard-scope!`)
          (run-later! #?(:clj (if (= :scope-ended ended)
                                #(discard-scope! (::scope state) 0)
                                #(parent-ended! rec ended))
                         :cljs #(parent-ended! rec ended)))
          (throw (if (= :scope-ended ended)
                   (refusal ::scope-ended (str op ": the world's scope ended") {})
                   (refusal ::parent-ended (str op ": the anchor's world ended") {}))))
        (publish-holder! w k)
        k))))

(defn- lazy-state
  "`state` of a world made managed lazily with holder `k` under `ahk`."
  [state k ahk]
  (assoc state ::holder k ::anchor ahk))

(defn- durable-holder!
  "`w`'s own holder for `register!` and `fork!`: minted when `w` has none
   and inherits none. Refused in an engine fork, also one made managed
   lazily: its branches settle by discard only, so it holds no system of
   its own and no fork of the layer (F10)."
  [w op]
  (let [lazy! #(throw (refusal ::lazy-world
                               (str op ": an engine fork; register or fork in a world the layer made (F10)")
                               {}))
        own (fn [] (when-let [hk (own-holder w)]
                     (when (some-> (entry hk) deref :record deref :lazy?) (lazy!))
                     hk))]
    (or (own)
        (locking holder-lock
          (or (own)
              (if (inherited-holder w)
                (lazy!)
                (let [hk (mint-holder! w nil nil nil {} true)]
                  (engine/swap-world! w assoc ::holder hk)
                  hk)))))))

(defn- writing-holder!
  "`[hk minted?]`: `w`'s own holder, made lazily under its anchor from
   `state` (`w`'s state, read by the caller) when `w` has none (F10). The
   caller records a minted holder in `w`'s state (`lazy-state`). Calls no
   world."
  [w state sid op]
  (if-let [hk (own-holder w)]
    [hk false]
    (do (when-not (::holder state)
          (throw (refusal ::unknown-system "the world has no such system" {:sid sid})))
        (when-not (get (lazy-systems state) sid)
          (throw (if (get-in state [::systems sid])
                   (refusal ::no-frozen-base (str op ": the world records no version of this system (F10)") {:sid sid})
                   (refusal ::unknown-system "the world has no such system" {:sid sid}))))
        (locking lazy-lock
          (if-let [hk (own-holder w)]
            [hk false]
            [(lazy-holder! w state op) true])))))

(defn register!
  "Registers `sys` in world `w` and returns its id (default
   `(yp/system-id sys)`). `w` holds the canonical handle; in a fork it is a
   child-only system, adopted by the parent on merge. `:policy` overrides
   per-system settlement hooks (`:conflicts`, `:diff`, `:merge`, `:cleanup`,
   each called with a map, §2.6) and `:locate` (what identifies a branched
   overlay in `locators`); `:meta` is the registrant's plain data
   (`:merge-rank` orders merges). Refused in a body, in an engine fork
   (`::lazy-world`, F10),
   in a fork whose settlement is not `:open`, for an id `w` already has and
   for a system without owned snapshot or checkpoint overlays."
  [w sys {:keys [id policy meta]}]
  (host-only! "register!")
  (let [sid (or id (yp/system-id sys))
        _ (check-forkable! sys sid)
        ;; this registration's identity: a head read for an earlier one of
        ;; the same id is never recorded for it (`with-head`)
        reg (random-uuid)
        hk (durable-holder! w "register!")
        e (entry hk)]
    ;; admission and the reservation of the id are one step under the
    ;; record's serialization point (review 6): a settlement claim either
    ;; sees the system or refuses it
    (locking claim-lock
      (check-record-open! (:record @e) "register!")
      (when (contains? (:systems @e) sid)
        (throw (refusal ::already-registered "register!: the world already has this system" {:sid sid})))
      (swap! e #(-> % (assoc-in [:systems sid] {:base nil :meta meta :reg reg}) (assoc-in [:handles sid] sys)))
      (if policy (swap! policies assoc [hk sid] policy) (swap! policies dissoc [hk sid])))
    (try (let [[head n] (next-head! hk sid sys)]
           (engine/swap-world! w assoc-in [::systems sid]
                               (cond-> {:base nil :meta meta :reg reg} head (assoc :head head :head-seq n))))
         (catch #?(:clj Throwable :cljs :default) t
           (locking claim-lock
             (swap! e #(-> % (update :systems dissoc sid) (update :handles dissoc sid)))
             (swap! policies dissoc [hk sid]))
           (throw t)))
    sid))

(defn unregister!
  "Drops the registration of `sid` in `w`, the world that registered it: its
   record and handle go, the store's lifetime stays the caller's (L6).
   Refused for a system `w` inherited and in a fork whose settlement is not
   `:open`. True when it was registered."
  [w sid]
  (host-only! "unregister!")
  (let [hk (own-holder w)
        e (entry hk)]
    (when e
      (when (locking claim-lock
              (check-record-open! (:record @e) "unregister!")
              (when-let [s (get-in @e [:systems sid])]
                (when (:base s)
                  (throw (refusal ::inherited-system "unregister!: the system is inherited from the parent" {:sid sid})))
                (swap! e #(-> % (update :systems dissoc sid) (update :handles dissoc sid)))
                (swap! policies dissoc [hk sid])
                true))
        (engine/swap-world! w update ::systems dissoc sid)
        true))))

(defn systems
  "{sid meta} of the systems world `w` has: its own and those it inherits
   from its parent (for an unmanaged world, as at its fork)."
  [w]
  (let [m (if-let [e (entry (own-holder w))]
            (:systems @e)
            (get (try (engine/world-state w)
                      (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
                        (if (released-ex? e) nil (throw e))))
                 ::systems))]
    (into {} (map (fn [[k v]] [k (:meta v)])) m)))

;; ---------------------------------------------------------------------------
;; Queries

(defn fork-of
  "The layer `Fork` of world `w`, or nil when `w` is not one (or its record
   settled and its world completed)."
  [w]
  (when-let [e (entry (own-holder w))]
    (let [{:keys [fork-id record]} @e]
      (when fork-id (->Fork fork-id w record)))))

(defn fork?
  "Whether `w` is a fork the layer made (F8: a transient fork)."
  [w]
  (some? (fork-of w)))

(defn fork-handle?
  "Whether `x` is a Yggdrasil fork handle, in any settlement state."
  [x]
  (instance? Fork x))

(defn managed-ancestor
  "The nearest world, `w` included, the layer made or registered in, or nil
   (F10)."
  [w]
  (if (own-holder w)
    w
    (let [state (try (engine/world-state w)
                     (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
                       (if (released-ex? e) nil (throw e))))
          anc (or (entry-world (entry (::holder state)))
                  (entry-world (entry (anchor-key state))))]
      (when (and anc (engine/descendant? w anc)) anc))))

(defn status
  "The settlement state of `fork`: `:status`, `:phase`, `:operation`,
   `:plan`, `:done`, `:cleaned`, `:owner`, `:leaves`, `:last-error`,
   `:hook-status`, `:hook-error`, `:cleanup` and the rest of the record's
   data."
  [fork]
  (let [r @(:record fork)
        children (some-> (entry (:child r)) deref :obligations keys seq)]
    (cond-> (assoc (record-data r) :hook-error (:hook-error r))
      children (assoc :pending-children (set children)))))

;; ---------------------------------------------------------------------------
;; Settlement records: claims and transitions

(defn- unblocking-children [r]
  (keep #(get @settlements %) (:children r)))

(defn- blocking-children
  "The unsettled children that block a merge, transfer or partition of `r`:
   lazy ones do not, they are discarded once the claim holds (F10)."
  [r]
  (remove #(:lazy? @%) (unblocking-children r)))

(defn- claim-refusal
  "Why `op` cannot claim record `r` (nil when it can)."
  [r op opts]
  (let [id (:fork/id r)
        st (:status r)
        internal? (::internal opts)
        merging? (or (= :merge op) (and (= :recover op) (= :merge (:operation r))))
        allowed (case op
                  (:merge :transfer :partition) #{:open :transferred}
                  :discard #{:open :transferred :incomplete}
                  :recover #{:incomplete})]
    (cond
      (= :settling st)
      (refusal ::settling "another settlement holds the fork" {:fork/id id :operation (:operation r)})
      (and (:lazy? r) (#{:merge :transfer :partition} op))
      (refusal ::lazy-fork (str (name op) ": a lazily managed world's branches are discarded, not settled (F10)")
               {:fork/id id})
      (= :partitioned st)
      (refusal ::partitioned "the fork is partitioned: settle its leaves" {:fork/id id :leaves (:leaves r)})
      (#{:merged :discarded} st)
      (refusal ::settled "the fork is settled" {:fork/id id :status st})
      (not (contains? allowed st))
      (refusal ::fork-not-open (str (name op) ": the fork's settlement is not open") {:fork/id id :status st})
      (and (#{:transferred :incomplete} st) (some? (:owner r)) (not internal?) (not= (:owner opts) (:owner r)))
      (refusal ::not-owner "the fork was transferred: its owner settles it" {:fork/id id :owner (:owner r)})
      (and merging? (or (::parent-ended r) (not (parent-live? r))))
      (refusal ::parent-ended "the parent's runtime ended: the fork cannot merge (F4)" {:fork/id id})
      (and merging? (some-> (entry (:parent r)) deref :record deref :status (not= :open)))
      (refusal ::parent-not-open "the parent's settlement is not open (F4)" {:fork/id id})
      (and (#{:merge :transfer :partition} op)
           (some #(= :constructing (:status @%)) (vals (:obligations @(entry (:child r))))))
      (refusal ::open-children "a fork of this fork is under construction" {:fork/id id})
      (and (#{:merge :transfer :partition} op) (seq (blocking-children r)))
      (refusal ::open-children "the fork has unsettled forks: settle them first (F4)"
               {:fork/id id :children (mapv #(:fork/id @%) (blocking-children r))})
      (and (= :discard op) (not internal?) (some #(= :settling (:status @%)) (unblocking-children r)))
      (refusal ::children-settling "a fork of this fork is settling" {:fork/id id})
      (and (#{:transfer :partition} op) (not (some-> (entry (:child r)) entry-world engine/complete-mark?)))
      (refusal ::runtime-live (str (name op) ": the fork's runtime has not ended") {:fork/id id}))))

(defn- claim!
  "Moves `rec` to `:settling` for `op`, or throws the refusal. Returns the
   record before the claim."
  [rec op opts]
  (locking claim-lock
    (let [r @rec]
      (when-let [ex (claim-refusal r op opts)] (throw ex))
      (reset! rec (-> r
                      (assoc :status :settling
                             :operation (if (= :recover op) (:operation r) op)
                             :phase :claimed
                             ::prior (select-keys r [:status :operation :phase]))
                      (dissoc :last-error :stop-report)))
      r)))

(defn- let-go!
  "Ends a claim with `changes` (a non-terminal status). A parent that ended
   meanwhile discards the fork now, unless the claim released was that
   discard itself (an `:incomplete` discard waits for `recover!` or
   `discard!`, it does not reschedule itself)."
  [rec changes]
  (let [ended? (locking claim-lock
                 (swap! rec #(-> % (merge changes) (dissoc ::prior)))
                 (and (::parent-ended @rec)
                      (not= :discard (:operation @rec))
                      (contains? #{:open :transferred :incomplete} (:status @rec))))]
    (when ended? (run-later! #(discard-internal! rec (::parent-ended @rec))))))

(defn- prior-status [r] (get-in r [::prior :status] :open))

(defn- leaf-records [rec]
  (if (= :partitioned (:status @rec))
    (mapcat leaf-records (vals (::leaf-records @rec)))
    [rec]))

(defn- acknowledge-partitions! [rec]
  (when (and (= :partitioned (:status @rec)) (not (:acknowledged? @rec)))
    (let [leaves (vals (::leaf-records @rec))]
      (doseq [leaf leaves] (acknowledge-partitions! leaf))
      (when (every? #(:acknowledged? @%) leaves)
        (swap! rec assoc :acknowledged? true)))))

(defn- acknowledge!
  "The parent retains the physical fork through its last leaf's cleanup and
   host acknowledgement, independently of the terminal decision registry."
  [rec]
  (let [r @rec
        ch (:child r)
        physical (:record @(entry ch))
        parent (entry (:parent r))
        finished? (locking claim-lock
                    (swap! rec assoc :acknowledged? true)
                    (acknowledge-partitions! physical)
                    (when (:acknowledged? @physical)
                      (swap! parent update :obligations dissoc (:fork/id @physical))
                      true))]
    (when finished?
      (signal-progress! (:parent r))
      (maybe-drop-holder! ch)
      #?(:clj (finish-pending-cleanup! (:parent r)))
      (maybe-drop-holder! (:parent r)))))

(defn- leaf-settled! [rec]
  (when-let [pid (:partition-of @rec)]
    (when-let [prec (get @settlements pid)]
      (when (and (= :partitioned (:status @prec)) (not-any? unsettled? (:leaves @prec)))
        (swap! settlements dissoc pid)
        (journal-quietly! prec :leaves-settled)
        (maybe-drop-holder! (:child @prec))
        (leaf-settled! prec)))))

(defn- terminal!
  "Fixes the outcome `st`: the record leaves the registry and its parent's
   `:children` (review 10), is journaled, and its holder may go."
  [rec st]
  (locking claim-lock
    (swap! rec #(-> % (assoc :status st :phase nil) (dissoc ::prior)))
    (swap! settlements dissoc (:fork/id @rec))
    (when-let [p (get @settlements (:parent-fork @rec))]
      (swap! p update :children disj (:fork/id @rec))))
  (journal-quietly! rec st)
  (leaf-settled! rec)
  (maybe-drop-holder! (:child @rec)))

(defn- run-hook!
  "Runs the record's pending post-commit hooks in order, each once; a throw
   marks `:hook-status :failed` (the outcome stands) and `recover!` reruns
   the hooks that did not complete."
  [rec]
  (loop []
    (if-let [h (first (::hooks @rec))]
      (when (try (h)
                 (swap! rec update ::hooks (comp vec rest))
                 true
                 (catch #?(:clj Throwable :cljs :default) t
                   (swap! rec assoc :hook-status :failed :hook-error t)
                   false))
        (recur))
      (when (#{:pending :failed} (:hook-status @rec))
        (swap! rec #(-> % (assoc :hook-status :completed) (dissoc :hook-error)))))))

(defn- arm-hooks!
  "Queues the hooks of a settlement: `(hook payload)` when given, then the
   record's standing `:on-settled` with `{:fork/id :status :reason}` (P2:
   the owner of a transferred or partitioned record hears of every terminal
   outcome, the layer's own discards included)."
  [rec hook payload st]
  (let [r @rec
        settled (::on-settled r)
        note (cond-> {:fork/id (:fork/id r) :status st :reason (when (= :discarded st) (:reason r))}
               (:partition-of r) (assoc :partition-of (:partition-of r) :leaf (:leaf r)))
        hs (cond-> []
             hook (conj #(hook payload))
             settled (conj #(settled note)))]
    (when (seq hs)
      (swap! rec assoc ::hooks hs :hook-status :pending :hook-error nil))))

#?(:clj
   (do
     ;; ------------------------------------------------------------------------
     ;; Resolution

     (declare resolve-system!)

     (defn- unknown-system [sid]
       (refusal ::unknown-system "the world has no such system" {:sid sid}))

     (defn- open-overlay [ph base]
       (if-let [cp (:checkpoint base)]
         (yp/overlay-at-checkpoint ph cp {:sync? true :mode :frozen})
         (yp/overlay-at ph (:snapshot base) {:sync? true})))

     (defn- nearest-handle
       "The handle of `sid` at `hk` or its nearest ancestor holder that has
        one, branching none."
       [hk sid]
       (loop [k hk n 0]
         (let [m (some-> (entry k) deref)]
           (cond
             (or (nil? m) (> n 10000)) (throw (unknown-system sid))
             (get-in m [:handles sid]) (get-in m [:handles sid])
             :else (recur (:parent m) (inc n))))))

     (defn- branch!
       "The first resolution of an inherited system in a fork: an owned
        overlay at the recorded base, over the immediate parent's handle (F4),
        which branches the parent first if it has not. A lazily managed
        world's overlay opens on the nearest handle of its anchor's line at
        the version it inherited, which may be a commit of a sibling's branch
        (F10): every overlay of a system shares its store. Single-flight per
        holder and system."
       [hk sid]
       (let [e (entry hk)
             p (promise)
             [old _] (swap-vals! e (fn [m] (if (or (get-in m [:handles sid]) (get-in m [:pending sid]))
                                             m
                                             (assoc-in m [:pending sid] p))))]
         ;; a pending branch first: its handle is installed before it is
         ;; journaled, and is not used until that succeeded
         (cond
           (get-in old [:pending sid]) (let [[h t] @(get-in old [:pending sid])] (if t (throw t) h))
           (get-in old [:handles sid]) (get-in old [:handles sid])
           :else
           (try
             (let [{:keys [record parent systems]} @e
                   base (get-in systems [sid :base])]
               (check-record-open! record "system")
               (when-not (entry parent)
                 (throw (refusal ::parent-ended "system: the parent's holder is gone" {:sid sid})))
               (let [ph (if (and record (:lazy? @record))
                          (nearest-handle parent sid)
                          (resolve-system! parent sid))
                     ov (open-overlay ph base)
                     h (ovl/overlay-system ov)
                     ;; the settlement claim serializes with this install: a
                     ;; resolution that lost the race (the fork was claimed or
                     ;; settled meanwhile) discards the overlay it opened, so
                     ;; no branch escapes settlement (review 2)
                     installed? (locking claim-lock
                                  (when (and (identical? e (entry hk))
                                             (or (nil? record) (= :open (:status @record))))
                                    (swap! e #(-> % (assoc-in [:handles sid] h) (assoc-in [:overlays sid] ov)))
                                    true))]
                 (when-not installed?
                   (try (yp/discard! ov) (catch Throwable _ nil))
                   (throw (refusal ::fork-not-open "system: the fork was claimed or settled while branching"
                                   {:sid sid})))
                 (when record
                   (try (journal! record :branched)
                        (catch Throwable t
                          (swap! e #(-> % (update :handles dissoc sid) (update :overlays dissoc sid)))
                          (try (yp/discard! ov) (catch Throwable _ nil))
                          (throw t))))
                 ;; the branch opened at the version the world records, so
                 ;; its head needs no new record
                 (swap! e update :pending dissoc sid)
                 (deliver p [h nil])
                 h))
             (catch Throwable t
               (swap! e update :pending dissoc sid)
               (deliver p [nil t])
               (throw t))))))

     (defn- resolve-system! [hk sid]
       (let [e (entry hk)
             m (some-> e deref)]
         (or (when-not (get-in m [:pending sid]) (get-in m [:handles sid]))
             (let [s (get-in m [:systems sid])]
               (if (and s (:base s)) (branch! hk sid) (throw (unknown-system sid)))))))

     (defn system
       "The handle world `w` uses for system `sid`. In a fork the first call
        branches the store at the base recorded at the fork (an owned overlay
        over the immediate parent's handle, which branches the parent first if
        it has not); later calls return the same handle. In an unmanaged world
        the first call makes it managed under its anchor and branches at the
        version its state records (F10). Refused in a body or under a world's
        gate (B7), and for an unbranched system of a fork whose settlement is
        not `:open`. Write through `write!` (or call `sync-heads!`) so that
        engine forks made afterwards see the write."
       [w sid]
       (host-only! "system")
       (if-let [hk (own-holder w)]
         (if (entry hk)
           (resolve-system! hk sid)
           (throw (refusal ::fork-not-open "system: the fork is settled and its world complete" {:sid sid})))
         (let [state (engine/world-state w)
               [hk minted?] (writing-holder! w state sid "system")]
           (when minted?
             (engine/swap-world! w lazy-state hk (anchor-key state)))
           (resolve-system! hk sid))))

     (defn scope!
       "Scopes the lazy branches made in engine forks of `w` to `w`'s
        lifetime: when `w` completes, every unsettled record lazily made in a
        world forked from `w` after this call is discarded (F11, with reason
        `:scope-ended`), whatever its anchor. For a short-lived world many
        forks derive from, such as one inference's frozen caller fork. A
        fork that outlives `w` and writes afterwards is refused
        (`::scope-ended`). Not a host operation: callable wherever `w` may be
        forked. Returns `w`."
       [w]
       (let [id (random-uuid)]
         (engine/swap-world! w assoc ::scope id)
         (locking claim-lock (swap! live-scopes conj id))
         (engine/on-complete
          w (fn []
              ;; first, so that a lazy record made from now on discards
              ;; itself (`lazy-holder!`) instead of waiting for its anchor
              (locking claim-lock (swap! live-scopes disj id))
              (run-later! #(discard-scope! id 0))))
         w))

     (def ^:private scope-retry-ms
       "Delays before the retries of a scope's discards that failed (a
        journal or cleanup that threw): about a minute in all."
       [100 1000 5000 15000 40000])

     (defonce ^:private retry-timer
       (java.util.concurrent.Executors/newSingleThreadScheduledExecutor
        (reify java.util.concurrent.ThreadFactory
          (newThread [_ r] (doto (Thread. ^Runnable r "spindel-ygg-scope-retry") (.setDaemon true))))))

     (defn- discard-scope!
       "Discards the unsettled lazy records of scope `id`; retries those
        still open after a failure (`scope-retry-ms`). What is open after the
        last retry stays listed by `scope-leftovers`."
       [id attempt]
       (doseq [rec (records-where :scope id)]
         (try (parent-ended! rec :scope-ended)
              (catch Throwable _ nil)))
       (when (and (< attempt (count scope-retry-ms))
                  (some #(#{:open :incomplete} (:status @%)) (records-where :scope id)))
         (.schedule ^java.util.concurrent.ScheduledExecutorService retry-timer
                    ^Runnable (fn [] (run-later! #(discard-scope! id (inc attempt))))
                    (long (nth scope-retry-ms attempt))
                    java.util.concurrent.TimeUnit/MILLISECONDS)))

     (defn scope-leftovers
       "The forks of lazy records whose scope ended and which are not settled
        yet: being discarded, waiting for a retry (`scope-retry-ms`), or left
        after the last retry failed. Discards are asynchronous, so a record
        may be listed briefly after its scope ended. `discard!` or
        `recover!` one after fixing what failed. Cleanup deferred past a
        discard (`:cleanup :pending`) is the record's, as for any fork."
       []
       (keep (fn [rec]
               (let [r @rec]
                 (when (and (:lazy? r) (:scope r) (not (contains? @live-scopes (:scope r))))
                   (->Fork (:fork/id r) (entry-world (entry (:child r))) rec))))
             (vals @settlements)))

     (defn sync-heads!
       "Records in `w`'s state the version each system handle `w` holds (or
        only `sid`'s) is at, for engine forks made afterwards (F10). Needed
        after writes not made through `write!`, e.g. directly on a registered
        handle: one snapshot id and one world-state write per system."
       ([w] (sync-heads! w nil))
       ([w sid]
        (host-only! "sync-heads!")
        (when-let [hk (own-holder w)]
          (doseq [[k h] (some-> (entry hk) deref :handles)
                  :when (or (nil? sid) (= sid k))]
            (stamp-head! w hk k h)))
        nil))

     (defn write!
       "Calls `(f handle)` with the handle world `w` uses for `sid` (`system`),
        then records the version the handle is at in `w`'s state, so engine
        forks of `w` made afterwards inherit the write (F10). Returns what `f`
        returns. A host operation (B7); a body uses `offload-write!`."
       [w sid f]
       (host-only! "write!")
       (let [h (system w sid)
             r (f h)]
         (stamp-head! w (own-holder w) sid h)
         r))

     (defn plan
       "The part of a world's state that `write-planned!` and `view-planned`
        need: pure, so a body reads it from its own state at its site
        (`(plan (sp/world-state (sp/current-world)))`)."
       [state]
       (select-keys state [::holder ::anchor ::scope ::systems]))

     (defn write-planned!
       "`write!` for a body, in two halves around an offload: runs in the
        offload with `p`, the body's `plan` read at its site, and calls no
        world (spec §5.0, offload). Resolves the handle of `sid` (a first
        write makes the world managed lazily under its anchor, F10), calls
        `(f handle)` and reads the version the handle is at. Returns
        `{:result r :commit c}`; the body records `c` in its state with
        `(sp/swap-world! w commit c)` when it resumes, so forks made from
        then on inherit the write. A run cancelled in between leaves a lazy
        record the world does not name; its anchor or scope discards it."
       [w p sid f]
       (let [[hk _] (writing-holder! w p sid "write!")
             h (resolve-system! hk sid)
             preg (get-in p [::systems sid :reg])
             _ (when-not (= preg (get-in @(entry hk) [:systems sid :reg]))
                 ;; the plan names another registration of `sid` than the
                 ;; handle: refused before the write, which would land in a
                 ;; store whose version the commit could not record
                 (throw (refusal ::stale-plan "write!: the system was registered again since the plan" {:sid sid})))
             r (f h)
             [head n reg] (next-head! hk sid h)]
         {:result r
          :commit (cond-> {:sid sid :reg (or reg preg)}
                    head (assoc :head head :seq n)
                    ;; until the world's state names its holder, every
                    ;; write carries it: a cancelled first write's commit
                    ;; is then made good by the next one (idempotent)
                    (not= hk (::holder p)) (assoc :holder hk :anchor (anchor-key p)))}))

     (defn commit
       "The state after a planned write (`write-planned!`'s `:commit`): the
        holder it made, and the version it wrote unless a later one is
        recorded. Pure, for `sp/swap-world!` in the body."
       [state {:keys [sid head seq reg holder anchor]}]
       (cond-> state
         holder (lazy-state holder anchor)
         head (with-head sid head seq reg)))

     (defmacro offload-write!
       "In a body: calls `(f handle)` on the current world's own handle of
        system `sid` (its first write branches the store, F10), in an
        offload, and records the version it wrote in the world's state when
        the body resumes, so worlds forked from then on inherit it. Returns
        what `f` returns. The world's state is read and written by the body
        at its site; the offload only does the store's I/O (§5.0)."
       [sid f]
       `(let [w# (org.replikativ.spindel.core/current-world)
              sid# ~sid
              f# ~f
              p# (plan (org.replikativ.spindel.core/world-state w#))
              r# (org.replikativ.spindel.core/offload (fn [] (write-planned! w# p# sid# f#)))]
          (org.replikativ.spindel.core/swap-world! w# commit (:commit r#))
          (:result r#)))

     (defmacro offload-view
       "In a body: a read-only view of system `sid` at the version the
        current world sees (`view`), opened in an offload. Never branches."
       [sid]
       `(let [w# (org.replikativ.spindel.core/current-world)
              sid# ~sid
              p# (plan (org.replikativ.spindel.core/world-state w#))]
          (org.replikativ.spindel.core/offload (fn [] (view-planned w# p# sid#)))))

     (defn- as-of-base
       "A read-only view of `sid` at `base`, through the nearest holder from
        `hk` up that has a handle of it."
       [hk sid base]
       (when (:checkpoint base)
         (throw (refusal ::no-view "view: an unbranched checkpoint base has no read-only view" {:sid sid})))
       (loop [k hk n 0]
         (let [m (some-> (entry k) deref)]
           (cond
             (or (nil? m) (> n 10000)) (throw (unknown-system sid))
             (get-in m [:handles sid]) (yp/as-of (get-in m [:handles sid]) (:snapshot base))
             :else (recur (:parent m) (inc n))))))

     (declare view-planned)

     (defn view
       "A read-only view of system `sid` in world `w` that never branches: `w`'s
        handle when it has one, else the store at `w`'s recorded base (`as-of`).
        An unmanaged world reads at the version its state recorded at its fork
        (F10), never an ancestor's moving head; a world with no managed
        ancestor reads none. A checkpoint version has no read-only view
        (`::no-view`). A host operation (B7); a body uses `offload-view`."
       [w sid]
       (host-only! "view")
       (view-planned w (when-not (own-holder w) (plan (engine/world-state w))) sid))

     (defn view-planned
       "`view` for a body: runs in an offload with `p`, the body's `plan`
        read at its site, and calls no world (spec §5.0, offload)."
       [w p sid]
       (if-let [hk (own-holder w)]
         (let [m @(entry hk)]
           (or (when-not (get-in m [:pending sid]) (get-in m [:handles sid]))
               (if-let [s (get-in m [:systems sid])]
                 (if (:base s)
                   (as-of-base hk sid (:base s))
                   (resolve-system! hk sid))
                 (throw (unknown-system sid)))))
         (let [state p
               ihk (::holder state)
               ahk (anchor-key state)
               anc (entry-world (entry ahk))]
           (when-not (and anc (engine/descendant? w anc))
             (throw (refusal ::no-managed-ancestor "view: the world has no managed ancestor (F10)" {:sid sid})))
           (let [s (get-in state [::systems sid])
                 version (version-of s)]
             (cond
               (nil? s) (throw (unknown-system sid))
               ;; the version recorded at the fork, never an ancestor's
               ;; moving head (F10, review 9)
               version (as-of-base (if (entry ihk) ihk ahk) sid version)
               :else (throw (refusal ::no-frozen-base
                                     "view: the world records no version of this system (F10)"
                                     {:sid sid})))))))

     (defn snapshot-ids
       "{sid snapshot-id} of world `w`: a branched or registered system's head,
        else its recorded base (the snapshot id, or the checkpoint origin): the
        fork's state token."
       [w]
       (host-only! "snapshot-ids")
       (let [token (fn [handles sid base]
                     (if-let [h (get handles sid)]
                       (some-> (yp/snapshot-id h) str)
                       (or (:snapshot base) (:checkpoint base))))]
         (if-let [e (entry (own-holder w))]
           (let [{:keys [systems handles]} @e]
             (into {} (map (fn [[sid {:keys [base]}]] [sid (token handles sid base)])) systems))
           (into {} (map (fn [[sid s]] [sid (token {} sid (version-of s))]))
                 (get (engine/world-state w) ::systems)))))

     ;; ------------------------------------------------------------------------
     ;; Forks

     (defn- base-of [phk pe sid]
       (if-let [h (get-in pe [:handles sid])]
         (or (head-of phk sid h)
             ;; a `:head` policy that names no version must not be replaced
             ;; by the handle's own snapshot, which may be local to it
             (when (:head (policy-of phk sid))
               (throw (refusal ::no-head "fork!: the :head policy named no version" {:sid sid})))
             {:snapshot (str (yp/snapshot-id h))})
         (get-in pe [:systems sid :base])))

     (defn- check-base! [sid base]
       (let [s (:snapshot base) cp (:checkpoint base)]
         (when-not (and (map? base)
                        (if cp
                          (and (nil? s) (yp/checkpoint-origin? cp))
                          (or (uuid? s) (and (string? s) (seq s)))))
           (throw (refusal ::invalid-base "fork!: a base is {:snapshot id} or {:checkpoint origin}"
                           {:sid sid :base base})))))

     (defn fork!
       "A host fork of `parent` with the layer's record (F1): the engine fork is
        uncounted and owned by `:owner`'s root scope (default `parent`), so the
        owner's close joins it. Each system of `parent` gets a base, from
        `:bases` (`{sid {:snapshot id}}` or `{sid {:checkpoint origin}}`), else
        the parent's handle's snapshot id, else the parent's own base; nothing
        branches now. `:meta` is the caller's data, `:journal` is called with
        the record's data at creation and at every change of status, plan,
        done set and branches (F6a), and `:on-discard` runs when the layer
        discards the fork by itself (its parent's world ended, or a discard of
        its parent cascaded). `:before-cleanup` is a standing host action
        called with {:fork/id :operation :reason} after world completion and
        child settlement, before the physical fork's stores are cleaned. Its
        successful return is shared by all leaves; throw to request retry.
        `:init-state` is passed to the engine fork
        unchanged (`core/fork!`: `(f state {:world-id id})`, the child's initial
        world state, seen by its first entry); not with another `:owner`.
        Refused in an engine fork (`::lazy-world`, F10) and when `parent` is a fork whose
        settlement is not `:open`."
       [parent {:keys [owner bases meta journal on-discard before-cleanup init-state]}]
       (host-only! "fork!")
       (let [phk (durable-holder! parent "fork!")
             pe (entry phk)
             prec (:record @pe)]
         (check-record-open! prec "fork!")
         (doseq [[sid b] bases]
           (when-not (contains? (:systems @pe) sid) (throw (unknown-system sid)))
           (check-base! sid b))
         (let [id (random-uuid)
               rec (atom {:fork/id id :parent phk :parent-fork (:fork-id @pe) :status :constructing
                          :parent-world-id (engine/world-id parent)
                          :plan nil :done #{} :cleaned #{} :children #{} :owner nil :meta meta
                          ::journal journal ::on-discard on-discard ::before-cleanup before-cleanup})
               child-world (volatile! nil)
               chk (volatile! nil)
               rollback! (fn []
                           (when @chk (drop-holder! @chk))
                           (locking claim-lock (swap! pe update :obligations dissoc id))
                           (signal-progress! phk)
                           (finish-pending-cleanup! phk)
                           (maybe-drop-holder! phk))]
           (locking claim-lock
             (when (or (not (identical? pe (entry phk))) (:complete? @pe) (engine/complete-mark? parent))
               (throw (refusal ::parent-ended "fork!: the parent completed during construction" {})))
             (check-record-open! prec "fork!")
             (swap! pe assoc-in [:obligations id] (observe-progress! rec)))
           (let [[fork ended]
                 (try
                   (let [child (vreset! child-world
                                        (engine/fork! parent (cond-> {}
                                                               owner (assoc :owner owner)
                                                               init-state (assoc :init-state init-state))))
                         pm @pe
                         syss (into {} (map (fn [[sid {m :meta r :reg}]]
                                              [sid {:base (or (get bases sid) (base-of phk pm sid)) :meta m :reg r}]))
                                    (:systems pm))
                         hk (mint-holder! child id phk rec {} true)]
                     (vreset! chk hk)
                     (swap! rec assoc :child hk :child-world-id (engine/world-id child))
                     (engine/swap-world! child #(-> % (assoc ::holder hk) (dissoc ::anchor)
                                                    (assoc ::systems (update-vals syss (fn [s] (assoc s :head (:base s)))))))
                     (swap! (entry hk) assoc :systems syss)
                     (journal! rec :created (assoc @rec :status :open))
                     ;; After successful journaling the admission must publish.
                     ;; If the parent ended, the new fork owes a discard.
                     (let [ended (locking claim-lock
                                   (let [reason (or (::parent-ended @rec)
                                                    (when (or (:complete? @pe) (engine/complete-mark? parent)) :parent-ended))]
                                     (when (and prec (unsettled? (:fork/id @prec)))
                                       (swap! prec update :children conj id))
                                     (swap! rec #(cond-> (assoc % :status :open) reason (assoc ::parent-ended reason)))
                                     (swap! settlements assoc id rec)
                                     reason))]
                       [(->Fork id child rec) ended]))
                   (catch Throwable t
                     ;; The engine can hand inherited work off before fork!
                     ;; returns. Hold the parent's stores until that work exits.
                     (if-let [child (or @child-world
                                        (when (hs/condition? t :released) (:child (ex-data t))))]
                       (do (swap! rec assoc ::rollback-world child)
                           ;; off this thread on the agent pool with the
                           ;; caller's bindings, as `future`; once on a fresh
                           ;; thread if the pool refuses; on this host thread
                           ;; when no thread starts and no queued copy runs
                           (let [undo (bound-fn* (fn []
                                                   (try (engine/on-complete child rollback!) (catch Throwable _ nil))
                                                   (try (engine/release-world! child) (catch Throwable _ nil))))]
                             (hs/execute-surely-or! clojure.lang.Agent/soloExecutor (fn [_] (undo)) undo)))
                       (try (rollback!) (catch Throwable _ nil)))
                     (throw t)))]
             (when ended (run-later! #(parent-ended! rec ended)))
             fork))))

     (defn inherit!
       "Gives the fork world `w` the system `sid` that its parent got after the
        fork was made, and returns `sid`. From then on it is as if the fork had
        found it there: nothing branches before the first use, and settlement
        includes it. `base` is as in `fork!`'s `:bases`, by default what a fork
        made now would get. Forks of `w` that exist already don't get it.
        Refused when `w` is no fork or its settlement is not `:open`, when the
        parent ended or has no such system, and for an id `w` already has."
       ([w sid] (inherit! w sid nil))
       ([w sid base]
        (host-only! "inherit!")
        (let [hk (own-holder w)
              e (entry hk)
              rec (some-> e deref :record)
              _ (when-not rec (throw (refusal ::not-a-fork "inherit!: the world is not a fork" {:sid sid})))
              pe (entry (:parent @rec))
              held (fn []
                     (check-record-open! rec "inherit!")
                     (when (or (nil? pe) (:complete? @pe) (::parent-ended @rec))
                       (throw (refusal ::parent-ended "inherit!: the parent ended" {:sid sid})))
                     (when (contains? (:systems @e) sid)
                       (throw (refusal ::already-registered "inherit!: the world already has this system" {:sid sid})))
                     (or (get-in @pe [:systems sid]) (throw (unknown-system sid))))
              _ (held)
              ;; I/O, so not under the lock
              base (or base (base-of (:parent @rec) @pe sid))]
          (check-base! sid base)
          (let [system (locking claim-lock
                         (let [system (-> (held) (select-keys [:meta :reg]) (assoc :base base))]
                           (swap! e assoc-in [:systems sid] system)
                           system))]
            ;; as `fork!`: the world sees the base until it writes, so
            ;; engine forks of `w` read and branch there (F10)
            (try (engine/swap-world! w assoc-in [::systems sid] (assoc system :head base))
                 (catch Throwable t
                   (locking claim-lock (swap! e update :systems dissoc sid))
                   (throw t))))
          sid)))

     ;; ------------------------------------------------------------------------
     ;; Diff and conflicts

     (defn- branched [r ce]
       (filter #(get-in ce [:overlays %]) (sort-by str (scope r ce))))

     (defn- policy-ctx [r sid]
       (let [ce @(entry (:child r))
             ov (get-in ce [:overlays sid])]
         {:sid sid
          :parent (get-in (some-> (entry (:parent r)) deref) [:handles sid])
          :child (get-in ce [:handles sid])
          :overlay ov
          :base (get-in ce [:systems sid :base])
          :meta (get-in ce [:systems sid :meta])}))

     (defn- default-conflicts [{:keys [sid parent child]}]
       (if (nil? parent)
         []  ; an unbranched parent fork is still at its base
         (try (vec (yp/conflicts parent (str (yp/snapshot-id parent)) (str (yp/snapshot-id child))))
              (catch Throwable t [{:system sid :indeterminate? true :error (ex-message t)}]))))

     (defn- system-conflicts [r sid]
       (let [ctx (policy-ctx r sid)
             f (or (:conflicts (policy-of (:child r) sid)) default-conflicts)]
         (mapv #(assoc % :system sid) (f ctx))))

     (defn conflicts
       "The conflicts of `fork`'s branched systems (in its scope) against the
        parent's head, each tagged `:system`: the system's `:conflicts`
        policy, by default `yp/conflicts` of parent head and child head (a
        throwing detector is an indeterminate conflict). Host data only: also
        on a closed fork."
       [fork]
       (host-only! "conflicts")
       (let [r @(:record fork)
             ce @(entry (:child r))]
         (vec (mapcat #(system-conflicts r %) (branched r ce)))))

     (defn- default-diff [{:keys [child overlay]}]
       (yp/diff child (str (yp/base-ref overlay)) (str (yp/snapshot-id child))))

     (defn diff
       "{sid delta} of `fork`'s branched systems (in its scope): the system's
        `:diff` policy, by default `yp/diff` from the recorded base to the
        child's head (the fork's own changes). Host data only: also on a
        closed fork."
       [fork]
       (host-only! "diff")
       (let [r @(:record fork)
             ce @(entry (:child r))]
         (into {} (map (fn [sid]
                         [sid ((or (:diff (policy-of (:child r) sid)) default-diff) (policy-ctx r sid))]))
               (branched r ce))))

     ;; ------------------------------------------------------------------------
     ;; Settlement steps

     (defn- stuck? [rep]
       (or (= :stuck rep) (= :stuck (:status rep))))

     (defn- seal-live!
       "Seals `w` and returns true, or false when its runtime already ended
        (released or complete): nothing to stop, restart or close."
       [w]
       (if (engine/complete-mark? w)
         false
         (try (engine/seal! w) true
              (catch clojure.lang.ExceptionInfo e (if (released-ex? e) false (throw e))))))

     (defn- refused-ex [rec reason cause data]
       (ex-info (str "settlement refused: " (name reason))
                (merge {:type ::refused :reason reason :fork/id (:fork/id @rec)} data)
                cause))

     (defn- reopen!
       "A refusal before any store changed: the fork goes back to its state
        before the claim, unsealed with its runtime restarted when it was live
        (F5). Returns the exception to throw."
       [rec child opts live? reason cause data]
       (let [restart-error (when live?
                             (try (engine/unseal! child)
                                  (when-let [f (:restart opts)] (f))
                                  nil
                                  (catch Throwable t t)))]
         (let-go! rec (cond-> {:status (prior-status @rec) :phase nil :plan nil :last-error cause}
                        restart-error (assoc :restart-error restart-error)))
         (journal-quietly! rec :refused)
         (refused-ex rec reason cause (cond-> data restart-error (assoc :restart-error restart-error)))))

     (defn- incomplete! [rec cause]
       (let-go! rec {:status :incomplete :last-error cause})
       (journal-quietly! rec :incomplete)
       (ex-info "settlement incomplete: some systems landed, recover! resumes it"
                {:type ::incomplete :fork/id (:fork/id @rec) :done (:done @rec)} cause))

     (defn- close!
       "Ends the fork's runtime: the caller's `:close`, by default release and
        a join bounded by `:deadline-ms`. Returns the report (nil when it
        completed in time)."
       [child opts]
       (try
         (if-let [f (:close opts)]
           (f)
           (do (engine/release-world! child)
               (when (= ::timeout (engine/await-complete child (:deadline-ms opts default-deadline-ms) ::timeout))
                 :timeout)))
         (catch Throwable t {:error t})))

     (defn- cleanup-system! [r sid]
       (let [ce @(entry (:child r))
             {:keys [meta base]} (get-in ce [:systems sid])
             ov (get-in ce [:overlays sid])
             f (:cleanup (policy-of (:child r) sid))]
         (cond
           ov (if f (f {:sid sid :handle ov :meta meta}) (yp/discard! ov))
           (and (nil? base) f) (f {:sid sid :handle (get-in ce [:handles sid]) :meta meta}))
         (swap! (entry (:child r)) #(-> % (update :handles dissoc sid) (update :overlays dissoc sid)))))

     (defn- cleanup-plan
       "The systems a settlement cleans up: overlays in scope; for a discard
        also the child-only systems not adopted by a merge."
       [r ce]
       (vec (filter (fn [sid]
                      (or (get-in ce [:overlays sid])
                          (and (= :discard (:operation r)) (nil? (get-in ce [:systems sid :base]))
                               (not (contains? (:done r) sid)))))
                    (sort-by str (scope r ce)))))

     (defn- run-cleanup!
       "Cleans the record's systems not cleaned yet, journaling each. Returns
        nil, or the first failure."
       [rec]
       (let [r @rec
             e (entry (:child r))]
         (if-not e
           (let [t (refusal ::holder-gone "cleanup: the fork's holder is gone" {:fork/id (:fork/id r)})]
             (swap! rec assoc :cleanup :failed :last-error t)
             t)
           (let [todo (remove (:cleaned r) (cleanup-plan r @e))]
             (try
               (doseq [sid todo]
                 (cleanup-system! @rec sid)
                 (swap! rec update :cleaned conj sid)
                 (journal! rec :cleaned))
               (swap! rec assoc :cleanup :done)
               nil
               (catch Throwable t
                 ;; the holder keeps the overlays and policies the retry needs
                 (swap! rec assoc :cleanup :failed :last-error t)
                 t))))))

     (defn- host-cleanup!
       "Leaves share a physical fork and one host acknowledgement. A concurrent
        leaf can wait for the same attempt outside the layer lock."
       [e r]
       (let [physical (:record @e)]
         (when-let [f (::before-cleanup @physical)]
           (let [attempt (promise)
                 current (locking claim-lock
                           (or (::host-attempt @physical)
                               (do (swap! physical assoc ::host-attempt attempt) attempt)))]
             (when (identical? attempt current)
               (try
                 (f {:fork/id (:fork/id @physical) :operation (:operation r) :reason (:reason r)})
                 (deliver attempt nil)
                 (catch Throwable t
                   (deliver attempt t)
                   (locking claim-lock (swap! physical dissoc ::host-attempt)))))
             (when-let [error @current] (throw error))))))

     (defn- ready-to-clean? [e]
       (and (empty? (:obligations @e))
            (or (:complete? @e) (some-> (entry-world e) engine/complete-mark?) (nil? (entry-world e)))))

     (defn- clean-when-ready!
       "Returns a per-system failure (the existing incomplete-discard
        contract). A host failure is retryable after the decision."
       [rec]
       (let [e (entry (:child @rec))]
         (if-not (ready-to-clean? e)
           (do (swap! rec assoc :cleanup :pending) nil)
           (when (try (host-cleanup! e @rec) true
                      (catch Throwable t
                        (swap! rec assoc :cleanup :failed :last-error t)
                        false))
             (run-cleanup! rec)))))

     (defn- advance-terminal!
       "Advance one terminal fork after its journal step. Physical cleanup
        precedes hooks. A wake from world or child completion never retries
        a failure without an explicit recovery request."
       [rec retry?]
       (when (locking claim-lock
               (let [r @rec]
                 (when (and (::committed r) (not (:acknowledged? r))
                            (not (::advancing r)))
                   (swap! rec assoc ::advancing true)
                   true)))
         (try
           (when (and (or (= :pending (:cleanup @rec))
                          (and retry? (= :failed (:cleanup @rec))))
                      (ready-to-clean? (entry (:child @rec))))
             (clean-when-ready! rec)
             (journal-quietly! rec :cleanup))
           (when (= :done (:cleanup @rec))
             (when (or (= :pending (:hook-status @rec))
                       (and retry? (= :failed (:hook-status @rec))))
               (run-hook! rec))
             (when (contains? #{nil :completed} (:hook-status @rec))
               (acknowledge! rec)))
           (finally
             (swap! rec dissoc ::advancing)
             ;; A child/world wake can race the check before we release this
             ;; single-flight claim.
             (when (and (= :pending (:cleanup @rec))
                        (ready-to-clean? (entry (:child @rec))))
               (advance-terminal! rec false))))))

     (defn- finish-pending-cleanup! [hk]
       (when-let [rec (some-> (entry hk) deref :record)]
         (doseq [r (leaf-records rec)]
           (when (= :pending (:cleanup @r))
             (run-later! #(advance-terminal! r false))))))

     (defn- merge-plan [r ce]
       (let [rank (fn [sid] [(or (get-in ce [:systems sid :meta :merge-rank]) Long/MAX_VALUE) (str sid)])
             sids (scope r ce)]
         (vec (concat (sort-by rank (filter #(get-in ce [:overlays %]) sids))
                      (sort-by rank (filter #(nil? (get-in ce [:systems % :base])) sids))))))

     (defn- adopt!
       "A child-only system joins the parent world with its meta and policy.
        `rec` is the settlement that adopts it (a leaf's, when partitioned)."
       [rec sid]
       (let [r @rec
             ce @(entry (:child r))
             phk (:parent r)
             pe (entry phk)
             pw (entry-world pe)
             {:keys [meta]} (get-in ce [:systems sid])
             h (get-in ce [:handles sid])]
         (when-not (and pe pw) (throw (refusal ::parent-ended "merge: the parent is gone" {:sid sid})))
         (when-not (= h (get-in @pe [:handles sid]))   ; idempotent on recover!
           (when (contains? (:systems @pe) sid)
             (throw (refusal ::already-registered "merge: the parent already has this system" {:sid sid})))
           (when-let [p (policy-of (:child r) sid)] (swap! policies assoc [phk sid] p))
           ;; as `register!`: the parent's engine forks read and branch at
           ;; the adopted system's version (F10); a head policy that fails
           ;; leaves it without one (`:head-errors`), the adoption stands
           (let [reg (get-in ce [:systems sid :reg])
                 [head n] (try (next-head! phk sid h reg)
                               (catch Throwable t (swap! rec update :head-errors assoc sid t) nil))]
             (engine/swap-world! pw assoc-in [::systems sid]
                                 (cond-> {:base nil :meta meta :reg reg} head (assoc :head head :head-seq n)))
             (swap! pe #(-> % (assoc-in [:systems sid] {:base nil :meta meta :reg reg}) (assoc-in [:handles sid] h)))))))

     (defn- merge-system! [rec sid opts]
       (let [r @rec
             ce @(entry (:child r))
             meta (get-in ce [:systems sid :meta])]
         (when-let [guard (:guard opts)]
           (when (false? (guard sid meta))
             (throw (refusal ::guard-refused "merge: the guard refused" {:sid sid}))))
         (if-let [ov (get-in ce [:overlays sid])]
           (let [ph (resolve-system! (:parent r) sid)
                 f (:merge (policy-of (:child r) sid))]
             (if f
               (f (assoc (policy-ctx r sid) :parent ph))
               (yp/merge-down! ov (when (:force? opts) {:force? true})))
             (swap! rec update :done conj sid)
             ;; the parent's engine forks made from now on inherit the merge.
             ;; After `:done`: the store has changed, so a failure here is
             ;; recorded (`:head-errors`), it does not reopen the fork
             (when-let [pw (entry-world (entry (:parent r)))]
               (let [preg (installed-reg (:parent r) sid ph)]
                 (try (stamp-head! pw (:parent r) sid ph true)
                      (catch Throwable t
                        (when-not (and (instance? clojure.lang.ExceptionInfo t) (released-ex? t))
                          (swap! rec update :head-errors assoc sid t)
                          ;; the recorded version is stale now: name none, so
                          ;; the parent's engine forks refuse the system
                          ;; instead of branching before the merge
                          (when preg
                            (try (engine/swap-world! pw without-head sid (swap! head-clock inc) preg)
                                 (catch Throwable _ nil)))))))))
           (do (adopt! rec sid)
               (swap! rec update :done conj sid)))
         (journal! rec :done)))

     (defn- merge-systems!
       "Plan order, from the first system not done; throws the first failure."
       [rec opts]
       (doseq [sid (:plan @rec)]
         (when-not (contains? (:done @rec) sid)
           (merge-system! rec sid opts))))

     (defn- payload [r op]
       (let [ce (some-> (entry (:child r)) deref)
             metas (fn [sids] (into {} (map (fn [sid] [sid (get-in ce [:systems sid :meta])])) sids))]
         (cond-> {:fork/id (:fork/id r) :meta (:meta r)}
           (:partition-of r) (assoc :partition-of (:partition-of r) :leaf (:leaf r))
           (= :merge op) (assoc :merged (vec (filter #(get-in ce [:systems % :base]) (:plan r)))
                                :adopted (metas (remove #(get-in ce [:systems % :base]) (:plan r))))
           (= :discard op) (assoc :dropped (metas (remove (:done r)
                                                          (filter #(or (get-in ce [:overlays %])
                                                                       (nil? (get-in ce [:systems % :base])))
                                                                  (scope r ce))))
                                  :reason (:reason r)))))

     (defn- finish!
       "Close (if the runtime is live), cleanup (now, or when the child world
        completes), the terminal status, then the hook (once)."
       [rec child opts live? st hook]
       (swap! rec assoc :phase :closing)
       (when live?
         (let [rep (close! child opts)]
           (when rep (swap! rec assoc :close-report rep))))
       (let [hook-payload (payload @rec (:operation @rec))]
         (let [t (clean-when-ready! rec)]
           (when (and t (= :discard (:operation @rec)))
             (throw (incomplete! rec t))))
         (arm-hooks! rec hook hook-payload st)
         (terminal! rec st)
         (swap! rec assoc ::committed true)
         (advance-terminal! rec false)
         (status {:record rec})))

     (defn- check-precheck!
       "The precheck's refusal as `[reason cause data]`, or nil: `:conflicts`,
        `:precheck-refused` (the callback returned false) or `:precheck` (a
        throw, its cause kept). Never throws: the caller must reopen."
       [rec opts]
       (try
         (let [r @rec
               ce @(entry (:child r))
               cs (when-not (:force? opts) (vec (mapcat #(system-conflicts r %) (branched r ce))))]
           (cond
             (seq cs)
             [:conflicts (refusal ::conflicts "merge: the fork conflicts with its parent" {:conflicts cs}) {:conflicts cs}]
             (when-let [f (:precheck opts)]
               (false? (f {:fork/id (:fork/id r) :meta (:meta r) :conflicts cs
                           :snapshot-ids (into {} (map (fn [sid]
                                                         [sid (if-let [h (get-in ce [:handles sid])]
                                                                (some-> (yp/snapshot-id h) str)
                                                                (get-in ce [:systems sid :base]))]))
                                               (scope r ce))
                           :plan (merge-plan r ce)})))
             [:precheck-refused (refusal ::precheck-refused "merge: the precheck refused" {}) {}]))
         (catch Throwable t [:precheck t {}])))

     (defn- discard-lazy-children!
       "Discards the lazily managed children of a record a merge, transfer or
        partition claimed (F10/F11): they settle by discard only."
       [rec]
       (doseq [c (filter #(:lazy? @%) (unblocking-children @rec))]
         (try (parent-ended! c :parent-settled)
              (catch Throwable _ nil))))

     (defn- run-merge! [fork opts]
       (let [rec (:record fork)
             child (:world fork)]
         (try (journal! rec :claimed)
              (catch Throwable t
                (let-go! rec {:status (prior-status @rec) :phase nil :last-error t})
                (throw t)))
         (let [live? (seal-live! child)]
           ;; 2. stop without release (F5)
           (swap! rec assoc :phase :stop)
           (when (and live? (:stop opts))
             (let [rep (try ((:stop opts)) (catch Throwable t {:status :stuck :error t}))]
               (when (stuck? rep)
                 (let [ex (refused-ex rec :stuck (:error rep) {:report rep})]
                   (let-go! rec {:status (prior-status @rec) :phase nil :stop-report rep :last-error ex})
                   (journal-quietly! rec :stuck)
                   (throw ex)))))
           ;; 3. precheck on the stopped fork
           (swap! rec assoc :phase :precheck)
           (when-let [[reason cause data] (check-precheck! rec opts)]
             (throw (reopen! rec child opts live? reason cause data)))
           ;; 4. the plan
           (try (swap! rec assoc :phase :mutating :plan (merge-plan @rec @(entry (:child @rec))))
                (journal! rec :plan)
                (catch Throwable t (throw (reopen! rec child opts live? :journal t {}))))
           ;; 5. per system, in plan order
           (try (merge-systems! rec opts)
                (catch Throwable t
                  (if (empty? (:done @rec))
                    (throw (reopen! rec child opts live? :merge t {}))
                    (throw (incomplete! rec t)))))
           ;; 6-9. close, cleanup, terminal, hook
           (finish! rec child opts live? :merged (:on-merge opts)))))

     (defn merge!
       "Merges `fork` into its immediate parent (F4/F5/F6): claim, seal and the
        caller's `:stop` (the runtime stops, the world stays), the precheck
        (per branched system its `:conflicts` policy unless `:force?`, then the
        caller's `:precheck` with a map of the fork's state), the journaled
        plan (branched systems, then child-only ones, each by `:merge-rank`
        meta then sid), per system the caller's `(guard sid meta)` and its
        merge (`:merge` policy or `yp/merge-down!` into the parent's handle;
        a child-only system is adopted), then the caller's `:close` (default:
        release and join within `:deadline-ms`), cleanup and `:merged`, and
        `(on-merge {:fork/id :meta :merged [sid] :adopted {sid meta}})` once.

        Refused (`::refused`, the record back to its state before) when the
        fork is not open to this caller (`:owner` for a transferred one), its
        parent is not live and open, it has unsettled forks, `:stop` reports
        `:stuck` (the fork stays sealed and stopped), or the precheck, a guard
        or the first system's merge refuses (the fork is unsealed and
        `:restart` called). A failure after a system landed leaves it
        `:incomplete` (`::incomplete`; `recover!` resumes). A hook failure
        keeps `:merged` with `:hook-status :failed`. Returns `status`."
       [fork opts]
       (host-only! "merge!")
       (let [rec (:record fork)]
         (if (= :merged (:status @rec))
           (status fork)
           (do (claim! rec :merge opts)
               (discard-lazy-children! rec)
               (swap! rec assoc ::resume (select-keys opts [:guard :close :on-merge :deadline-ms :force?]))
               (run-merge! fork opts)))))

     (defn- discard-children! [rec]
       (let [children (locking claim-lock
                        (doseq [child (some-> (entry (:child @rec)) deref :obligations vals)
                                :when (= :constructing (:status @child))]
                          (swap! child assoc ::parent-ended :parent-discarded))
                        (vec (unblocking-children @rec)))]
         (doseq [c children]
           (try (parent-ended! c :parent-discarded)
                (catch Throwable _ nil)))))

     (defn- run-discard! [fork opts]
       (let [rec (:record fork)
             child (:world fork)
             hook (or (:on-discard opts) (::on-discard @rec))]
         (try (journal! rec :claimed)
              (catch Throwable t
                (let-go! rec {:status (prior-status @rec) :phase nil :last-error t})
                (throw t)))
         (swap! rec assoc ::cascade-claimed (boolean (::internal opts))
                ::resume (assoc (select-keys opts [:close :deadline-ms]) :on-discard hook))
         (discard-children! rec)
         (let [live? (and child (not (or (engine/complete-mark? child) (released? child))))]
           (swap! rec assoc :phase :mutating :reason (or (::reason opts) :discarded))
           (journal-quietly! rec :plan)
           (finish! rec child opts live? :discarded hook))))

     (defn- discard-internal!
       "The layer's own discard (parent ended, cascade): no owner check, the
        default close, the hook given at fork or transfer time."
       [rec reason]
       (let [r @rec
             child (entry-world (entry (:child r)))
             opts {::internal true ::reason reason :on-discard (::on-discard r)}]
         (claim! rec :discard opts)
         (run-discard! (->Fork (:fork/id r) child rec) opts)))

     (defn discard!
       "Discards `fork` (F3): its unsettled forks first, then the close (as for
        merge), the cleanup of its branched systems (`:cleanup` policy or
        `yp/discard!`) and of its child-only ones (their `:cleanup` policy),
        `:discarded` and `(on-discard {:fork/id :meta :dropped {sid meta}
        :reason r})` once. Also from `:incomplete` (what has not merged is
        dropped). A close that misses its deadline defers the cleanup to the
        child world's completion (`:cleanup :pending`). A transferred fork is
        discarded by its `:owner` only. Returns `status`."
       [fork opts]
       (host-only! "discard!")
       (let [rec (:record fork)]
         (if (= :discarded (:status @rec))
           (status fork)
           (do (claim! rec :discard opts)
               (run-discard! fork opts)))))

     (defn- retry-claim!
       "Takes the record's retry claim for a failed hook or cleanup of a
        settled fork, under the record's serialization point (review 4): one
        retry at a time, by the owner of an owned record. Returns the record."
       [rec opts]
       (locking claim-lock
         (let [r @rec]
           (when (and (some? (:owner r)) (not= (:owner opts) (:owner r)))
             (throw (refusal ::not-owner "the fork was transferred: its owner settles it"
                             {:fork/id (:fork/id r) :owner (:owner r)})))
           (when (or (::retrying r) (::advancing r) (= :settling (:status r)))
             (throw (refusal ::settling "another settlement or retry holds the fork" {:fork/id (:fork/id r)})))
           (swap! rec assoc ::retrying true)
           r)))

     (declare recover!)

     (defn- drive-obligation! [rec]
       (let [r @rec
             fork (->Fork (:fork/id r) (entry-world (entry (:child r))) rec)]
         (try
           (case (:status r)
             :partitioned (doseq [leaf (vals (::leaf-records r)) :when (not (:acknowledged? @leaf))]
                            (drive-obligation! leaf))
             (:open :transferred) (parent-ended! rec :parent-ended)
             :incomplete (if (= :merge (:operation r))
                           (parent-ended! rec :parent-ended)
                           (when (or (nil? (:owner r)) (::cascade-claimed r))
                             (recover! fork {:owner (:owner r)})))
             (:merged :discarded) (when (or (nil? (:owner r)) (::cascade-claimed r))
                                    (recover! fork {:owner (:owner r)}))
             nil)
           ;; Progress elsewhere or a failed attempt remains visible in the
           ;; retained record. Continue with independent siblings.
           (catch Exception _ nil))))

     (defn recover!
       "Resumes `fork`'s `:incomplete` settlement in this process: a merge from
        the first system not done (then close, cleanup, hook; refused like
        `merge!` when the parent's runtime ended or its settlement is not
        open), a discard's remaining cleanup; or reruns a failed hook or
        cleanup of a settled fork, one retry at a time. Every per-system step
        is idempotent (the adapter contract). An owned (transferred) record
        needs `{:owner owner}`. Returns `status`."
       ([fork] (recover! fork nil))
       ([fork opts]
        (host-only! "recover!")
        (let [rec (:record fork)
              child (:world fork)
              r @rec]
          (if (= :incomplete (:status r))
            (let [claimed (claim! rec :recover (select-keys opts [:owner]))
                  ropts (::resume claimed)]
              (swap! rec assoc :phase :mutating)
              (if (= :merge (:operation claimed))
                (do (try (merge-systems! rec ropts)
                         (catch Throwable t (throw (incomplete! rec t))))
                    (finish! rec child ropts (not (engine/complete-mark? child)) :merged (:on-merge ropts)))
                (finish! rec child ropts false :discarded (:on-discard ropts))))
            (if (and (#{:merged :discarded} (:status r)) (not (:acknowledged? r)))
              (do (retry-claim! rec opts)
                  (try
                    (doseq [child (some-> (entry (:child r)) deref :obligations vals)]
                      (drive-obligation! child))
                    (advance-terminal! rec true)
                    (finally (swap! rec dissoc ::retrying)))
                  (status fork))
              (status fork))))))

     (defn- recovery-required? [rec]
       (let [r @rec
             dependencies (if (= :partitioned (:status r))
                            (remove #(:acknowledged? @%) (vals (::leaf-records r)))
                            (some-> (entry (:child r)) deref :obligations vals))]
         (and (not (::advancing r)) (not (::retrying r))
              (or (= :incomplete (:status r))
                  (and (::committed r) (or (= :failed (:cleanup r))
                                           (= :failed (:hook-status r))))
                  (and (seq dependencies)
                       (or (= :partitioned (:status r)) (= :pending (:cleanup r)))
                       (every? recovery-required? dependencies))))))

     (defn- remaining-ms [deadline]
       (max 0 (quot (- deadline (System/nanoTime)) 1000000)))

     (defn- bounded-drive!
       "A slow host callback can outlive its caller's deadline. Repeated joins
        share that worker until its actual return."
       [owner key deadline f]
       (let [attempt (promise)
             current (locking claim-lock
                       (or (key @owner)
                           (do (swap! owner assoc key attempt) attempt)))]
         (when (identical? current attempt)
           (let [settle! (fn [error]
                           (locking claim-lock
                             (swap! owner dissoc key)
                             (deliver attempt error)))]
             ;; on the agent pool with the caller's bindings, as `future`;
             ;; once on a fresh thread if the pool refuses. If no thread
             ;; starts and no queued copy runs, the attempt is cleared and
             ;; settled with that error; a queued copy settles it itself
             (hs/execute-surely-or! clojure.lang.Agent/soloExecutor settle!
                                    (bound-fn* #(settle! (try (f) nil (catch Throwable t t)))))))
         (when-let [error (deref current (remaining-ms deadline) nil)]
           (throw error))))

     (defn- await-progress! [e deadline records]
       (loop []
         (let [signal (locking e
                        (or (::progress @e)
                            (::progress (swap! e assoc ::progress (promise)))))
               remaining (remaining-ms deadline)
               wait? (locking claim-lock
                       (let [open (seq (remove #(:acknowledged? @%) (records)))]
                         (and open (not-every? recovery-required? open))))]
           (when (and (pos? remaining) wait? (deref signal remaining nil))
             (recur)))))

     (defn await-settlement!
       "Recover an incomplete or terminal fork and join its in-flight physical
        settlement up to deadline-ms. Returns status, including :acknowledged?
        when its stores and final hooks have finished. The owner's recovery
        rules apply as for recover!. For a partitioned fork this joins the
        leaves. Recover each failed leaf individually with its owner."
       ([fork deadline-ms] (await-settlement! fork deadline-ms nil))
       ([fork deadline-ms opts]
        (host-only! "await-settlement!")
        (let [rec (:record fork)
              r @rec
              deadline (+ (System/nanoTime) (* 1000000 (long deadline-ms)))]
          (when (and (not (:acknowledged? r)) (some? (:owner r)) (not= (:owner r) (:owner opts)))
            (throw (refusal ::not-owner "the fork was transferred: its owner recovers it"
                            {:fork/id (:fork/id r) :owner (:owner r)})))
          (when-let [e (entry (:parent r))]
            (when-not (:acknowledged? r)
              (bounded-drive! rec ::drain deadline
                              #(try (recover! fork opts)
                                    (catch clojure.lang.ExceptionInfo ex
                                      (when-not (= ::settling (:type (ex-data ex))) (throw ex)))))
              (await-progress! e deadline (fn [] [rec]))))
          (status fork))))

     (defn await-child-settlements!
       "After world completion, drive its direct children's retained settlement
        obligations and join up to deadline-ms. Nil acknowledges all children.
        Otherwise returns {fork-id status}; a later call may retry."
       [world deadline-ms]
       (host-only! "await-child-settlements!")
       (when-not (engine/complete-mark? world)
         (throw (refusal ::runtime-live "await-child-settlements!: the world is still running" {})))
       (when-let [e (entry (own-holder world))]
         (let [deadline (+ (System/nanoTime) (* 1000000 (long deadline-ms)))
               children #(vals (:obligations @e))]
           (when (seq (children))
             (bounded-drive! e ::child-drain deadline #(doseq [rec (children)] (drive-obligation! rec)))
             (await-progress! e deadline children))
           (locking claim-lock
             (not-empty (into {} (map (fn [[id rec]] [id (status {:record rec})])) (:obligations @e)))))))

     ;; ------------------------------------------------------------------------
     ;; Transfer and partition (F3; forks whose runtime ended)

     (defn transfer!
       "Moves the settlement authority of `fork`, whose runtime has ended, to
        `owner` (an opaque host value): the record becomes `:transferred`,
        and only `merge!`/`discard!`/`transfer!`/`partition!` passing
        `{:owner owner}` settle it from then on (`:owner` in `opts` names the
        current owner of an already transferred record). `:on-discard`
        replaces the hook the layer runs when it discards the fork itself, and
        `(on-settled {:fork/id :status :reason})` runs at its terminal outcome,
        whoever settles it (the parent-ended discard included). The caller
        persists the move itself (before the call, compensating in its own
        catch; the `:journal` hook sees `:transferred`). Repeating the
        transfer to the record's current owner returns at once. Refused
        unchanged when the fork is not open to this caller, its runtime is
        live, its parent's has ended, or it has unsettled forks. Returns
        `fork`."
       [fork owner {:keys [on-discard on-settled] :as opts}]
       (host-only! "transfer!")
       (when (nil? owner) (throw (refusal ::invalid-owner "transfer!: the owner cannot be nil" {})))
       (let [rec (:record fork)
             r @rec]
         (if (and (= :transferred (:status r)) (= owner (:owner r)))
           fork
           (do (claim! rec :transfer opts)
               (discard-lazy-children! rec)
               (if-not (parent-live? @rec)
                 (let [ex (refused-ex rec :parent-ended nil {})]
                   (swap! rec assoc ::parent-ended :parent-ended)
                   (let-go! rec {:status (prior-status @rec) :phase nil})
                   (throw ex))
                 (do (let-go! rec (cond-> {:status :transferred :owner owner :phase nil :operation nil}
                                    on-discard (assoc ::on-discard on-discard)
                                    on-settled (assoc ::on-settled on-settled)))
                     (journal-quietly! rec :transferred)
                     fork))))))

     (defn leaf-id
       "The id of leaf `leaf-key` of a partition of the fork `fork-id`: the same
        for every call, so a caller can name a leaf before partitioning."
       [fork-id leaf-key]
       (java.util.UUID/nameUUIDFromBytes
        (.getBytes (pr-str [::leaf fork-id leaf-key]) java.nio.charset.StandardCharsets/UTF_8)))

     (defn- leaf-forks [fork rec]
       (into {} (map (fn [[k a]] [k (->Fork (:fork/id @a) (:world fork) a)])) (::leaf-records @rec)))

     (defn partition!
       "Splits the settlement of `fork`, whose runtime has ended, into leaves:
        `leaves` is `{leaf-key #{sid ...}}` with caller-chosen keys, disjoint
        and exhaustive over the fork's systems (its scope, for a leaf). Leaf
        `k` gets the id `(leaf-id (:id fork) k)`. Each leaf is a `Fork` of the
        same child world that settles once, merging or discarding its systems
        only, with the fork's status (`:open`, or `:transferred` and its
        owner); `:on-discard` and `:on-settled` are as for `transfer!` (each
        leaf inherits the fork's when not given). The fork becomes
        `:partitioned`, settled once every leaf is. Repeating the same split
        returns the same leaves (idempotent); a different one is refused.
        Refused unchanged as `transfer!`, and for a split that overlaps, omits
        or names unknown systems. Returns `{leaf-key Fork}`."
       [fork leaves {:keys [on-discard on-settled] :as opts}]
       (host-only! "partition!")
       (let [rec (:record fork)
             r @rec]
         (when (or (not (map? leaves)) (empty? leaves) (some #(or (not (set? %)) (empty? %)) (vals leaves)))
           (throw (refusal ::invalid-partition "partition!: leaves map keys to non-empty system sets" {})))
         (if (and (= :partitioned (:status r)) (= leaves (:leaf-spec r)))
           (if (and (some? (:owner r)) (not= (:owner opts) (:owner r)))
             (throw (refusal ::not-owner "the fork was transferred: its owner settles it" {:fork/id (:fork/id r)}))
             (leaf-forks fork rec))
           (let [all (scope r (some-> (entry (:child r)) deref))
                 named (apply concat (vals leaves))]
             (when (not= (count named) (count (set named)))
               (throw (refusal ::overlapping-partition "partition!: the leaves overlap"
                               {:systems (into #{} (keep (fn [[s n]] (when (> n 1) s))) (frequencies named))})))
             (when (not= (set named) all)
               (throw (refusal ::incomplete-partition "partition!: the leaves must cover the fork's systems exactly"
                               {:unknown (remove all named) :omitted (remove (set named) all)})))
             ;; the leaves inherit the record this call claimed (its status
             ;; and owner), not the one read before the claim (review 1)
             (let [claimed (claim! rec :partition opts)
                   _ (discard-lazy-children! rec)]
               (when-not (parent-live? @rec)
                 (let [ex (refused-ex rec :parent-ended nil {})]
                   (swap! rec assoc ::parent-ended :parent-ended)
                   (let-go! rec {:status (prior-status @rec) :phase nil})
                   (throw ex)))
               (let [made (into {} (map (fn [[k sids]]
                                          [k (atom {:fork/id (leaf-id (:fork/id claimed) k) :partition-of (:fork/id claimed)
                                                    :leaf k :systems sids
                                                    :parent (:parent claimed) :child (:child claimed)
                                                    :parent-fork (:parent-fork claimed)
                                                    :parent-world-id (:parent-world-id claimed)
                                                    :child-world-id (:child-world-id claimed)
                                                    :status (:status claimed) :owner (:owner claimed) :meta (:meta claimed)
                                                    :plan nil :done #{} :cleaned #{} :children #{}
                                                    ::journal (::journal claimed)
                                                    ::on-discard (or on-discard (::on-discard claimed))
                                                    ::on-settled (or on-settled (::on-settled claimed))})]))
                                leaves)
                     ;; publishing the leaves and resolving a parent end flagged
                     ;; during the claim are one transition (review 7)
                     ended (locking claim-lock
                             (let [ended (::parent-ended @rec)]
                               (doseq [[_ a] made]
                                 (when ended (swap! a assoc ::parent-ended ended))
                                 (swap! settlements assoc (:fork/id @a) (observe-progress! a)))
                               (swap! rec #(-> % (merge {:status :partitioned :phase nil :operation nil :leaf-spec leaves
                                                         :leaves (into #{} (map (comp :fork/id deref)) (vals made))
                                                         ::leaf-records made})
                                               (dissoc ::prior)))
                               ended))]
                 (journal-quietly! rec :partitioned)
                 (doseq [[_ a] made] (journal-quietly! a :created))
                 (when ended
                   (doseq [[_ a] made] (run-later! #(discard-internal! a ended))))
                 (leaf-forks fork rec)))))))))

#?(:clj
   (defn abandon!
     "F11/F6a, daemon stop: forgets `fork` without settling it. Its unsettled
      forks are abandoned first, recursively; then the record leaves the
      registry and its parent's `:children` as `:abandoned`, is journaled once
      (`:abandoned`, locators intact), and its holder is dropped with the
      handles, overlays and policies it holds, without `:cleanup` and without
      hooks: branches and child-only stores stay for the caller's boot cleanup,
      and the parent-ended rule no longer finds the record. The child world is
      not released: call `abandon!` before closing the fork's world, since a
      fork's world ending is the parent end of its own forks, which discards
      them (F11). Allowed on an `:open`,
      `:transferred` or `:incomplete` record (a partitioned record: abandon its
      leaves); refused while settling (`::settling`) and once settled
      (`::settled`). Later `merge!`/`discard!`/`recover!` refuse it. Returns
      `status`."
     [fork]
     (host-only! "abandon!")
     (letfn [(abandon-rec! [rec]
               (doseq [c (unblocking-children @rec)] (abandon-rec! c))
               (let [hk (:child @rec)]
                 (locking claim-lock
                   (let [r @rec st (:status r) id (:fork/id r)]
                     (cond
                       (or (= :settling st)
                           (some-> (entry hk) deref :obligations seq))
                       (throw (refusal ::settling "abandon!: another settlement holds the fork"
                                       {:fork/id id :operation (:operation r)}))
                       (= :partitioned st)
                       (throw (refusal ::partitioned "abandon!: the fork is partitioned: abandon its leaves"
                                       {:fork/id id :leaves (:leaves r)}))
                       (not (contains? #{:open :transferred :incomplete} st))
                       (throw (refusal ::settled "abandon!: the fork is settled" {:fork/id id :status st})))
                     (swap! rec #(-> % (assoc :status :abandoned :phase nil) (dissoc ::prior ::hooks)))
                     (swap! settlements dissoc id)
                     (when-let [p (get @settlements (:parent-fork r))]
                       (swap! p update :children disj id))))
                 (journal-quietly! rec :abandoned)
                 (leaf-settled! rec)
                 (acknowledge! rec)
                 ;; Abandon may forget a live world, once the last leaf and
                 ;; any already-terminal child have released its holder.
                 (when-let [e (entry hk)]
                   (when (and (:acknowledged? @(:record @e)) (empty? (:obligations @e)))
                     (drop-holder! hk)))))]
       (abandon-rec! (:record fork))
       (status fork))))
