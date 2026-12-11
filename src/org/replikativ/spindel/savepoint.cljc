(ns org.replikativ.spindel.savepoint
  "Savepoint sessions (§8.2): the old session API over
   publications.

   A *savepoint* `sp` is a map
     {:savepoint/world w :savepoint/site s :savepoint/payload p
      :savepoint/address a :savepoint/seq n}
   naming one publication in one world. It is *pending* while it can be
   continued: its own publication is armed, or `w` is an instance of it that
   has not been activated yet.

     (resume! sp v)  continue sp's world with v
     (fork! sp)      sp in a new world, an instance of the publication
     (copy! sp k)    sp only in k new worlds, never in its own (S8)
     (abandon! sp)   unwind the computation suspended at sp

   A publication keeps its basis after it is resumed, so an anchor (the state
   at a site, to replay from) is the savepoint itself; `dispose!` drops it.

   Options: `open!` and `fork!` take `:handlers` and `:seed`, the
   `savepoint` effect `:id`. An unknown key is refused before anything is
   submitted; a key given as nil is omitted.

   A *session* owns the worlds it makes: their root is the session's root
   world, so they outlive the worlds they were forked from. Handlers run as
   host code after the publishing commit (H3, `off-world`), not inside the
   effect.

   Addresses: `(savepoint site payload)` in a task body publishes at
   `[frame key]` (§8.2 addresses), or at `(:id opts)` with
   `(savepoint site payload opts)`.

   A session is opaque: the `Session` type, its factories and its fields
   are not API."
  (:require [is.simm.partial-cps.async :as pcps]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.hash :as h])
  ;; the compiler JVM loads this namespace too, so the `savepoint` effect is
  ;; registered where CLJS bodies expand (a consumer's require implies it)
  #?(:cljs (:require-macros [org.replikativ.spindel.savepoint])))

(defn off-world
  "`f` as a callback that runs as host code: called inside a world (a slice
   or a callback under its gate), it runs `(f x)` later on the host executor
   (JVM: on a fresh thread if the executor refuses it, once), where it may
   call into any world (B7); otherwise at once. CPS operations of this
   layer and of `trace` deliver through it."
  [f]
  (fn [x]
    (if (engine/processing-world)
      (hs/execute-surely! (hs/executor) #(f x))
      (f x))))

(def any-site
  "Handler-table key matching every site that has no entry of its own."
  :default)

(def result-site
  "Site of the terminal event of a computation that returned; its payload is
   the result."
  :savepoint/result)

(def error-site
  "Site of the terminal event of a computation that threw; its payload is the
   error."
  :savepoint/error)

(def abandoned-site
  "Site of the terminal event of a computation that was abandoned or
   cancelled; its payload is the cancellation."
  :savepoint/abandoned)

;; ---------------------------------------------------------------------------
;; The effect: a savepoint with an address

(defn savepoint
  "`(savepoint site payload)` / `(savepoint site payload {:id address})` in a
   task body: publishes to the world's handler for `site` and evaluates to
   what it is resumed with; to `payload` itself when no handler matches,
   inside a session or not."
  [& _]
  (throw (engine/invalid-ex :outside-body "savepoint outside a body")))

(defn address
  "The address of an effect occurrence: an explicit `id`, else `[frame key]`
   from the effect's context (§8.2 addresses). Under a path (`core/with-path`)
   the path comes first: a vector id continues it, any other id or
   `[frame key]` is its last element."
  [id {:keys [frame key path]}]
  (cond (empty? path) (or id [frame key])
        (vector? id) (into path id)
        :else (conj path (or id [frame key]))))

(defn publish-op
  "The op a registered effect's handler returns to publish a savepoint at
   `address` (`core/register-effect!`): `[:savepoint site payload {:address
   address}]`. The address travels beside the payload: the publication
   carries it as `(:address pub)`, and with no matching handler the effect
   evaluates to `payload` itself."
  [site payload address]
  [:savepoint site payload {:address address}])

(engine/register-effect!
 `savepoint
 (fn [[site payload opts] ctx]
   (publish-op site payload (address (:id opts) ctx))))

;; checked before the occurrence key is allocated: a refused call does not
;; shift the default addresses of the calls after it
(engine/register-effect-check!
 `savepoint
 (fn [args]
   (when-not (<= 2 (count args) 3)
     (throw (engine/invalid-ex :effect "savepoint takes [site payload] or [site payload opts]"
                               {:op `savepoint :expected [2 3] :actual (count args)})))
   (engine/options :savepoint #{:id} (nth args 2 nil))))

;; ---------------------------------------------------------------------------
;; Savepoints over publications

(defn- sp-of [session w pub seq]
  {:savepoint/world w
   :savepoint/site (:site pub)
   :savepoint/payload (:payload pub)
   :savepoint/address (:address pub)
   :savepoint/seq seq
   ::seed (engine/get-in-world w [:savepoint/seed])
   ::pub pub
   ::session session})

(defn- instance-sp? [sp] (some? (::instance sp)))

(defn pending?
  "True while `sp` may still be resumed or abandoned: not once its run was
   cancelled (by its world's release, too). A savepoint that is no longer
   pending stays an anchor (`anchor?`) until it is disposed."
  [sp]
  (if (instance-sp? sp)
    (= :unborn @(::instance sp))
    (= :pending (engine/publication-phase (::pub sp)))))

(defn- ended?
  "Whether `sp` is a publication its run's cancellation ended (`:abandoned`:
   the world's release, a cancelled parent or scope, Rule R). Its basis
   survives as an anchor; resuming or abandoning it does nothing, copying
   it makes instances of the basis. A resumed or consumed one is not ended:
   it was spent, and spending it again throws ::not-pending."
  [sp]
  (and (not (instance-sp? sp))
       (= :abandoned (engine/publication-phase (::pub sp)))))

(defn- live-pub
  "The publication of a pending `sp`, else throws."
  [sp op]
  (when-not (pending? sp)
    (throw (ex-info (str "Cannot " (name op) " a savepoint that is not pending")
                    {:type ::not-pending :operation op :savepoint/address (:savepoint/address sp)})))
  (::pub sp))

;; ---------------------------------------------------------------------------
;; Seeds

(defn derive-seed
  "A child's seed from its parent's, the site address and the fork index, so
   reruns agree."
  [parent-seed address index]
  (h/content-hash [:savepoint/seed parent-seed address index]))

(defn seed
  "The random seed of world `w`, or nil outside a session."
  [w]
  (engine/get-in-world w [:savepoint/seed]))

;; ---------------------------------------------------------------------------
;; Sessions

;; One atom orders admissions, child release claims and close waiters. In
;; :worlds, true means the session has requested (or is about to request)
;; release, and the entry stays until the world physically completes.
;; fork-indices counts the managed instances per [world-id address seq];
;; seed-counts, separate, the `next-seed!` indices per world-id and key.
;; Opaque (§3): a deftype without lookup.
(deftype ^:no-doc Session [root task lifecycle fork-indices seed-counts waiting])
#?(:clj (doseq [v [#'->Session]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc root
  "The session's root world (`trace`)."
  [^Session s]
  (.-root s))

(declare finish-close! notify-close!)

(defn- admit!
  "Admits one operation `op` of open session `s`, else ::session-closing."
  [s op]
  (let [[before _] (swap-vals! (.-lifecycle ^Session s) #(if (= :open (:phase %)) (update % :admitted inc) %))]
    (when-not (= :open (:phase before))
      (throw (ex-info (str "Cannot " (name op) " in a closing session")
                      {:type ::session-closing :operation op})))))

(defn- leave! [s]
  (when (= :closing (:phase (swap! (.-lifecycle ^Session s) update :admitted dec)))
    (finish-close! s)))

(defn- with-admission [s op f]
  (engine/require-body!)
  (admit! s op)
  (try (f) (finally (leave! s))))

(defn- request-release! [s w]
  (let [state (.-lifecycle ^Session s)]
    (try
      (engine/on-complete w #(when (= :closing (:phase (swap! state update :worlds dissoc w)))
                               (finish-close! s)))
      (engine/release-world! w)
      nil
      (catch #?(:clj Throwable :cljs :default) e
        ;; A failed submission can still have queued the observer or the
        ;; release. Keep ownership until completion, and let a later call
        ;; retry the idempotent release and install another observer.
        (let [[before _] (swap-vals! state
                                     #(if (contains? (:worlds %) w)
                                        (-> % (assoc-in [:worlds w] false) (assoc :waiters []))
                                        %))]
          (when (contains? (:worlds before) w)
            (run! #(notify-close! % [:error e]) (:waiters before))
            [e]))))))

(defn- register-worlds! [s ws]
  (let [[before _] (swap-vals! (.-lifecycle ^Session s)
                               (fn [{:keys [phase] :as state}]
                                 (update state :worlds into (map (fn [w] [w (not= :open phase)]) ws))))]
    (when-not (= :open (:phase before))
      (run! #(request-release! s %) ws))))

(defn ^:no-doc session
  "The session owning world `w`, or nil."
  [w]
  (engine/get-in-world w [:savepoint/session]))

(defn- released? [w]
  (try (engine/get-in-world w [::probe]) false
       (catch #?(:clj Throwable :cljs :default) e
         (if (hs/condition? e :released) true (throw e)))))

(defn- unless-released
  "`(f)`, an operation on world `w` alone; a refusal because `w` was released
   meanwhile is dropped: a released world has no savepoint left to deliver
   (T21; its end is delivered by `watch-end!`). Once activated, a world's
   handlers may give it back at any time. With `w` also checked (a handler, host code, may call into
   any world), only a refusal while `w` is released is dropped."
  ([f]
   (try (f)
        (catch #?(:clj Throwable :cljs :default) e
          (when-not (hs/condition? e :released) (throw e)))))
  ([w f]
   (try (f)
        (catch #?(:clj Throwable :cljs :default) e
          (when-not (and (hs/condition? e :released) (released? w)) (throw e))))))

(defn- handlers-now
  "`w`'s handler table, or `fallback` once `w` is released (its state is
   gone with it)."
  [w fallback]
  (try (engine/get-in-world w [:savepoint/handlers])
       (catch #?(:clj Throwable :cljs :default) e
         (if (hs/condition? e :released) fallback (throw e)))))

(defn- given-back?
  "Whether the session gave `w` back itself (`release-world!`, `abandon!`,
   `close-op`): its end is nobody's business any more."
  [s w]
  (let [{:keys [phase worlds]} @(.-lifecycle ^Session s)]
    (or (not= :open phase)
        (and (not (identical? w (.-root ^Session s))) (not (false? (get worlds w)))))))

(defn- released-refusal
  "The ::released refusal `e` carries, itself or as one of its causes (a
   handler may wrap what it caught), or nil. The walk stops at the first
   object it already visited: a handler's causes may form a cycle."
  [e]
  (loop [x e seen []]
    (cond
      (or (nil? x) (some #(identical? x %) seen)) nil
      (hs/condition? x :released) x
      :else (recur (ex-cause x) (conj seen x)))))

(defn- dispatch-terminal!
  "Delivers the end of `w`'s computation to its handler for `site`. A world
   released before its end was delivered (T21: host waits receive
   ::released) ends with the handlers it had when its end was watched,
   unless the session gave it back itself.

   A result or error handler refused because `w` was released meanwhile
   (it read the world after its owner gave it back) has not received the
   end: the end is delivered abandoned, with that refusal, so a release
   reaches the handlers however close to the end it lands. This holds for
   handlers that read `w` before any irreversible effect (the handlers of
   `trace` do): one refused after such an effect gets the abandoned end as
   well. A ::released refusal is recognised also as the cause of what the
   handler threw; while `w` is released, a refusal from another released
   world the handler read is taken for `w`'s. A handler refused because
   `w` was released after the session gave it back (`release-world!`,
   `abandon!`, `close-op`) is dropped silently, as an end that finds `w` given
   back and released before its handler runs: that end is nobody's
   business any more. Any other throw of a handler is reported, not
   raised: it would reach the host thread delivering."
  [s w hs0 site payload]
  (when-not (and (released? w) (given-back? s w))
    (let [hs (handlers-now w hs0)
          deliver! (fn [site payload]
                     (when-let [h (get hs site)]
                       (h {:savepoint/site site :savepoint/payload payload :savepoint/world w :savepoint/terminal? true})))]
      (try (deliver! site payload)
           (catch #?(:clj Throwable :cljs :default) e
             (let [refusal (released-refusal e)]
               (cond
                 (and refusal (released? w) (given-back? s w)) nil
                 (and refusal (not= abandoned-site site) (released? w))
                 (try (deliver! abandoned-site refusal)
                      (catch #?(:clj Throwable :cljs :default) e2
                        (when-not (and (released-refusal e2) (given-back? s w))
                          (engine/report! (str "savepoint " abandoned-site " handler") e2))))
                 :else (engine/report! (str "savepoint " site " handler") e))))))))

(defn- complete-now
  "Runs `(f)`, a completion delivered synchronously at a site that returns
   nothing to its caller (`start!`, `resume!`, or a close observer): its
   continuation runs in a trampoline of its own. A CPS operation that
   completes on the calling thread must return what its continuation
   returned or run it to its end."
  [f]
  (binding [pcps/*in-trampoline* false]
    (pcps/invoke-continuation f)))

(defn- watch-end!
  "Delivers the terminal event of the session's task as `w` sees it, once,
   as host code (`off-world`). `hs0` is `w`'s handler table while it was
   alive. A world released before it ends, or before its end is watched,
   ends abandoned with ::released (an instance released while unborn too:
   the engine refuses its observe, or the task's handle in `w`, with
   ::released, T21 and §3.1)."
  [s task w hs0]
  (let [done (atom false)
        f (off-world (fn [[v err?]]
                       (when (compare-and-set! done false true)
                         (dispatch-terminal! s w hs0
                                             (cond (not err?) result-site
                                                   (or (hs/condition? v :cancelled) (hs/condition? v :released)) abandoned-site
                                                   :else error-site)
                                             v))))]
    (try (engine/observe! (engine/in-world w task) (fn [v err?] (f [v err?])))
         (catch #?(:clj Throwable :cljs :default) e
           (if (hs/condition? e :released) (complete-now #(f [e true])) (throw e))))))

(defn ^:no-doc handler-for
  "The handler selected for a site in this world."
  [w site]
  (let [hs (engine/get-in-world w [:savepoint/handlers])]
    (or (get hs site) (get hs :default))))

(defn- publication-handler
  "The engine handler of world `w`: wraps the publication into a savepoint
   and calls the user's handler for its site as host code (`off-world`): a
   handler may fork, copy and resume, and read or write any world, while
   the run waits at its savepoint."
  [s]
  (fn [pub]
    (let [w (:world pub)
          site (:site pub)
          h (handler-for w site)
          seq (:savepoint/seq (engine/update-in-world! w [:savepoint/seq] (fnil inc 0)))]
      (if h
        ((off-world (fn [sp] (unless-released w #(h sp)))) (sp-of s w pub seq))
        ;; Law 1: no handler, no savepoint: continue with the payload
        (engine/resume! pub (:payload pub))))))

(defn- merge-handlers [cur table]
  (reduce-kv (fn [m site f] (if f (assoc m site f) (dissoc m site))) (or cur {}) table))

(defn install-handlers!
  "Merges `table` ({site (fn [sp])}) into `w`'s handlers; a nil handler
   removes its entry. Forks inherit them. A result or error handler reads
   its world before any irreversible effect: refused by a release of the
   world (::released), it has not received the end, which the abandoned
   handler then receives (`dispatch-terminal!`)."
  [w table]
  (engine/update-in-world! w [:savepoint/handlers] merge-handlers table)
  w)

(defn handled?
  "Whether `w` has a handler for `site`, its own or `:default`."
  [w site]
  (some? (handler-for w site)))

(defn open!
  "Opens a session rooted at `w`. Options: `:handlers` {site handler}
   (see `install-handlers!` for what a terminal handler may assume),
   `:seed` (default: a random uuid). The caller must close it (`close-op`)."
  ([w] (open! w nil))
  ([w opts]
   (let [{:keys [handlers seed]} (engine/options :open! #{:handlers :seed} opts)]
     (engine/host-call!
      w
      (fn []
        (when (session w)
          (throw (ex-info "World already belongs to a savepoint session" {:type ::session-exists :operation :open!})))
        (let [s (->Session w (atom nil)
                           (atom {:phase :open :admitted 0 :worlds {} :waiters []})
                           (atom {}) (atom {}) (atom []))]
          (engine/assoc-in-world! w [:savepoint/session] s)
          (engine/assoc-in-world! w [:savepoint/seed] (or seed (random-uuid)))
          (install-handlers! w (or handlers {}))
        ;; every site reaches the session's dispatcher; Law 1 inside it
          (engine/install-handlers! w {:default (publication-handler s)})
          s))))))

(defn start!
  "Runs `(f)` (which creates a task) in the session's root world. Its
   savepoints reach the handlers; its end reaches a terminal site, in every
   world that continues it. Returns the task handle."
  [s f]
  (with-admission
    s :start
    (fn []
      (when-not (engine/claim-body-state! (.-task ^Session s) nil ::starting)
        (throw (ex-info "A savepoint session runs one computation" {:type ::already-started :operation :start!})))
      (let [root (.-root ^Session s)
            hs (handlers-now root nil)
            t (engine/with-world root (f))]
        (reset! (.-task ^Session s) t)
        ;; With the root released meanwhile, this delivers its end at once and
        ;; the driver's continuation runs here (`complete-now`), before the
        ;; waiting worlds below are drained. Harmless: the task is known from
        ;; the line above, so a fork the continuation resumes watches its own
        ;; end directly (`watch-world-end!`), and a fork resumed while the task
        ;; was being created is in `:waiting` and is watched below.
        (watch-end! s t root hs)
        ;; worlds that started continuing it while it was being created
        (doseq [[w hs] (first (reset-vals! (.-waiting ^Session s) nil))] (watch-end! s t w hs))
        t))))

(defn- watch-world-end!
  "Observes the end of the session's computation in `w`, now if its task is
   known, else once `start!` knows it (a handler may resume a fork while the
   task is still being created)."
  [s w hs]
  (let [t @(.-task ^Session s)]
    (if (engine/handle? t)
      (watch-end! s t w hs)
      (let [[old _] (swap-vals! (.-waiting ^Session s) #(when % (conj % [w hs])))]
        (when (nil? old) (watch-end! s @(.-task ^Session s) w hs))))))

(defn- instance-state
  "The initial state of an instance: its `seed` and `handlers` merged over
   the inherited ones. The handler table it makes is kept in `made` (a
   volatile), for the end of an instance released before it is resumed.
   That write is its one side effect: `instantiate` and `consume!` document
   an `init-state` as pure because it runs while the instance is private
   (under the committing gate for `consume!`) and must not reach the
   engine; a write to a volatile of the caller's reaches nothing else."
  [seed handlers made]
  (fn [state]
    (let [state (cond-> (assoc-in state [:savepoint/seed] seed)
                  handlers (update :savepoint/handlers merge-handlers handlers))]
      (vreset! made (:savepoint/handlers state))
      state)))

(defn- fork-index-collector
  "The collection action of a world's fork count at key `k`, built in its own
   function: it holds the counts and the key, never the world (a closure
   nested in a call would share its context, on V8 with the world). The key
   carries the savepoint's address, which may be a user's object whose
   equality a dissociation can call: off the collector (H2)."
  [fi k]
  (fn [] (hs/off-collector! #(swap! fi dissoc k))))

(defn- next-instance-seed!
  "The seed of the next instance of `sp`: derived from `sp`'s seed, its
   address and how many instances of it the session made before. Keyed by
   the world's id (unique in the session's family), not the world: the
   session's count must not keep a given-back world alive. The count goes
   when the world is collected: every savepoint with its key holds the
   world (`:savepoint/world`), and only the live world can make another
   one (its publication, or its instance savepoint), so no seed repeats.
   The publication would not do: a world's own publication and the
   savepoint it was made as an instance of share a key when they share an
   address (an explicit id) and a seq, and hold different publications."
  [s sp]
  (engine/require-body!)
  (let [w (:savepoint/world sp)
        fi (.-fork-indices ^Session s)
        k [(engine/world-id w) (:savepoint/address sp) (:savepoint/seq sp)]
        [before after] (swap-vals! fi update k (fnil inc 0))]
    (when-not (contains? before k) (hs/on-collect! w (fork-index-collector fi k)))
    (derive-seed (::seed sp) (:savepoint/address sp) (dec (get after k)))))

;; ---------------------------------------------------------------------------
;; Keyed seeds (`next-seed!`)

(defn- seed-key-ex []
  (engine/invalid-ex :seed-key (str "next-seed!: a key is keywords, symbols, strings, booleans, nil and "
                                    "immutable numbers in Clojure's vectors, lists, maps and sets")))

#?(:clj
   (defn- exact-biginteger? [x]
     (identical? java.math.BigInteger (class x))))

#?(:clj
   (defn- inert-number
     "A known immutable number by its exact class, rebuilt canonical, else
      refused: a subclass, also one inside a BigInt, Ratio or BigDecimal,
      could capture a world; NaN has no stable identity as a count's key."
     [x]
     (let [c (class x)]
       (cond
         (identical? Long c) x
         ;; NaN equals nothing, not even itself: no stable count
         (or (identical? Double c) (identical? Float c))
         (if (Double/isNaN (double x)) (throw (seed-key-ex)) (double x))
         (or (identical? Integer c) (identical? Short c) (identical? Byte c)) (long x)
         ;; a BigInt within the long range has no backing integer
         (identical? clojure.lang.BigInt c)
         (let [b (.-bipart ^clojure.lang.BigInt x)]
           (if (or (nil? b) (exact-biginteger? b)) x (throw (seed-key-ex))))
         (identical? java.math.BigInteger c) (bigint x)
         (identical? java.math.BigDecimal c)
         (if (exact-biginteger? (.unscaledValue ^java.math.BigDecimal x)) x (throw (seed-key-ex)))
         (identical? clojure.lang.Ratio c)
         (if (and (exact-biginteger? (.-numerator ^clojure.lang.Ratio x))
                  (exact-biginteger? (.-denominator ^clojure.lang.Ratio x)))
           x
           (throw (seed-key-ex)))
         :else (throw (seed-key-ex))))))

(defn- inert-named
  "Keyword or symbol `k` rebuilt by `f` from its namespace and name, which
   must be primitive strings (nil namespace allowed): on CLJS `(symbol nil
   w)` keeps any object as its name."
  [k f]
  (let [ns (namespace k) n (name k)]
    (if (and (string? n) (or (nil? ns) (string? ns)))
      (f ns n)
      (throw (seed-key-ex)))))

(defn- inert-key
  "`k` rebuilt as inert data: fresh collections and symbols, no metadata at
   any level, numbers canonical by exact class; else ::invalid :seed-key.
   Only Clojure's own collection types: a record, a sorted or custom
   collection could hold or reach a world."
  [k]
  ;; the class, not `type`: a key's :type metadata must not decide
  (let [c #?(:clj (class k) :cljs (type k))]
    (cond
      (nil? k) nil
      ;; exact types: on CLJS a subclass of Keyword or Symbol passes
      ;; keyword?/symbol? and could carry a world; strings and booleans
      ;; are primitives there (typeof)
      (identical? c #?(:clj clojure.lang.Keyword :cljs Keyword)) (inert-named k keyword)
      (identical? c #?(:clj clojure.lang.Symbol :cljs Symbol)) (inert-named k symbol)
      (or (string? k) (boolean? k)) k
      #?@(:clj [(instance? Number k) (inert-number k)]
          :cljs [(number? k) (if (js/isNaN k) (throw (seed-key-ex)) k)])
      (or (identical? c #?(:clj clojure.lang.PersistentVector :cljs PersistentVector))
          (identical? c #?(:clj clojure.lang.MapEntry :cljs MapEntry)))
      (into [] (map inert-key) k)
      (or (identical? c #?(:clj clojure.lang.PersistentList :cljs List))
          (identical? c #?(:clj clojure.lang.PersistentList$EmptyList :cljs EmptyList)))
      (apply list (map inert-key k))
      (or (identical? c #?(:clj clojure.lang.PersistentArrayMap :cljs PersistentArrayMap))
          (identical? c #?(:clj clojure.lang.PersistentHashMap :cljs PersistentHashMap)))
      (into {} (map (fn [[a b]] [(inert-key a) (inert-key b)])) k)
      (identical? c #?(:clj clojure.lang.PersistentHashSet :cljs PersistentHashSet))
      (into #{} (map inert-key) k)
      :else (throw (seed-key-ex)))))

(defn- seed-counts-collector
  "The collection action of world `id`'s seed counts: it holds the counts
   and the id only (a closure nested in a call would share its context, on
   V8 with the world)."
  [counts id]
  (fn [] (swap! counts dissoc id)))

(defn next-seed!
  "A seed for the next use of `key` in world `w` of session `s`:
   `(derive-seed (seed w) key n)`, `n` = 0, 1, 2, ... counted per world and
   key, or nil, consuming no index, while `w` has no seed. `w` must belong
   to the session's family (::invalid :lineage, checked first); the session
   must not be closing (::session-closing). The seed is a synchronous read
   of `w` (`get-in-world`): not under another world's gate, not from a
   finalizer.

   `key` is keywords, symbols, strings, booleans, nil and immutable numbers
   (by exact class, NaN excluded) nested in Clojure's vectors, lists, maps
   and sets, else ::invalid :seed-key. Refusals come in that order:
   lineage, the session's phase, the read's admission, the key. It is rebuilt without metadata before it is
   hashed or stored, and integers of other widths count as the long (and a
   float as the double) of their value. The counts are kept apart from the
   session's own instance seeds and dropped when `w` is collected; they
   retain neither `w` nor anything the key carried."
  [s w key]
  ;; §3 order: lineage, the session's phase, the synchronous read's
  ;; admission (finalizer and body, then B7 in `seed`), the key
  (engine/require-lineage! :next-seed (.-root ^Session s) w)
  (admit! s :next-seed)
  (try
    (engine/require-body!)
    (let [base (seed w)
          k (inert-key key)]
      (when base
        (let [id (engine/world-id w)
              counts (.-seed-counts ^Session s)
              [before after] (swap-vals! counts update-in [id k] (fnil inc 0))]
          (when-not (contains? before id) (hs/on-collect! w (seed-counts-collector counts id)))
          (derive-seed base k (dec (get-in after [id k]))))))
    (finally (leave! s))))

(defn- instance-sp
  "`sp` as its instance `w` sees it: forking it again derives from `w`'s
   seed, so a chain of forks never repeats a seed. Keeps `w`'s handler
   table as made (`instance-state`), for the end of an instance released
   before it is resumed (its state is gone with it)."
  [sp w seed made]
  (assoc sp :savepoint/world w ::seed seed ::instance (atom :unborn)
         ::handlers @made))

(defn anchor?
  "Whether `sp` can still be forked: its publication keeps its basis (it was
   not disposed), whether or not it was resumed."
  [sp]
  (some? (engine/publication-basis (::pub sp))))

(defn fork-world!
  "Forks a world's current state, with the session's root as the new
   world's owner. Use this for a settled computation whose world is still
   live, without replaying a savepoint. Close joins the resulting world."
  [s w]
  (with-admission
    s :fork-world
    (fn []
      (let [child (engine/fork! w {:owner (.-root ^Session s)})]
        (register-worlds! s [child])
        child))))

(defn ^:no-doc live-world-count
  "The number of worlds the session has made and has yet to give back.
   The root and children being released are excluded."
  [s]
  (count (remove val (:worlds @(.-lifecycle ^Session s)))))

(defn fork!
  "`sp` in a new world that starts as `sp`'s world was at the site: an
   instance of its publication, owned by the session's root. Options:
   `:handlers` merged over the inherited ones, `:seed` the child's seed.
   `sp` need not be pending: a resumed savepoint is an anchor until it is
   disposed (S9). Returns the child savepoint, pending."
  ([sp] (fork! sp nil))
  ([sp opts]
   (let [{:keys [handlers] child-seed :seed} (engine/options :fork! #{:handlers :seed} opts)
         s (::session sp)]
     (with-admission
       s :fork
       (fn []
         (let [pub (if (anchor? sp)
                     (::pub sp)
                     (throw (ex-info "Cannot fork a disposed savepoint"
                                     {:type ::not-pending :operation :fork :savepoint/address (:savepoint/address sp)})))
               seed (or child-seed (next-instance-seed! s sp))
               made (volatile! nil)
               w (engine/instantiate pub {:owner (.-root ^Session s) :init-state (instance-state seed handlers made)})]
           (register-worlds! s [w])
           (instance-sp sp w seed made)))))))

(defn copy!
  "`k` copies of the pending `sp`, consuming it (S8): its computation
   continues only in the copies. Returns their savepoints, in order. A
   publication its run's cancellation ended is copied too: the copies are
   instances of its surviving basis (S3)."
  [sp k]
  (let [s (::session sp)]
    (with-admission
      s :copy
      (fn []
        ;; a publication its run's cancellation ended: k instances of its basis
        (let [pub (if (ended? sp) (::pub sp) (live-pub sp :copy))
              _ (when (instance-sp? sp)
                  (throw (ex-info "Cannot copy an unactivated fork: fork it instead" {:type ::not-pending :operation :copy})))
              seeds (vec (repeatedly k #(next-instance-seed! s sp)))
              made (vec (repeatedly k #(volatile! nil)))
              ws (engine/consume! pub k {:owner (.-root ^Session s) :init-of (fn [i] (instance-state (nth seeds i) nil (nth made i)))})]
          (register-worlds! s ws)
          (mapv #(instance-sp sp %1 %2 %3) ws seeds made))))))

(declare resume-pending)

(defn resume!
  "Continues the computation suspended at `sp`, in `sp`'s world, with `v`.
   Consumes `sp`. Does nothing for a publication its run's cancellation
   ended (a release, a cancelled parent or scope): a handler racing the
   cancellation does not throw, and the run reports its own end."
  [sp v]
  (if (ended? sp)
    nil
    (with-admission (::session sp) :resume #(resume-pending sp v))))

(defn- resume-pending [sp v]
  (let [s (::session sp)
        pub (live-pub sp :resume)]
    (if (instance-sp? sp)
      (when (engine/claim-body-state! (::instance sp) :unborn :born)
        (let [w (:savepoint/world sp)
              hs (handlers-now w (::handlers sp))]
          ;; observable once born (an unborn world takes only writes): a
          ;; host item after the activation, which may still be queued
          ;; behind other items of `w` when its gate is busy. A world
          ;; released before (refusing the activation) or meanwhile still
          ;; ends (abandoned, ::released).
          (try (engine/activate! w v)
               (engine/host! w (fn [] (watch-world-end! s w hs)))
               (catch #?(:clj Throwable :cljs :default) e
                 (if (hs/condition? e :released) (watch-world-end! s w hs) (throw e))))))
      (engine/resume! pub v))
    nil))

(declare release-world!)

(defn abandon!
  "Unwinds the computation suspended at `sp` (S7); an unactivated fork is
   discarded without running anything: the session gives its world back.
   Consumes `sp`. Does nothing for a publication its run's cancellation
   ended already."
  [sp]
  (when-not (ended? sp)
    (let [pub (live-pub sp :abandon)]
      (if (instance-sp? sp)
        (when (compare-and-set! (::instance sp) :unborn :abandoned)
          (release-world! (::session sp) (:savepoint/world sp)))
        (engine/abandon! pub))))
  nil)

(defn dispose!
  "Drops the anchor `sp` (S9): its publication's basis is freed once no
   other reference holds it; a pending one is abandoned first. An
   unactivated fork used as an anchor is discarded (S7); the publication it
   instantiates stays, other anchors may share it."
  [sp]
  (if (instance-sp? sp)
    (when (pending? sp) (abandon! sp))
    (engine/dispose! (::pub sp))))

(defn ^:no-doc spend-key
  "An identity for what is spent continuing from `sp`: per world and
   publication occurrence."
  [sp]
  [(:savepoint/world sp) (:savepoint/address sp) (:savepoint/seq sp)])

(defn release-world!
  "Gives back a world the session made. Any other world, the session's
   root among them, is its owner's: releasing the root would release every
   instance it owns (F2), the session's other runs."
  [s w]
  (let [[before _] (swap-vals! (.-lifecycle ^Session s)
                               (fn [state]
                                 (if (false? (get-in state [:worlds w]))
                                   (assoc-in state [:worlds w] true)
                                   state)))]
    (when (false? (get-in before [:worlds w]))
      (let [in-world? (some? (engine/processing-world))]
        ((off-world (fn [_]
                      (when-let [[error] (request-release! s w)]
                        (if in-world?
                          (engine/report! "savepoint world release" error)
                          (throw error)))))
         nil))))
  nil)

(defn- notify-close! [[resolve reject] [tag error]]
  ((off-world
    (fn [_]
      (try (complete-now #(if (= :ok tag) (resolve nil) (reject error)))
           (catch #?(:clj Throwable :cljs :default) e
             (engine/report! "savepoint close continuation" e)))))
   nil))

(defn- finish-close! [s]
  (let [state (.-lifecycle ^Session s)
        [before after] (swap-vals! state
                                   (fn [{:keys [phase admitted worlds] :as current}]
                                     (if (and (= :closing phase) (zero? admitted) (empty? worlds))
                                       (assoc current :phase :detaching)
                                       current)))]
    (when (and (= :closing (:phase before)) (= :detaching (:phase after)))
      (let [root (.-root ^Session s)
            finish (off-world
                    (fn [outcome]
                      (let [[before _] (swap-vals! state #(if (= :detaching (:phase %))
                                                            {:phase :closed :outcome outcome :worlds {}}
                                                            %))]
                        (run! #(notify-close! % outcome) (:waiters before)))))
            detach (fn []
                     (let [outcome
                           (try
                             (when-not (engine/released? root)
                               (engine/update-in-world! root [:savepoint/session]
                                                        (fn [cur] (when-not (identical? cur s) cur))))
                             [:ok nil]
                             (catch #?(:clj Throwable :cljs :default) e [:error e]))]
                       (finish outcome)))]
        ;; The metadata update has to run under the root gate. Enqueue it
        ;; without waiting for a busy gate, and deliver outside that gate.
        ((off-world
          (fn [_]
            (try
              (engine/host! root detach)
              (catch #?(:clj Throwable :cljs :default) e
                (finish (if (hs/condition? e :released) [:ok nil] [:error e]))))))
         nil)))))

(defn close-op
  "Returns a CPS operation `(fn [resolve reject])` that closes the session.
   Once invoked, it refuses new work. All callers resolve after every
   child world the session made has physically completed, including
   children already being released. A failed child release submission
   rejects the waiting callers and can be retried by invoking a new
   `close-op`. Constructing the operation has no effect.
   The root belongs to the caller."
  [s]
  (fn [resolve reject]
    (let [waiter [resolve reject]
          [before _] (swap-vals! (.-lifecycle ^Session s)
                                 (fn [{:keys [phase] :as state}]
                                   (if (#{:open :closing} phase)
                                     (-> state
                                         (assoc :phase :closing)
                                         (update :worlds update-vals (constantly true))
                                         (update :waiters conj waiter))
                                     (cond-> state (= :detaching phase) (update :waiters conj waiter)))))]
      (case (:phase before)
        :closed (notify-close! waiter (:outcome before))
        :detaching nil
        ;; Closing admission is synchronous, including in a finalizer.
        ;; Observing child completion belongs to the host domain.
        ((off-world
          (fn [_]
            (doseq [[w releasing?] (:worlds before) :when (not releasing?)]
              (request-release! s w))
            (finish-close! s)))
         nil)))))
