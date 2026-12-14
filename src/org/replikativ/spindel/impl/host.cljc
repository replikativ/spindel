(ns ^:no-doc org.replikativ.spindel.impl.host
  "Internal platform layer: the host structures the runtime needs (maps,
   queues, locks, flags, timers, executors), with one JVM and one JS
   implementation each. JS is single-threaded, so the gate is a flag and the
   drainer is a macrotask. Embedders use `org.replikativ.spindel.host`.")

;; ---------------------------------------------------------------------------
;; Maps: identity maps (rows as keys) and value maps (ints, values)

(defn ^:no-doc imap [] #?(:clj (java.util.IdentityHashMap.) :cljs (js/Map.)))
(defn ^:no-doc weak-key-map [] #?(:clj (java.util.WeakHashMap.) :cljs (js/WeakMap.)))
(defn ^:no-doc vmap [] #?(:clj (java.util.HashMap.) :cljs (js/Map.)))
(defn ^:no-doc lmap "Insertion-ordered." [] #?(:clj (java.util.LinkedHashMap.) :cljs (js/Map.)))

(defn ^:no-doc mget [m k] #?(:clj (.get ^java.util.Map m k) :cljs (.get m k)))
(defn ^:no-doc mput! [m k v] #?(:clj (.put ^java.util.Map m k v) :cljs (.set m k v)) nil)
(defn ^:no-doc mdel! [m k] #?(:clj (.remove ^java.util.Map m k) :cljs (.delete m k)) nil)
(defn ^:no-doc msize [m] #?(:clj (.size ^java.util.Map m) :cljs (.-size m)))
(defn ^:no-doc mclear! [m] #?(:clj (.clear ^java.util.Map m) :cljs (.clear m)) nil)
(defn ^:no-doc mkeys [m] #?(:clj (vec (.keySet ^java.util.Map m)) :cljs (vec (es6-iterator-seq (.keys m)))))
(defn ^:no-doc mvals [m] #?(:clj (vec (.values ^java.util.Map m)) :cljs (vec (es6-iterator-seq (.values m)))))
(defn ^:no-doc mentries [m]
  #?(:clj (mapv (fn [^java.util.Map$Entry e] [(.getKey e) (.getValue e)]) (.entrySet ^java.util.Map m))
     :cljs (mapv vec (es6-iterator-seq (.entries m)))))

;; A weak identity map: keys are held weakly and compared by identity, so a
;; lookup never calls a key's own hashCode or equals (user code). JVM: the
;; key is wrapped in a weak reference carrying the identity hash, in a
;; ConcurrentHashMap (worlds of a family intern concurrently); collected
;; keys are purged on the next access. A lookup probes with a strong key
;; (`IdProbe`) that matches the stored `WeakId` of the same referent.
;; JS: a WeakMap is one (single-threaded).
#?(:clj
   (deftype ^:no-doc WeakId [^java.lang.ref.WeakReference ref ^int h]
     Object
     (hashCode [_] h)
     (equals [this o]
       (or (identical? this o)
           (and (instance? WeakId o)
                (let [x (.get ref)]
                  (and (some? x) (identical? x (.get ^java.lang.ref.WeakReference (.-ref ^WeakId o))))))))))
#?(:clj (doseq [v [#'->WeakId]] (alter-meta! v assoc :no-doc true)))

#?(:clj
   (deftype ^:no-doc IdProbe [x ^int h]
     Object
     (hashCode [_] h)
     (equals [_ o] (and (instance? WeakId o) (identical? x (.get ^java.lang.ref.WeakReference (.-ref ^WeakId o)))))))
#?(:clj (doseq [v [#'->IdProbe]] (alter-meta! v assoc :no-doc true)))

#?(:clj (deftype ^:no-doc WeakIdMap [^java.util.concurrent.ConcurrentHashMap m
                                     ^java.util.concurrent.ConcurrentHashMap refs
                                     ^java.lang.ref.ReferenceQueue q]))
#?(:clj (doseq [v [#'->WeakIdMap]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc weak-id-map []
  #?(:clj (WeakIdMap. (java.util.concurrent.ConcurrentHashMap.) (java.util.concurrent.ConcurrentHashMap.)
                      (java.lang.ref.ReferenceQueue.))
     :cljs (js/WeakMap.)))

#?(:clj
   (defn- wid-purge! [^WeakIdMap wm]
     (loop []
       (when-let [r (.poll ^java.lang.ref.ReferenceQueue (.-q wm))]
         (when-let [k (.remove ^java.util.concurrent.ConcurrentHashMap (.-refs wm) r)]
           (.remove ^java.util.concurrent.ConcurrentHashMap (.-m wm) k))
         (recur)))))

(defn- wid-lookup [wm x]
  #?(:clj (let [^WeakIdMap wm wm]
            (wid-purge! wm)
            (.get ^java.util.concurrent.ConcurrentHashMap (.-m wm) (IdProbe. x (System/identityHashCode x))))
     :cljs (.get wm x)))

(defn ^:no-doc wid-get
  "The value for the object `x` (not nil) in weak identity map `wm`."
  [wm x]
  (wid-lookup wm x))

#?(:clj
   (defn- wid-key [^WeakIdMap wm x]
     (let [r (java.lang.ref.WeakReference. x (.-q wm))]
       (WeakId. r (System/identityHashCode x)))))

(defn ^:no-doc wid-put! [wm x v]
  #?(:clj (let [^WeakIdMap wm wm
                ^WeakId k (wid-key wm x)]
            (wid-purge! wm)
            (.put ^java.util.concurrent.ConcurrentHashMap (.-refs wm) (.-ref k) k)
            (.put ^java.util.concurrent.ConcurrentHashMap (.-m wm) k v))
     :cljs (.set wm x v))
  nil)

(defn ^:no-doc wid-intern!
  "The value for `x` in `wm`, made by `(make)` and stored when `x` has none:
   one atomic step, so concurrent first lookups of `x` agree (JVM)."
  [wm x make]
  #?(:clj (let [^WeakIdMap wm wm
                ^WeakId k (wid-key wm x)]
            (wid-purge! wm)
            (.computeIfAbsent ^java.util.concurrent.ConcurrentHashMap (.-m wm) k
                              (reify java.util.function.Function
                                (apply [_ k]
                                  (.put ^java.util.concurrent.ConcurrentHashMap (.-refs wm) (.-ref ^WeakId k) k)
                                  (make)))))
     :cljs (let [v (.get wm x)]
             (if (some? v) v (let [v (make)] (.set wm x v) v)))))

;; Provenance of engine-made objects (§11.4): every condition the engine
;; makes is registered here, kind by object, when it is made (:cancelled
;; :closed :released :sealed :forked :unborn :invalid :frozen
;; :unsafe-transducer, and :lexical for the cleanup-failure wrapper).
;; Recognition is a lookup by identity, so no method of the object runs and
;; no user object (of any class, implementing any interface, carrying any
;; data) is mistaken for one.
(defonce ^:private engine-made (weak-id-map))

(defn ^:no-doc engine-made!
  "Registers `x`, made by the engine, as kind `k`; returns `x`."
  [x k]
  (wid-put! engine-made x k)
  x)

(defn ^:no-doc engine-kind
  "The kind `x` was registered with by `engine-made!`, else nil."
  [x]
  (when (some? x) (wid-lookup engine-made x)))

(defn ^:no-doc condition?
  "Whether `x` is an engine condition of kind `kind`: registered so by
   `engine-made!`. Reads no data of `x`."
  [x kind]
  ;; `=`: CLJS keywords are not interned objects; no kind is no condition
  (and (some? kind) (= kind (engine-kind x))))

;; ---------------------------------------------------------------------------
;; Lists (ArrayList / array): the operations rows.cljc's macros do not cover

(defn ^:no-doc index-of [l x] #?(:clj (.indexOf ^java.util.ArrayList l x) :cljs (.indexOf l x)))
(defn ^:no-doc last-index-of [l x] #?(:clj (.lastIndexOf ^java.util.ArrayList l x) :cljs (.lastIndexOf l x)))
(defn ^:no-doc remove-at! [l i] #?(:clj (.remove ^java.util.ArrayList l (int i)) :cljs (.splice l i 1)) nil)
(defn ^:no-doc remove-first! [l] #?(:clj (.remove ^java.util.ArrayList l (int 0)) :cljs (.shift l)))
(defn ^:no-doc take-first!
  "Removes the first `k` elements of `l`, returning them in a new list."
  [l k]
  #?(:clj (let [s (.subList ^java.util.ArrayList l 0 (int k)) r (java.util.ArrayList. s)] (.clear s) r)
     :cljs (.splice l 0 k)))
(defn ^:no-doc put-first!
  "Puts the elements of `from` from index `i` on back at the front of `l`,
   in order, ahead of what `l` holds."
  [l from i]
  #?(:clj (.addAll ^java.util.ArrayList l 0 (.subList ^java.util.ArrayList from (int i) (.size ^java.util.ArrayList from)))
     :cljs (let [tail (.splice l 0 (.-length l))]
             (loop [j i] (when (< j (.-length from)) (.push l (aget from j)) (recur (inc j))))
             (dotimes [j (.-length tail)] (.push l (aget tail j)))))
  nil)
(defn ^:no-doc remove-value! [l x]
  (let [i (index-of l x)] (when-not (neg? i) (remove-at! l i) true)))

;; ---------------------------------------------------------------------------
;; FIFO deques (mailbox queues, waiters) and the ingress queue (H1)

(defn ^:no-doc deque [] #?(:clj (java.util.ArrayDeque.) :cljs (array)))
(defn ^:no-doc dq-push! [q x] #?(:clj (.addLast ^java.util.ArrayDeque q x) :cljs (.push q x)) nil)
(defn ^:no-doc dq-poll! [q] #?(:clj (.pollFirst ^java.util.ArrayDeque q) :cljs (.shift q)))
(defn ^:no-doc dq-count [q] #?(:clj (.size ^java.util.ArrayDeque q) :cljs (.-length q)))
(defn ^:no-doc dq-empty? [q] #?(:clj (.isEmpty ^java.util.ArrayDeque q) :cljs (zero? (.-length q))))
(defn ^:no-doc dq-remove-if!
  "Removes the elements `x` of deque `q` with `(pred x)`."
  [q pred]
  #?(:clj (.removeIf ^java.util.ArrayDeque q (reify java.util.function.Predicate (test [_ x] (boolean (pred x)))))
     :cljs (loop [i (dec (.-length q))]
             (when-not (neg? i)
               (when (pred (aget q i)) (.splice q i 1))
               (recur (dec i)))))
  nil)

(defn ^:no-doc mpsc [] #?(:clj (java.util.concurrent.ConcurrentLinkedQueue.) :cljs (array)))
(defn ^:no-doc mpsc-add! [q x] #?(:clj (.add ^java.util.concurrent.ConcurrentLinkedQueue q x) :cljs (.push q x)) nil)
;; JVM: `:inline` leaf helpers (call sites compile to the body, no Var call).
;; Never inline a fn that tests replace with `with-redefs` (fault injection:
;; `mpsc-add!`, `kids-add!`, `try-lock!`, `execute-*!`, `kid-*`, `mput!`, ...).
(defn ^:no-doc mpsc-poll!
  #?(:clj {:inline (fn [q] (let [t (with-meta (gensym "q") {:tag 'java.util.concurrent.ConcurrentLinkedQueue})]
                             `(let [~t ~q] (.poll ~t))))})
  [q] #?(:clj (.poll ^java.util.concurrent.ConcurrentLinkedQueue q) :cljs (.shift q)))
(defn ^:no-doc mpsc-empty?
  #?(:clj {:inline (fn [q] (let [t (with-meta (gensym "q") {:tag 'java.util.concurrent.ConcurrentLinkedQueue})]
                             `(let [~t ~q] (.isEmpty ~t))))})
  [q] #?(:clj (.isEmpty ^java.util.concurrent.ConcurrentLinkedQueue q) :cljs (zero? (.-length q))))

;; ---------------------------------------------------------------------------
;; Flags, the gate lock (H2), scheduling

(defn ^:no-doc flag [v] #?(:clj (java.util.concurrent.atomic.AtomicBoolean. (boolean v)) :cljs (array (boolean v))))
(defn ^:no-doc flag-cas! [f old new]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicBoolean f (boolean old) (boolean new))
     :cljs (if (= (aget f 0) old) (do (aset f 0 new) true) false)))
(defn ^:no-doc flag? [f] #?(:clj (.get ^java.util.concurrent.atomic.AtomicBoolean f) :cljs (aget f 0)))
(defn ^:no-doc flag-set! [f v] #?(:clj (.set ^java.util.concurrent.atomic.AtomicBoolean f (boolean v)) :cljs (aset f 0 v)) nil)
;; Shared counter for reservations that precede an ingress item.
(defn ^:no-doc kids [] #?(:clj (java.util.concurrent.atomic.AtomicLong.) :cljs (array 0)))
(defn ^:no-doc kids-add! [k d]
  ;; not ^long: tests replace it with `with-redefs` (a plain fn); a Long
  ;; argument is unboxed inline instead of through RT.longCast
  #?(:clj (.addAndGet ^java.util.concurrent.atomic.AtomicLong k (if (instance? Long d) (.longValue ^Long d) (long d)))
     :cljs (aset k 0 (+ (aget k 0) d))))
(defn ^:no-doc kids-count [k]
  (if k #?(:clj (.get ^java.util.concurrent.atomic.AtomicLong k) :cljs (aget k 0)) 0))
;; T21 finish reservation: the host submissions of a world between their
;; release check and their enqueue (or the gate), one atomic word. The count
;; is in the low bits; `sub-released` publishes T21 (later submissions are
;; refused without touching the count), `sub-want` marks a finish deferred
;; for the submissions in flight (with no count left it is a retry due,
;; which the scheduler sees as work until a turn consumes it), and
;; `sub-closed` a finish that went ahead.
;; Every transition is one read-modify-write of the word, so a submission
;; and the finisher are ordered (no release flag read outside the gate). A
;; refused entry only reads the word. JS runs a submission to its enqueue
;; without interruption: no word.
(def ^:no-doc ^:const sub-released 0x1000000000000000)
(def ^:no-doc ^:const sub-want 0x2000000000000000)
(def ^:no-doc ^:const sub-closed 0x4000000000000000)
(def ^:no-doc ^:const sub-count 0x0fffffffffffffff)
#?(:clj (def ^:private ^:const sub-slot 12))
(defn ^:no-doc submissions
  "The word, padded to a cache line of its own: every submission of the
   world writes it, so a neighbour's word must not share its line (each
   world's producers would invalidate the others')."
  []
  #?(:clj (java.util.concurrent.atomic.AtomicLongArray. 24) :cljs nil))
#?(:clj
   (defn ^:no-doc submit-word
     "The word's value (tests, diagnostics)."
     ^long [^java.util.concurrent.atomic.AtomicLongArray a]
     (.get a sub-slot)))
#?(:clj
   (defn- submit-add!
     "Increments the count unless the word has a bit of `refuse`: true when it
      did. A refusal only reads the word."
     [^java.util.concurrent.atomic.AtomicLongArray a ^long refuse]
     (loop []
       (let [v (.get a sub-slot)]
         (cond (not (zero? (bit-and v refuse))) false
               (.compareAndSet a sub-slot v (inc v)) true
               :else (recur))))))
#?(:clj
   (defn ^:no-doc submit-enter!
     "Reserves a host submission; false (nothing reserved) once T21 was
      published or the world finished."
     [a]
     (submit-add! a (bit-or sub-released sub-closed))))
#?(:clj
   (defn ^:no-doc submit-hold!
     "Reserves for an item admitted already (queued again): counted after
      T21 too; false only once the world finished."
     [a]
     (submit-add! a sub-closed)))
#?(:clj
   (defn- retry-due? [^long v]
     (and (zero? (bit-and v sub-count)) (not (zero? (bit-and v sub-want))))))
#?(:clj
   (defn ^:no-doc submit-leave!
     "Ends a reservation: true when it was the last one a deferred finish
      waited for. The retry stays due in the word (`submit-retry-due?`) until
      a turn consumes it; the caller hands the world off to run that turn."
     [^java.util.concurrent.atomic.AtomicLongArray a]
     (retry-due? (.decrementAndGet a sub-slot))))
(defn ^:no-doc submit-retry-due?
  "Whether a deferred finish waits for a turn (no reservation left): work
   for the scheduler (`handoff!`), never lost to a failed queue operation."
  [a]
  #?(:clj (retry-due? (.get ^java.util.concurrent.atomic.AtomicLongArray a sub-slot)) :cljs false))
(defn ^:no-doc submit-consume!
  "A turn's end, under the gate: a due retry is consumed (the finish is
   tried again, or not due). A want with reservations left stays."
  [a]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLongArray a a]
            (loop []
              (let [v (.get a sub-slot)]
                (when (and (retry-due? v) (not (.compareAndSet a sub-slot v (bit-and-not v sub-want))))
                  (recur)))))
     :cljs nil))
(defn ^:no-doc submit-release!
  "Publishes T21 in the word, once, by the gate holder: one atomic add of a
   bit no one else sets (a fetch-or), so it never retries against producers."
  [a]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLongArray a a]
            (when (zero? (bit-and (.get a sub-slot) sub-released))
              (.getAndAdd a sub-slot sub-released)))
     :cljs nil)
  nil)
(defn ^:no-doc submit-close!
  "The finisher, under the gate: true when no submission is in flight, and
   the word is closed; else the finish is marked deferred (the last
   submission to leave schedules a turn) and false."
  [a]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLongArray a a]
            (loop []
              (let [v (.get a sub-slot)]
                (if (zero? (bit-and v sub-count))
                  (if (.compareAndSet a sub-slot v (bit-or sub-closed (bit-and v sub-released))) true (recur))
                  (if (.compareAndSet a sub-slot v (bit-or v sub-want)) false (recur))))))
     :cljs true))
(defn ^:no-doc submit-reopen!
  "Undoes `submit-close!` when the finish does not go ahead after all."
  [a]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLongArray a a]
            (loop []
              (let [v (.get a sub-slot)]
                (when-not (.compareAndSet a sub-slot v (bit-and-not v sub-closed)) (recur)))))
     :cljs nil))
;; A fork's link to its owner (C1 R2), one atomic reference: nil, then the
;; owner's token (accepted), then :done (completed) or :collected.
;; Whichever of acceptance and completion comes second acknowledges.
(defn ^:no-doc aref
  "An atomic reference, initially nil or `x`."
  ([] #?(:clj (java.util.concurrent.atomic.AtomicReference.) :cljs (array nil)))
  ([x] #?(:clj (java.util.concurrent.atomic.AtomicReference. x) :cljs (array x))))
(defn ^:no-doc aref-get [r]
  #?(:clj (.get ^java.util.concurrent.atomic.AtomicReference r) :cljs (aget r 0)))
(defn ^:no-doc aref-cas!
  "Sets `r` from `old` (identity) to `new`; false when it held another value."
  [r old new]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicReference r old new)
     :cljs (if (identical? (aget r 0) old) (do (aset r 0 new) true) false)))
;; Release/acquire on a slot of a row (an object array). Clojure cannot call
;; a VarHandle's signature-polymorphic access modes, so these are the fence
;; forms: a release fence before a plain store is setRelease, a plain load
;; before an acquire fence is getAcquire (JDK 9 memory order modes).
;; Jolt pairs the accesses under the array's monitor. JS has one thread.
(defn ^:no-doc set-release!
  "Stores `v` at `i` of `a` with release semantics: a thread whose
   `get-acquire` of that slot reads `v` sees every write made before this."
  [^objects a i v]
  #?(:jolt (locking a (aset a i v))
     :clj (do (java.lang.invoke.VarHandle/releaseFence) (aset a (int i) v))
     :cljs (aset a i v)))
(defn ^:no-doc get-acquire
  "Reads slot `i` of `a` with acquire semantics (`set-release!`)."
  [^objects a i]
  #?(:jolt (locking a (aget a i))
     :clj (let [v (aget a (int i))] (java.lang.invoke.VarHandle/acquireFence) v)
     :cljs (aget a i)))
(defn ^:no-doc sync-gate!
  "A volatile read of gate `lk`'s state, for its ordering only: plain writes
   a holder made before its last release are visible after it."
  [lk]
  #?(:clj (.isLocked ^java.util.concurrent.locks.ReentrantLock lk) :cljs nil)
  nil)
(defn ^:no-doc kid-cell [] #?(:clj (java.util.concurrent.atomic.AtomicReference.) :cljs (array nil)))
(defn ^:no-doc kid-accept!
  "Installs token `t`; false when the world was already done."
  [c t]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicReference c nil t)
     :cljs (if (nil? (aget c 0)) (do (aset c 0 t) true) false)))
(defn ^:no-doc kid-token
  "The installed token, its terminal reason, or nil."
  [c]
  #?(:clj (.get ^java.util.concurrent.atomic.AtomicReference c) :cljs (aget c 0)))
(defn ^:no-doc kid-move!
  "C2 transfer: replaces the installed token `old` by `new`; false when the
   world was done (or `old` is not installed)."
  [c old new]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicReference c old new)
     :cljs (if (identical? (aget c 0) old) (do (aset c 0 new) true) false)))
(defn ^:no-doc kid-finish!
  "Marks the world done; returns the token installed before, if any."
  [c terminal]
  (let [old (kid-token c)]
    (when-not (keyword? old)
      (if (kid-move! c old terminal) old (recur c terminal)))))

(defn ^:no-doc lock [] #?(:clj (java.util.concurrent.locks.ReentrantLock.) :cljs (array false)))
(defn ^:no-doc held?
  #?(:clj {:inline (fn [lk] (let [t (with-meta (gensym "lk") {:tag 'java.util.concurrent.locks.ReentrantLock})]
                              `(let [~t ~lk] (.isHeldByCurrentThread ~t))))})
  [lk] #?(:clj (.isHeldByCurrentThread ^java.util.concurrent.locks.ReentrantLock lk) :cljs (aget lk 0)))
(defn ^:no-doc try-lock! [lk]
  #?(:clj (.tryLock ^java.util.concurrent.locks.ReentrantLock lk)
     :cljs (if (aget lk 0) false (do (aset lk 0 true) true))))
(defn ^:no-doc lock!
  "Waits for the lock. Only where no cycle can form: the caller holds no gate
   a holder of `lk` could wait for (B7)."
  [lk]
  #?(:clj (.lock ^java.util.concurrent.locks.ReentrantLock lk)
     :cljs (if (aget lk 0)
             (throw (engine-made! (ex-info "lock! on a held gate"
                                           {:type :org.replikativ.spindel.core/invalid :reason :invariant})
                                  :invalid))
             (aset lk 0 true)))
  nil)
(defn ^:no-doc unlock!
  #?(:clj {:inline (fn [lk] (let [t (with-meta (gensym "lk") {:tag 'java.util.concurrent.locks.ReentrantLock})]
                              `(let [~t ~lk] (.unlock ~t) nil)))})
  [lk] #?(:clj (.unlock ^java.util.concurrent.locks.ReentrantLock lk) :cljs (aset lk 0 false)) nil)

#?(:clj (def ^:no-doc default-executor
          (delay (java.util.concurrent.Executors/newVirtualThreadPerTaskExecutor))))

(defn ^:no-doc executor [] #?(:clj @default-executor :cljs nil))

#?(:cljs
   (defn ^:no-doc macrotask
     "The handoff primitive of the host environment `env` (`js/globalThis`;
      a test passes its own): a fn that runs a thunk as a macrotask, without
      the clamp browsers put on nested zero-delay timers (4 ms). In order:
      `setImmediate` (node); else one `MessageChannel` carrying a FIFO of
      thunks (browsers); else `setTimeout(f, 0)`. Never a microtask, which
      would starve paint and input. Every thunk is its own macrotask, so a
      throwing thunk is reported by the host and drops none of the others."
     [^js env]
     (cond
       (fn? (.-setImmediate env)) (fn [f] (.setImmediate env f))
       (fn? (.-MessageChannel env))
       (let [C (.-MessageChannel env)
             ^js ch (new C)
             ^js in (.-port1 ch)
             ^js out (.-port2 ch)
             q #js []
             ;; node: an idle port must not keep the process alive
             node? (fn? (.-unref in))]
         (set! (.-onmessage in) (fn [_]
                                  (let [f (.shift q)]
                                    (when (and node? (zero? (.-length q))) (.unref in))
                                    (f))))
         (when node? (.unref in))
         (fn [f]
           (.push q f)
           (when node? (.ref in))
           (.postMessage out nil)))
       :else (fn [f] (.setTimeout env f 0)))))

#?(:cljs (def ^:no-doc macrotask!
           "Runs a thunk as a macrotask of this environment (see `macrotask`):
            the world handoff, and the DOM's deferred commit effects."
           (macrotask js/globalThis)))

(defn ^:no-doc execute-or!
  "Runs `f` later: on `ex` (JVM), as a macrotask (JS). JVM: when submitting
   throws, whatever it throws (a rejection, a shutdown, an executor that
   queued or ran `f` and then threw), `(on-reject t)` runs instead, on this
   thread. `f` and `on-reject` share a once-only claim: exactly one of them
   runs, also when the executor runs a queued `f` later. A throw after `f`
   has claimed the work is rethrown."
  [ex on-reject f]
  ;; the claim through flag / flag-cas!: one claim primitive (§4.3)
  #?(:clj (let [claim (flag false)
                run (fn [] (when (flag-cas! claim false true) (f)))]
            (try (.execute ^java.util.concurrent.Executor ex ^Runnable run)
                 (catch Throwable t
                   (if (flag-cas! claim false true) (on-reject t) (throw t)))))
     :cljs (macrotask! f))
  nil)

(defn ^:no-doc execute!
  "Runs `f` later: on the executor (JVM), as a macrotask (JS)."
  [ex f]
  #?(:clj (.execute ^java.util.concurrent.Executor ex ^Runnable f)
     :cljs (macrotask! f))
  nil)

#?(:clj
   (defn ^:no-doc fresh-thread!
     "Runs `f` on a fresh daemon platform thread (the handoff fallback)."
     [f]
     (.start (doto (Thread. ^Runnable f "spindel-handoff") (.setDaemon true)))
     nil))

(defn ^:no-doc execute-surely-or!
  "Runs `f` later, also when the executor refuses it. JVM: when submitting
   throws, whatever it throws (a rejection, a shutdown, an executor that ran
   or queued `f` and then threw), `f` runs on a fresh daemon platform thread
   unless the executor already started it. `execute-or!`'s once-only
   claim: `f` runs once, also when the executor runs a queued `f` later.
   When no thread can be started either, the failure takes the same claim:
   won, `f` never runs and `(on-fail t)` is called (`on-fail` nil: `t` is
   thrown); lost, a queued copy of `f` runs and owns its settlement, and
   nothing is reported."
  [ex on-fail f]
  #?(:clj (let [claim (flag false)
                run (fn [] (when (flag-cas! claim false true) (f)))]
            (try (.execute ^java.util.concurrent.Executor ex ^Runnable run)
                 (catch Throwable _
                   (try (fresh-thread! run)
                        (catch Throwable t
                          (when (flag-cas! claim false true)
                            (if on-fail (on-fail t) (throw t))))))))
     :cljs (macrotask! f))
  nil)

(defn ^:no-doc execute-surely!
  "`execute-surely-or!` without a failure callback: when no thread can be
   started and no queued copy of `f` runs, the failure is thrown."
  [ex f]
  (execute-surely-or! ex nil f))

(defn ^:no-doc off-collector!
  "H2: runs `f`, a collection action's work beyond pure metadata, off the
   collector: JVM on spindel's own executor (`executor`, never an
   application's), JS as a macrotask. The collector only submits: it takes
   no monitor, retries no CAS and never calls an application executor, so
   one world's work cannot stall the JVM's collection actions."
  [f]
  ;; as a collector: the engine's own refusals have no caller to receive
  ;; them (a late T19 meets a released world or a frozen basis)
  (let [g (fn [] (try (f)
                      (catch #?(:clj Throwable :cljs :default) e
                        (when-not (or (condition? e :released) (condition? e :frozen))
                          (throw e)))))]
    #?(:clj (execute-surely! (executor) g)
       :cljs (macrotask! g))))

;; A turn's time slice (H2): a cheap monotonic clock, in ticks

#?(:cljs (def ^:private clock
           (if (and (exists? js/performance) (fn? (.-now js/performance)))
             #(.now js/performance)
             #(js/Date.now))))

(defn ^:no-doc now
  "Monotonic ticks: nanoseconds (JVM), milliseconds (JS)."
  ^long []
  #?(:clj (System/nanoTime) :cljs (clock)))

(defn ^:no-doc ms->ticks
  "`ms` in the ticks of `now`; 0 (no slice) for nil or a non-positive `ms`."
  [ms]
  (if (and ms (pos? ms))
    #?(:clj (long (* ms 1000000)) :cljs ms)
    0))

#?(:clj
   (def ^:private metadata-executor
     (delay (java.util.concurrent.ScheduledThreadPoolExecutor.
             1 (reify java.util.concurrent.ThreadFactory
                 (newThread [_ r]
                   (doto (Thread. ^Runnable r "spindel-metadata") (.setDaemon true))))))))

(defn ^:no-doc metadata-later!
  "Dedicated asynchronous metadata dispatch. Never uses an inline/user
   executor; retries never block a world gate or drain engine work."
  ([f] (metadata-later! f 0))
  ([f delay-ms]
   #?(:clj (.schedule ^java.util.concurrent.ScheduledExecutorService @metadata-executor
                      ^Runnable f (long delay-ms) java.util.concurrent.TimeUnit/MILLISECONDS)
      :cljs (js/setTimeout f delay-ms))
   nil))

(defn ^:no-doc fence! [x] #?(:clj (java.lang.ref.Reference/reachabilityFence x) :cljs nil))

;; ---------------------------------------------------------------------------
;; Weak handles (§1): a weak reference and a collection callback

#?(:cljs
   (defn- collected!
     "Runs the collection action `f`. A late T19 may meet a released world or
      a frozen basis: the collector has no caller to receive that refusal
      (the JVM Cleaner also isolates its actions), so the engine's own
      refusals are dropped and every other throw escapes."
     [f]
     (try (f)
          (catch :default e
            (when-not (or (condition? e :released) (condition? e :frozen))
              (throw e))))))

#?(:clj (def ^:private cleaner (delay (java.lang.ref.Cleaner/create)))
   :cljs (def ^:private registry
           (when (exists? js/FinalizationRegistry)
             (js/FinalizationRegistry. collected!))))

(defn ^:no-doc on-collect!
  "Calls `f` after `x` is collected. `f` must not reference `x`."
  [x f]
  #?(:clj (.register ^java.lang.ref.Cleaner @cleaner x ^Runnable f)
     :cljs (when registry (.register registry x f)))
  nil)

(defn ^:no-doc weak [x] #?(:clj (java.lang.ref.WeakReference. x) :cljs (when (exists? js/WeakRef) (js/WeakRef. x))))
(defn ^:no-doc deref-weak [r]
  (when r #?(:clj (.get ^java.lang.ref.WeakReference r) :cljs (.deref r))))

;; ---------------------------------------------------------------------------
;; Timers

#?(:clj
   (def ^:private timer-exec
     (delay (doto (java.util.concurrent.ScheduledThreadPoolExecutor.
                   1 (reify java.util.concurrent.ThreadFactory
                       (newThread [_ r] (doto (Thread. ^Runnable r "spindel-timer") (.setDaemon true)))))
              (.setRemoveOnCancelPolicy true)))))

#?(:clj (deftype ^:no-doc Timer [^java.util.concurrent.atomic.AtomicBoolean claimed fut])
   :cljs (deftype ^:no-doc Timer [claimed handle]))
#?(:clj (doseq [v [#'->Timer]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc schedule!
  "Runs `f` after `ms`; returns a token for `unschedule!`. The callback
   and `unschedule!` share one claim, so exactly one of them wins."
  [ms f]
  #?(:clj (let [claimed (java.util.concurrent.atomic.AtomicBoolean. false)
                run (fn [] (when (.compareAndSet claimed false true) (f)))]
            (Timer. claimed (.schedule ^java.util.concurrent.ScheduledExecutorService @timer-exec
                                       ^Runnable run (long ms) java.util.concurrent.TimeUnit/MILLISECONDS)))
     :cljs (let [claimed (volatile! false)
                 run (fn []
                       (when-not @claimed
                         (vreset! claimed true)
                         (f)))]
             (Timer. claimed (js/setTimeout run ms)))))

(defn ^:no-doc unschedule!
  "True when the timer will not fire: `f` has not started and never will.
   JVM: `Future.cancel` also answers true while the callback is running (the
   future is not done yet), so the answer is the claim, not the cancel."
  [t]
  #?(:clj (let [^Timer t t]
            (when (.compareAndSet ^java.util.concurrent.atomic.AtomicBoolean (.-claimed t) false true)
              (.cancel ^java.util.concurrent.Future (.-fut t) false)
              true))
     :cljs (let [claimed (.-claimed ^Timer t)]
             (when-not @claimed
               (vreset! claimed true)
               (js/clearTimeout (.-handle ^Timer t))
               true))))

(defn ^:no-doc timer? [t]
  (instance? Timer t))

;; ---------------------------------------------------------------------------
;; Offload control (JVM threads; JS runs the function as a macrotask)
;;
;; JVM: one monitor serializes the start claim with the publication of the
;; running thread, the interrupt and the retirement. A cancellation between
;; the claim and the publication cannot miss the thread, and one that read
;; the thread interrupts it before the worker retires; the worker clears the
;; interrupt this controller sent while retiring, so it never reaches the
;; pool's next job, and leaves an interrupt it did not send.

(defn ^:no-doc offload-ctl [] #?(:clj {:cell (object-array [:new nil false])}   ; [state thread interrupted?]
                                 :cljs {:state (array 0)}))

(defn ^:no-doc ctl-start!
  ":new -> :running on this thread: the function may run now."
  [{:keys [cell state]}]
  #?(:clj (let [^objects c cell]
            (locking c
              (when (= :new (aget c 0))
                (aset c 0 :running)
                (aset c 1 (Thread/currentThread))
                true)))
     :cljs (when (zero? (aget state 0)) (aset state 0 1) true)))

(defn ^:no-doc ctl-finish!
  "The function returned: the worker retires from the controller and clears
   an interrupt this controller sent it. An interrupt it did not send (the
   caller's own, under a direct executor) stays."
  [{:keys [cell]}]
  #?(:clj (let [^objects c cell]
            (locking c
              (aset c 0 :done)
              (aset c 1 nil)
              (when (aget c 2) (Thread/interrupted))))
     :cljs nil)
  nil)

(defn ^:no-doc ctl-cancel!
  "True when the function never started (it now never will); otherwise the
   running function is interrupted (JVM) and joins when it returns."
  [{:keys [cell state]}]
  #?(:clj (let [^objects c cell]
            (locking c
              (case (aget c 0)
                :new (do (aset c 0 :cancelled) true)
                :running (do (aset c 2 true) (.interrupt ^Thread (aget c 1)) false)
                false)))
     :cljs (if (zero? (aget state 0)) (do (aset state 0 2) true) false)))

;; ---------------------------------------------------------------------------
;; Insertion-ordered sets of rows keyed by row ID (scope task lists): O(1) add
;; and remove; identity is the stable ID, so a row and its copy in a forked
;; world are the same member (M5).

(defn ^:no-doc oset [] #?(:clj (java.util.LinkedHashMap.) :cljs (js/Map.)))
(defn ^:no-doc oset-add! [s id x] #?(:clj (.put ^java.util.LinkedHashMap s id x) :cljs (.set s id x)) nil)
(defn ^:no-doc oset-del! [s id] #?(:clj (some? (.remove ^java.util.LinkedHashMap s id)) :cljs (.delete s id)))
(defn ^:no-doc oset-get [s id] #?(:clj (.get ^java.util.LinkedHashMap s id) :cljs (.get s id)))
(defn ^:no-doc oset-count [s] #?(:clj (.size ^java.util.LinkedHashMap s) :cljs (.-size s)))
(defn ^:no-doc oset-vals "A snapshot vector, in insertion order." [s]
  #?(:clj (vec (.values ^java.util.LinkedHashMap s)) :cljs (vec (es6-iterator-seq (.values s)))))
(defn ^:no-doc oset-copy [s] #?(:clj (java.util.LinkedHashMap. ^java.util.Map s) :cljs (js/Map. s)))

(defn ^:no-doc mcopy "A shallow copy of a host map." [m]
  #?(:clj (cond (instance? java.util.IdentityHashMap m) (java.util.IdentityHashMap. ^java.util.Map m)
                (instance? java.util.LinkedHashMap m) (java.util.LinkedHashMap. ^java.util.Map m)
                :else (java.util.HashMap. ^java.util.Map m))
     :cljs (js/Map. m)))
(defn ^:no-doc lcopy "A shallow copy of a list." [l] #?(:clj (java.util.ArrayList. ^java.util.Collection l) :cljs (.slice l)))
(defn ^:no-doc dcopy "A shallow copy of a deque." [q] #?(:clj (java.util.ArrayDeque. ^java.util.Collection q) :cljs (.slice q)))

(defn ^:no-doc now-ms [] #?(:clj (System/currentTimeMillis) :cljs (.now js/Date)))
