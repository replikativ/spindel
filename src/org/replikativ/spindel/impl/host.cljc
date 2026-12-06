(ns org.replikativ.spindel.impl.host
  "Internal platform layer: the host structures the runtime needs (maps,
   queues, locks, flags, timers, executors), with one JVM and one JS
   implementation each. JS is single-threaded, so the gate is a flag and the
   drainer is a macrotask. Embedders use `org.replikativ.spindel.host`.")

;; ---------------------------------------------------------------------------
;; Maps: identity maps (rows as keys) and value maps (ints, values)

(defn imap [] #?(:clj (java.util.IdentityHashMap.) :cljs (js/Map.)))
(defn weak-key-map [] #?(:clj (java.util.WeakHashMap.) :cljs (js/WeakMap.)))
(defn vmap [] #?(:clj (java.util.HashMap.) :cljs (js/Map.)))
(defn lmap "Insertion-ordered." [] #?(:clj (java.util.LinkedHashMap.) :cljs (js/Map.)))

(defn mget [m k] #?(:clj (.get ^java.util.Map m k) :cljs (.get m k)))
(defn mput! [m k v] #?(:clj (.put ^java.util.Map m k v) :cljs (.set m k v)) nil)
(defn mdel! [m k] #?(:clj (.remove ^java.util.Map m k) :cljs (.delete m k)) nil)
(defn msize [m] #?(:clj (.size ^java.util.Map m) :cljs (.-size m)))
(defn mclear! [m] #?(:clj (.clear ^java.util.Map m) :cljs (.clear m)) nil)
(defn mkeys [m] #?(:clj (vec (.keySet ^java.util.Map m)) :cljs (vec (es6-iterator-seq (.keys m)))))
(defn mvals [m] #?(:clj (vec (.values ^java.util.Map m)) :cljs (vec (es6-iterator-seq (.values m)))))
(defn mentries [m]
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
   (deftype WeakId [^java.lang.ref.WeakReference ref ^int h]
     Object
     (hashCode [_] h)
     (equals [this o]
       (or (identical? this o)
           (and (instance? WeakId o)
                (let [x (.get ref)]
                  (and (some? x) (identical? x (.get ^java.lang.ref.WeakReference (.-ref ^WeakId o))))))))))

#?(:clj
   (deftype IdProbe [x ^int h]
     Object
     (hashCode [_] h)
     (equals [_ o] (and (instance? WeakId o) (identical? x (.get ^java.lang.ref.WeakReference (.-ref ^WeakId o)))))))

#?(:clj (deftype WeakIdMap [^java.util.concurrent.ConcurrentHashMap m
                            ^java.util.concurrent.ConcurrentHashMap refs
                            ^java.lang.ref.ReferenceQueue q]))

(defn weak-id-map []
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

(defn wid-get
  "The value for the object `x` (not nil) in weak identity map `wm`."
  [wm x]
  (wid-lookup wm x))

#?(:clj
   (defn- wid-key [^WeakIdMap wm x]
     (let [r (java.lang.ref.WeakReference. x (.-q wm))]
       (WeakId. r (System/identityHashCode x)))))

(defn wid-put! [wm x v]
  #?(:clj (let [^WeakIdMap wm wm
                ^WeakId k (wid-key wm x)]
            (wid-purge! wm)
            (.put ^java.util.concurrent.ConcurrentHashMap (.-refs wm) (.-ref k) k)
            (.put ^java.util.concurrent.ConcurrentHashMap (.-m wm) k v))
     :cljs (.set wm x v))
  nil)

(defn wid-intern!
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

;; Provenance of engine-made objects (§11.4): the engine's control signals
;; (cancelled, closed) and its lexical cleanup-failure wrapper are registered
;; here when the engine makes them, kind by object. Recognition is a lookup
;; by identity, so no method of the object runs and no user object (of any
;; class, implementing any interface) is mistaken for one.
(defonce ^:private engine-made (weak-id-map))

(defn engine-made!
  "Registers `x`, made by the engine, as kind `k` (:cancelled, :closed,
   :lexical); returns `x`."
  [x k]
  (wid-put! engine-made x k)
  x)

(defn engine-kind
  "The kind `x` was registered with by `engine-made!`, else nil."
  [x]
  (when (some? x) (wid-lookup engine-made x)))

;; ---------------------------------------------------------------------------
;; Lists (ArrayList / array): the operations rows.cljc's macros do not cover

(defn index-of [l x] #?(:clj (.indexOf ^java.util.ArrayList l x) :cljs (.indexOf l x)))
(defn last-index-of [l x] #?(:clj (.lastIndexOf ^java.util.ArrayList l x) :cljs (.lastIndexOf l x)))
(defn remove-at! [l i] #?(:clj (.remove ^java.util.ArrayList l (int i)) :cljs (.splice l i 1)) nil)
(defn remove-first! [l] #?(:clj (.remove ^java.util.ArrayList l (int 0)) :cljs (.shift l)))
(defn take-first!
  "Removes the first `k` elements of `l`, returning them in a new list."
  [l k]
  #?(:clj (let [s (.subList ^java.util.ArrayList l 0 (int k)) r (java.util.ArrayList. s)] (.clear s) r)
     :cljs (.splice l 0 k)))
(defn put-first!
  "Puts the elements of `from` from index `i` on back at the front of `l`,
   in order, ahead of what `l` holds."
  [l from i]
  #?(:clj (.addAll ^java.util.ArrayList l 0 (.subList ^java.util.ArrayList from (int i) (.size ^java.util.ArrayList from)))
     :cljs (let [tail (.splice l 0 (.-length l))]
             (loop [j i] (when (< j (.-length from)) (.push l (aget from j)) (recur (inc j))))
             (dotimes [j (.-length tail)] (.push l (aget tail j)))))
  nil)
(defn remove-value! [l x]
  (let [i (index-of l x)] (when-not (neg? i) (remove-at! l i) true)))

;; ---------------------------------------------------------------------------
;; FIFO deques (mailbox queues, waiters) and the ingress queue (H1)

(defn deque [] #?(:clj (java.util.ArrayDeque.) :cljs (array)))
(defn dq-push! [q x] #?(:clj (.addLast ^java.util.ArrayDeque q x) :cljs (.push q x)) nil)
(defn dq-poll! [q] #?(:clj (.pollFirst ^java.util.ArrayDeque q) :cljs (.shift q)))
(defn dq-empty? [q] #?(:clj (.isEmpty ^java.util.ArrayDeque q) :cljs (zero? (.-length q))))
(defn dq-remove-if!
  "Removes the elements `x` of deque `q` with `(pred x)`."
  [q pred]
  #?(:clj (.removeIf ^java.util.ArrayDeque q (reify java.util.function.Predicate (test [_ x] (boolean (pred x)))))
     :cljs (loop [i (dec (.-length q))]
             (when-not (neg? i)
               (when (pred (aget q i)) (.splice q i 1))
               (recur (dec i)))))
  nil)

(defn mpsc [] #?(:clj (java.util.concurrent.ConcurrentLinkedQueue.) :cljs (array)))
(defn mpsc-add! [q x] #?(:clj (.add ^java.util.concurrent.ConcurrentLinkedQueue q x) :cljs (.push q x)) nil)
;; JVM: `:inline` leaf helpers (call sites compile to the body, no Var call).
;; Never inline a fn that tests replace with `with-redefs` (fault injection:
;; `mpsc-add!`, `kids-add!`, `try-lock!`, `execute-*!`, `kid-*`, `mput!`, ...).
(defn mpsc-poll!
  #?(:clj {:inline (fn [q] (let [t (with-meta (gensym "q") {:tag 'java.util.concurrent.ConcurrentLinkedQueue})]
                             `(let [~t ~q] (.poll ~t))))})
  [q] #?(:clj (.poll ^java.util.concurrent.ConcurrentLinkedQueue q) :cljs (.shift q)))
(defn mpsc-empty?
  #?(:clj {:inline (fn [q] (let [t (with-meta (gensym "q") {:tag 'java.util.concurrent.ConcurrentLinkedQueue})]
                             `(let [~t ~q] (.isEmpty ~t))))})
  [q] #?(:clj (.isEmpty ^java.util.concurrent.ConcurrentLinkedQueue q) :cljs (zero? (.-length q))))

;; ---------------------------------------------------------------------------
;; Flags, the gate lock (H2), scheduling

(defn flag [v] #?(:clj (java.util.concurrent.atomic.AtomicBoolean. (boolean v)) :cljs (array (boolean v))))
(defn flag-cas! [f old new]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicBoolean f (boolean old) (boolean new))
     :cljs (if (= (aget f 0) old) (do (aset f 0 new) true) false)))
(defn flag? [f] #?(:clj (.get ^java.util.concurrent.atomic.AtomicBoolean f) :cljs (aget f 0)))
(defn flag-set! [f v] #?(:clj (.set ^java.util.concurrent.atomic.AtomicBoolean f (boolean v)) :cljs (aset f 0 v)) nil)
;; Shared counter for reservations that precede an ingress item.
(defn kids [] #?(:clj (java.util.concurrent.atomic.AtomicLong.) :cljs (array 0)))
(defn kids-add! [k d]
  ;; not ^long: tests replace it with `with-redefs` (a plain fn); a Long
  ;; argument is unboxed inline instead of through RT.longCast
  #?(:clj (.addAndGet ^java.util.concurrent.atomic.AtomicLong k (if (instance? Long d) (.longValue ^Long d) (long d)))
     :cljs (aset k 0 (+ (aget k 0) d))))
(defn kids-count [k]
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
(def ^:const sub-released 0x1000000000000000)
(def ^:const sub-want 0x2000000000000000)
(def ^:const sub-closed 0x4000000000000000)
(def ^:const sub-count 0x0fffffffffffffff)
#?(:clj (def ^:private ^:const sub-slot 12))
(defn submissions
  "The word, padded to a cache line of its own: every submission of the
   world writes it, so a neighbour's word must not share its line (each
   world's producers would invalidate the others')."
  []
  #?(:clj (java.util.concurrent.atomic.AtomicLongArray. 24) :cljs nil))
#?(:clj
   (defn submit-word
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
   (defn submit-enter!
     "Reserves a host submission; false (nothing reserved) once T21 was
      published or the world finished."
     [a]
     (submit-add! a (bit-or sub-released sub-closed))))
#?(:clj
   (defn submit-hold!
     "Reserves for an item admitted already (queued again): counted after
      T21 too; false only once the world finished."
     [a]
     (submit-add! a sub-closed)))
#?(:clj
   (defn- retry-due? [^long v]
     (and (zero? (bit-and v sub-count)) (not (zero? (bit-and v sub-want))))))
#?(:clj
   (defn submit-leave!
     "Ends a reservation: true when it was the last one a deferred finish
      waited for. The retry stays due in the word (`submit-retry-due?`) until
      a turn consumes it; the caller hands the world off to run that turn."
     [^java.util.concurrent.atomic.AtomicLongArray a]
     (retry-due? (.decrementAndGet a sub-slot))))
(defn submit-retry-due?
  "Whether a deferred finish waits for a turn (no reservation left): work
   for the scheduler (`handoff!`), never lost to a failed queue operation."
  [a]
  #?(:clj (retry-due? (.get ^java.util.concurrent.atomic.AtomicLongArray a sub-slot)) :cljs false))
(defn submit-consume!
  "A turn's end, under the gate: a due retry is consumed (the finish is
   tried again, or not due). A want with reservations left stays."
  [a]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLongArray a a]
            (loop []
              (let [v (.get a sub-slot)]
                (when (and (retry-due? v) (not (.compareAndSet a sub-slot v (bit-and-not v sub-want))))
                  (recur)))))
     :cljs nil))
(defn submit-release!
  "Publishes T21 in the word, once, by the gate holder: one atomic add of a
   bit no one else sets (a fetch-or), so it never retries against producers."
  [a]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLongArray a a]
            (when (zero? (bit-and (.get a sub-slot) sub-released))
              (.getAndAdd a sub-slot sub-released)))
     :cljs nil)
  nil)
(defn submit-close!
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
(defn submit-reopen!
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
(defn kid-cell [] #?(:clj (java.util.concurrent.atomic.AtomicReference.) :cljs (array nil)))
(defn kid-accept!
  "Installs token `t`; false when the world was already done."
  [c t]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicReference c nil t)
     :cljs (if (nil? (aget c 0)) (do (aset c 0 t) true) false)))
(defn kid-token
  "The installed token, its terminal reason, or nil."
  [c]
  #?(:clj (.get ^java.util.concurrent.atomic.AtomicReference c) :cljs (aget c 0)))
(defn kid-move!
  "C2 transfer: replaces the installed token `old` by `new`; false when the
   world was done (or `old` is not installed)."
  [c old new]
  #?(:clj (.compareAndSet ^java.util.concurrent.atomic.AtomicReference c old new)
     :cljs (if (identical? (aget c 0) old) (do (aset c 0 new) true) false)))
(defn kid-finish!
  "Marks the world done; returns the token installed before, if any."
  [c terminal]
  (let [old (kid-token c)]
    (when-not (keyword? old)
      (if (kid-move! c old terminal) old (recur c terminal)))))

(defn lock [] #?(:clj (java.util.concurrent.locks.ReentrantLock.) :cljs (array false)))
(defn held?
  #?(:clj {:inline (fn [lk] (let [t (with-meta (gensym "lk") {:tag 'java.util.concurrent.locks.ReentrantLock})]
                              `(let [~t ~lk] (.isHeldByCurrentThread ~t))))})
  [lk] #?(:clj (.isHeldByCurrentThread ^java.util.concurrent.locks.ReentrantLock lk) :cljs (aget lk 0)))
(defn try-lock! [lk]
  #?(:clj (.tryLock ^java.util.concurrent.locks.ReentrantLock lk)
     :cljs (if (aget lk 0) false (do (aset lk 0 true) true))))
(defn lock!
  "Waits for the lock. Only where no cycle can form: the caller holds no gate
   a holder of `lk` could wait for (B7)."
  [lk]
  #?(:clj (.lock ^java.util.concurrent.locks.ReentrantLock lk)
     :cljs (if (aget lk 0) (throw (js/Error. "lock! on a held gate")) (aset lk 0 true)))
  nil)
(defn unlock!
  #?(:clj {:inline (fn [lk] (let [t (with-meta (gensym "lk") {:tag 'java.util.concurrent.locks.ReentrantLock})]
                              `(let [~t ~lk] (.unlock ~t) nil)))})
  [lk] #?(:clj (.unlock ^java.util.concurrent.locks.ReentrantLock lk) :cljs (aset lk 0 false)) nil)

#?(:clj (def default-executor
          (delay (java.util.concurrent.Executors/newVirtualThreadPerTaskExecutor))))

(defn executor [] #?(:clj @default-executor :cljs nil))

#?(:cljs
   (defn macrotask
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

#?(:cljs (def macrotask!
           "Runs a thunk as a macrotask of this environment (see `macrotask`):
            the world handoff, and the DOM's deferred commit effects."
           (macrotask js/globalThis)))

(defn execute-or!
  "execute!, calling `(on-reject t)` instead of throwing when the executor
   refuses the work."
  [ex on-reject f]
  #?(:clj (try (.execute ^java.util.concurrent.Executor ex ^Runnable f)
               (catch java.util.concurrent.RejectedExecutionException t (on-reject t)))
     :cljs (macrotask! f))
  nil)

(defn execute!
  "Runs `f` later: on the executor (JVM), as a macrotask (JS)."
  [ex f]
  #?(:clj (.execute ^java.util.concurrent.Executor ex ^Runnable f)
     :cljs (macrotask! f))
  nil)

#?(:clj
   (defn fresh-thread!
     "Runs `f` on a fresh daemon platform thread (the handoff fallback)."
     [f]
     (.start (doto (Thread. ^Runnable f "spindel-handoff") (.setDaemon true)))
     nil))

(defn execute-surely!
  "Runs `f` later, also when the executor refuses it. JVM: when `ex` throws
   instead of accepting `f` (rejection, shutdown, or an executor that ran or
   queued `f` and then threw), `f` runs on a fresh daemon platform thread.
   `f` may therefore start twice and must claim its work itself. Throws only
   when no thread can be started."
  [ex f]
  #?(:clj (try (.execute ^java.util.concurrent.Executor ex ^Runnable f)
               (catch Throwable _ (fresh-thread! f)))
     :cljs (macrotask! f))
  nil)

;; A turn's time slice (H2): a cheap monotonic clock, in ticks

#?(:cljs (def ^:private clock
           (if (and (exists? js/performance) (fn? (.-now js/performance)))
             #(.now js/performance)
             #(js/Date.now))))

(defn now
  "Monotonic ticks: nanoseconds (JVM), milliseconds (JS)."
  ^long []
  #?(:clj (System/nanoTime) :cljs (clock)))

(defn ms->ticks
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

(defn metadata-later!
  "Dedicated asynchronous metadata dispatch. Never uses an inline/user
   executor; retries never block a world gate or drain engine work."
  ([f] (metadata-later! f 0))
  ([f delay-ms]
   #?(:clj (.schedule ^java.util.concurrent.ScheduledExecutorService @metadata-executor
                      ^Runnable f (long delay-ms) java.util.concurrent.TimeUnit/MILLISECONDS)
      :cljs (js/setTimeout f delay-ms))
   nil))

(defn fence! [x] #?(:clj (java.lang.ref.Reference/reachabilityFence x) :cljs nil))

;; ---------------------------------------------------------------------------
;; Weak handles (§1): a weak reference and a collection callback

#?(:clj (def ^:private cleaner (delay (java.lang.ref.Cleaner/create)))
   :cljs (def ^:private registry
           (when (exists? js/FinalizationRegistry)
             (js/FinalizationRegistry.
              (fn [f]
                (try (f)
                     (catch :default e
                       ;; A late T19 may meet a released world or a frozen
                       ;; basis. The collector has no caller to receive that
                       ;; refusal (the JVM Cleaner also isolates its actions).
                       (let [data (ex-data e)]
                         (when-not (or (:spindel/released data) (= :frozen (:spindel/invalid data)))
                           (throw e))))))))))

(defn on-collect!
  "Calls `f` after `x` is collected. `f` must not reference `x`."
  [x f]
  #?(:clj (.register ^java.lang.ref.Cleaner @cleaner x ^Runnable f)
     :cljs (when registry (.register registry x f)))
  nil)

(defn weak [x] #?(:clj (java.lang.ref.WeakReference. x) :cljs (when (exists? js/WeakRef) (js/WeakRef. x))))
(defn deref-weak [r]
  (when r #?(:clj (.get ^java.lang.ref.WeakReference r) :cljs (.deref r))))

;; ---------------------------------------------------------------------------
;; Timers

#?(:clj
   (def ^:private timer-exec
     (delay (doto (java.util.concurrent.ScheduledThreadPoolExecutor.
                   1 (reify java.util.concurrent.ThreadFactory
                       (newThread [_ r] (doto (Thread. ^Runnable r "spindel-timer") (.setDaemon true)))))
              (.setRemoveOnCancelPolicy true)))))

#?(:clj (deftype Timer [^java.util.concurrent.atomic.AtomicBoolean claimed fut])
   :cljs (deftype Timer [claimed handle]))

(defn schedule!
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

(defn unschedule!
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

(defn timer? [t]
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

(defn offload-ctl [] #?(:clj {:cell (object-array [:new nil false])}   ; [state thread interrupted?]
                        :cljs {:state (array 0)}))

(defn ctl-start!
  ":new -> :running on this thread: the function may run now."
  [{:keys [cell state]}]
  #?(:clj (let [^objects c cell]
            (locking c
              (when (= :new (aget c 0))
                (aset c 0 :running)
                (aset c 1 (Thread/currentThread))
                true)))
     :cljs (when (zero? (aget state 0)) (aset state 0 1) true)))

(defn ctl-finish!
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

(defn ctl-cancel!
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

(defn oset [] #?(:clj (java.util.LinkedHashMap.) :cljs (js/Map.)))
(defn oset-add! [s id x] #?(:clj (.put ^java.util.LinkedHashMap s id x) :cljs (.set s id x)) nil)
(defn oset-del! [s id] #?(:clj (some? (.remove ^java.util.LinkedHashMap s id)) :cljs (.delete s id)))
(defn oset-get [s id] #?(:clj (.get ^java.util.LinkedHashMap s id) :cljs (.get s id)))
(defn oset-count [s] #?(:clj (.size ^java.util.LinkedHashMap s) :cljs (.-size s)))
(defn oset-vals "A snapshot vector, in insertion order." [s]
  #?(:clj (vec (.values ^java.util.LinkedHashMap s)) :cljs (vec (es6-iterator-seq (.values s)))))
(defn oset-copy [s] #?(:clj (java.util.LinkedHashMap. ^java.util.Map s) :cljs (js/Map. s)))

(defn mcopy "A shallow copy of a host map." [m]
  #?(:clj (cond (instance? java.util.IdentityHashMap m) (java.util.IdentityHashMap. ^java.util.Map m)
                (instance? java.util.LinkedHashMap m) (java.util.LinkedHashMap. ^java.util.Map m)
                :else (java.util.HashMap. ^java.util.Map m))
     :cljs (js/Map. m)))
(defn lcopy "A shallow copy of a list." [l] #?(:clj (java.util.ArrayList. ^java.util.Collection l) :cljs (.slice l)))
(defn dcopy "A shallow copy of a deque." [q] #?(:clj (java.util.ArrayDeque. ^java.util.Collection q) :cljs (.slice q)))

(defn now-ms [] #?(:clj (System/currentTimeMillis) :cljs (.now js/Date)))
