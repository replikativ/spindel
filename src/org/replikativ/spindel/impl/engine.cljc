(ns ^:no-doc org.replikativ.spindel.impl.engine
  "The world runtime, layer 1 core (docs/engine-spec.md). The public API is
   the facade `org.replikativ.spindel.core`; its error and marker keywords
   keep that namespace (`:org.replikativ.spindel.core/...`).

   Scope so far: sources (signal, cell), computations, tasks with run scopes
   and structured cancellation, observe, pins, host waits, Rule R by
   retention counts.

   One world executes one slice at a time (D0). Every host entry takes the
   world gate, performs its transition, then drains: task starts,
   resumptions, eligible dispatches and Rule R, until nothing is left. Host
   callbacks run between items within the same bounded turns."
  (:refer-clojure :exclude [await atom])
  ;; The public keywords are spelled out, not aliased through `:as-alias`:
  ;; ClojureScript's macro autoloading copies an `:as-alias` of a namespace
  ;; with macros (the facade) into `:require-macros` and refuses the duplicate.
  (:require #?(:jolt [jolt.host :as jh])
            [org.replikativ.spindel.impl.rows :as rw
             #?@(:clj [:refer [g gm s! gl alist acount anth aadd! apop! aput! aclear! acopy]])]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.host :as hs]
            [replikativ.logging :as log]
            [org.replikativ.spindel.impl.lifetime :as lt]
            #?(:clj [org.replikativ.spindel.compiler :as compiler])
            [is.simm.partial-cps.runtime :as pr]
            #?(:clj [is.simm.partial-cps.ioc :as ioc])
            #?(:clj [org.replikativ.spindel.impl.cps :as ms]))
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.rows :refer [g gm s! gl alist acount anth aadd! apop! aput! aclear! acopy]]
                            [org.replikativ.spindel.impl.engine :refer [gated hgate commit! receipt-commit! rv ingress-body]])))

#?(:clj (set! *warn-on-reflection* true))

(declare create-source-top-host! current-world selected-world row-of row-view-of world-of require-handle cancel-resource! resource-ack! demand! settle! pending-zero! rule-r! complete! validate!
         deliver-observe! cancel! finish-task! request-atom-sweep! finish-metadata! maybe-finish-token!
         host-released? router-transition! router-backstop! remove-router! pk)
#?(:clj (declare value))

;; ---------------------------------------------------------------------------
;; Engine conditions (the error contract): every error the engine makes
;; carries `:type` (`:org.replikativ.spindel.core/...`) and is registered,
;; when made, with its kind in `impl.host`'s identity registry
;; (`hs/engine-made!`, a weak identity map on both platforms). Callers
;; inside spindel classify by that registry (`hs/condition?`), never by
;; class, interface or data: a user exception carrying the same keys is
;; never mistaken for one. The verification journal recognizes the
;; cancelled and closed signals (the control channel) and the lexical
;; cleanup-failure wrapper (Z#66) the same way (§11.4).

#?(:cljs
   (defn- traceless-ex-info
     "ExceptionInfo copies `.stack` from a new Error, which makes V8 capture
      and format the frames; the limit is 0 only while this one is made (its
      `.stack` is the header line)."
     [msg data]
     (let [limit (.-stackTraceLimit js/Error)]
       (set! (.-stackTraceLimit js/Error) 0)
       (try (ex-info msg data)
            (finally (set! (.-stackTraceLimit js/Error) limit))))))

#?(:clj (def ^:private empty-stack-trace (make-array StackTraceElement 0)))

(defn- control-ex
  "An engine control signal (cancelled, closed, released, sealed, forked,
   unborn): an ExceptionInfo without a stack trace. It is a signal, not a
   fault, and the engine makes one per affected entity: a trace each cost
   ~1.5 KB per retained row (foerster: ~150 MB)."
  [msg data]
  #?(:clj (let [^Throwable e (ex-info msg data)]
            ;; An empty trace also drops Jolt's saved continuation.
            (.setStackTrace e empty-stack-trace)
            e)
     :cljs (traceless-ex-info msg data)))

(defn ^:no-doc cancelled-ex
  "The error a cancelled entity's creditors and cleanup slices receive."
  [reason]
  (hs/engine-made! (control-ex "cancelled" {:type :org.replikativ.spindel.core/cancelled :reason reason}) :cancelled))

(defn ^:no-doc cancelled?
  "Whether `t` is a cancellation, of any `:reason`: its `:type` (a caller's
   classification; the engine decides by provenance)."
  [t]
  (= :org.replikativ.spindel.core/cancelled (:type (ex-data t))))

(defn ^:no-doc closed-ex
  "The error a waiter on a closed source without a value receives (Z#53)."
  ([] (closed-ex nil))
  ([arm-index]
   (hs/engine-made! (control-ex "source closed"
                                (cond-> {:type :org.replikativ.spindel.core/closed}
                                  (some? arm-index) (assoc :arm-index arm-index)))
                    :closed)))

(defn ^:no-doc released-ex
  "The refusal of an operation on a released world or handle. With `msg`,
   `data` and `cause`: a released error with diagnostic data (fork!'s
   unpublished child, `:child`)."
  ([] (hs/engine-made! (control-ex "world released" {:type :org.replikativ.spindel.core/released}) :released))
  ([msg data cause] (hs/engine-made! (ex-info msg (assoc data :type :org.replikativ.spindel.core/released) cause) :released)))

(defn ^:no-doc sealed-ex
  "The refusal of a host change or admission to a sealed world."
  []
  (hs/engine-made! (control-ex "world sealed" {:type :org.replikativ.spindel.core/sealed}) :sealed))

(defn ^:no-doc unborn-ex
  "The refusal of a host operation on an instance before `activate!`."
  []
  (hs/engine-made! (control-ex "instance not activated: only writes before activate! (S3)" {:type :org.replikativ.spindel.core/unborn}) :unborn))

(defn ^:no-doc forked-ex
  "The error a resource or wait without a counterpart in this fork receives."
  []
  (hs/engine-made! (control-ex "forked" {:type :org.replikativ.spindel.core/forked :fork-local? false}) :forked))

(defn ^:no-doc forked-local-ex
  "The error a waiter on a task retired in a fork receives (Z#77)."
  []
  (hs/engine-made! (control-ex "forked" {:type :org.replikativ.spindel.core/forked :fork-local? true}) :forked))

(defn ^:no-doc invalid-ex
  "A misuse refusal: `:reason` from the documented set (or the operation,
   for a wrong kind), `data` its diagnostic keys."
  ([reason msg] (hs/engine-made! (ex-info msg {:type :org.replikativ.spindel.core/invalid :reason reason}) :invalid))
  ([reason msg data] (hs/engine-made! (ex-info msg (assoc data :type :org.replikativ.spindel.core/invalid :reason reason)) :invalid)))

(defn- frozen-ex
  "S1: the refusal of a change to a savepoint basis (a `:frozen` misuse to
   callers, kind `:frozen` in the registry)."
  []
  (hs/engine-made! (ex-info "a savepoint basis is frozen: it is only forked (instantiate, consume)"
                            {:type :org.replikativ.spindel.core/invalid :reason :frozen})
                   :frozen))

(defn ^:no-doc unsafe-transducer-ex
  "The refusal of a non-Stage where a Stage is required, or of a non-seqable
   expansion."
  [msg data]
  (hs/engine-made! (ex-info msg (assoc data :type :org.replikativ.spindel.core/unsafe-transducer)) :unsafe-transducer))

(defn- lexical-failure
  "Z#66: the error that carries a body failure (its cause) and the cleanup
   failures after it (`:failures`)."
  [failures cause]
  (hs/engine-made! (ex-info "lexical cleanup failed" {:type :org.replikativ.spindel.core/cleanup-failed :failures failures} cause) :lexical))

(defn- control-id
  "§11.4 control channel: 1 for an engine cancelled signal, 2 for an engine
   closed signal, else nil. Decided by provenance (`hs/engine-kind`): the
   value itself is not read."
  [x]
  ;; `=` on the registered kind (an engine keyword or nil): CLJS keywords
  ;; are not interned objects
  (let [k (hs/engine-kind x)]
    (cond (= k :cancelled) 1 (= k :closed) 2)))

(defn- lexical-failure?
  "Whether `x` is the engine's lexical failure wrapper (provenance; not read)."
  [x]
  (hs/condition? x :lexical))

;; ---------------------------------------------------------------------------
;; Execution context: the world being processed and the run holding the slice
;; on this thread (B6: continuations close over no engine object; F1: rows
;; hold no pointer to a world, the world is the one being processed).

;; named context slots (the others are numbered at their uses below)
(def ^:private ^:const ctx-depth
  "slot: the dispatch depth (`dispatching`)" 8)
(def ^:private ^:const ctx-batches
  "slot: the merge batches active on this thread (§3.1)" 9)
(def ^:private ^:const ctx-installs
  "slot: the table installations this thread is computing (§3.1)" 10)

#?(:clj (def ^:no-doc ^ThreadLocal ctx-tl (ThreadLocal.))
   ;; slot 3 (CLJS): the running slice's outer values of the vars it binds
   :cljs (def ^:no-doc ctx-cell (doto (object-array 11) (aset 2 0) (aset ctx-depth 0))))

;; JVM: the hot leaf helpers below carry `:inline`, so their call sites
;; compile to the body instead of a Var deref and an IFn call (tiered C1 code
;; does not inline across Vars). Expansions bind each argument once, in
;; argument order, and those of public fns name public vars only. A fn that
;; tests replace with `with-redefs` (fault injection) must not be inlined.
#?(:clj (defn ^:no-doc ctx-init!
          "The thread's execution context, made on its first use."
          ^objects []
          (let [c (object-array 11)] (aset c 2 (num 0)) (aset c ctx-depth (num 0)) (.set ctx-tl c) c)))

#?(:clj (defn- ctx-form []
          (let [c (gensym "c")]
            `(let [~c (.get ctx-tl)] (if (nil? ~c) (ctx-init!) ~(with-meta c {:tag 'objects}))))))

;; slot 3 (JVM): true while the thread runs no inline turns (D, H2)
;; slot 4: the outermost world this thread entered
;; slot 5: second gates of two-world items this thread holds (count or nil)
;; slot 6: [world run] pairs for slices interrupted by a watch or entry
;; into another world on this thread (D0)
;; slot 7: the depth-first await worklist on this thread, scoped to its world
;; slot 8 (`ctx-depth`): the dispatch depth: how many engine-invoked user
;; functions this thread is inside (`dispatching`, §5.0)
;; slot 9 (`ctx-batches`): the merge batches active on this thread,
;; [parent deferred] pairs, one per parent, the outermost (§3.1)
;; slot 10 (`ctx-installs`): the table installations this thread is
;; computing, [storage flag] pairs, innermost first (§3.1, `install!`)
(defn- ctx #?(:clj {:inline (fn [] (ctx-form))})
  ^objects []
  #?(:clj (let [c (.get ctx-tl)]
            (if (nil? c) (ctx-init!) c))
     :cljs ctx-cell))

(defn- processing-run*
  ;; The run this thread is processing (engine call sites only).
  #?(:clj {:inline (fn [] `(aget ~(ctx-form) 1))})
  [] (aget (ctx) 1))

(defn ^:no-doc in-run?
  "Whether this thread is running a body slice now."
  [] (some? (aget (ctx) 1)))
(defn- set-active! #?(:clj {:inline (fn [r] `(let [r# ~r] (aset (ctx) 1 r#)))})
  [r] (aset (ctx) 1 r))

(defn- interrupted-slice? [w]
  (loop [slices (aget (ctx) 6)]
    (if slices
      (if (identical? w (nth (first slices) 0)) true (recur (next slices)))
      false)))

(defn- remember-slice! [^objects c w]
  (let [r (aget c 1)
        slices (aget c 6)]
    ;; A nested host item can still see the already interrupted run. Only a
    ;; new slice adds a pair, in the world where that slice was executing.
    (when (and r (g r rw/R-SLICE) (not (identical? r (second (first slices)))))
      (aset c 6 (cons [w r] slices)))))

(defn- nested-entry-state! [^objects c prev]
  (let [saved [prev (aget c 6)]]
    (remember-slice! c prev)
    saved))

(defn ^:no-doc dispatching
  "Calls `(f)`, user code the engine invokes, inside engine dispatch (§5.0):
   the thread's dispatch depth is raised for the call and restored to its
   previous value however it ends. Code that runs synchronously inside it
   (a direct executor's task, a synchronous host call) inherits it."
  [f]
  (let [c (ctx) prev (aget c ctx-depth)]
    (aset c ctx-depth (#?(:clj num :cljs identity) (inc (long prev))))
    (try (f) (finally (aset c ctx-depth prev)))))

(defn- processing-world*
  ;; Engine call sites only: the public `processing-world` stays an ordinary
  ;; var.
  #?(:clj {:inline (fn [] `(aget ~(ctx-form) 0))})
  [] (aget (ctx) 0))

(defn ^:no-doc processing-world
  "The world this thread is processing, or nil. Unlike `current-world` it
   ignores `*world*`: it is the world whose gate the thread holds."
  [] (aget (ctx) 0))

(defn- enter-world!
  "Makes `w` the processed world; returns the saved state for `leave-world!`.
   The first entry also records `w` as the thread's outermost world."
  #?(:clj {:inline (fn [w] `(let [w# ~w c# (ctx) prev# (aget c# 0)]
                              (aset c# 0 w#)
                              (if prev# (nested-entry-state! c# prev#)
                                  (do (aset c# 4 w#) nil))))})
  [w]
  (let [c (ctx) prev (aget c 0)]
    (aset c 0 w)
    (if prev (nested-entry-state! c prev) (do (aset c 4 w) nil))))

(defn- leave-world! #?(:clj {:inline (fn [saved] `(let [s# ~saved c# (ctx)]
                                                    (if s#
                                                      (do (aset c# 0 (nth s# 0)) (aset c# 6 (nth s# 1)))
                                                      (do (aset c# 0 nil) (aset c# 4 nil)))))})
  [saved]
  (let [c (ctx)]
    (if saved
      (do (aset c 0 (nth saved 0)) (aset c 6 (nth saved 1)))
      (do (aset c 0 nil) (aset c 4 nil)))))

(defn- nested-entry?
  "Whether this thread processes its current world inside another world's
   entry (a host operation from that world's callback or item), or holds the
   second gate of a two-world item (code run under both gates: a resolver, a
   watch fired by the merge's writes)."
  []
  (let [c (ctx)] (or (not (identical? (aget c 4) (aget c 0))) (some? (aget c 5)))))

;; test builds (rows/check-writes?): s! checks rows against this epoch
(vreset! rw/processed-epoch (fn [] (when-let [w (processing-world*)] (aget ^objects w rw/W-EPOCH))))

;; Dynamic bindings belong to the run, not to the thread that runs a slice.
;; A run starts from its creator's frame (C-BIND, or the task's at spawn);
;; slice! installs R-BIND and saves the thread's frame back into it, so a
;; `binding` that spans an effect pushes and pops on the run's own frame
;; whichever thread runs each slice, and nothing leaks in or out. A fork
;; copies the run, hence its frame.
;;
;; CLJS has no thread frames: a frame is a map key -> [getter setter value]
;; of the vars the run binds (nil when none). A body `binding` adds entries
;; (push-bindings!), slice! sets the run's vars and restores the globals
;; after, reading the values back. Host-level bindings reach a creation only
;; for vars declared with `convey`.

#?(:cljs (def ^:private conveyed (volatile! {})))   ; key -> [getter setter]

(defn ^:no-doc register-conveyed!
  "CLJS: host-level bindings of the var behind `getter`/`setter` reach the
   tasks and computations created under them (use the `convey` macro)."
  [k getter setter]
  #?(:cljs (vswap! conveyed assoc k [getter setter]))
  nil)

#?(:cljs
   (defn- read-back
     "Frame `m` with each var's current value (the run's vars are installed)."
     [m]
     (when m
       (persistent! (reduce-kv (fn [acc k [gt st]] (assoc! acc k [gt st (gt)])) (transient {}) m)))))

(defn- thread-frame
  "The binding frame a creation (or a fork of the running run) starts from."
  []
  #?(:clj (clojure.lang.Var/getThreadBindingFrame)
     :cljs (if-let [r (processing-run*)]
             (read-back (g r rw/R-BIND))
             (let [m @conveyed]
               (when (seq m) (reduce-kv (fn [acc k [gt st]] (assoc acc k [gt st (gt)])) {} m))))))

#?(:cljs
   (defn- install-bindings!
     "Sets frame `m`'s vars, recording their outer values in the slice table `t`."
     [m t]
     (reduce-kv (fn [_ k [gt st v]]
                  (when-not (contains? @t k) (vswap! t assoc k [st (gt)]))
                  (st v))
                nil m)))

(def ^:private ^:dynamic *initializing-instance* false)

#?(:clj (def ^:private ^java.util.concurrent.atomic.AtomicInteger instance-initializers
          (java.util.concurrent.atomic.AtomicInteger.)))

(defn- prohibit-initializer-reentry!
  #?(:clj {:inline (fn [] `(when (and (pos? (.get instance-initializers)) *initializing-instance*)
                             (throw (invalid-ex :init-state "instance initializers must be pure"))))})
  []
  ;; A JVM Var keeps checking the binding frame after its first binding.
  ;; Skip that lookup when there is no initializer in progress.
  (when #?(:clj (and (pos? (.get instance-initializers)) *initializing-instance*)
           :cljs *initializing-instance*)
    (throw (invalid-ex :init-state "instance initializers must be pure"))))

(defn- with-instance-initializer [f x]
  #?(:clj (do (.incrementAndGet instance-initializers)
              (try (binding [*initializing-instance* true] (f x))
                   (finally (.decrementAndGet instance-initializers))))
     :cljs (binding [*initializing-instance* true] (f x))))

(declare require-body! admit-host-domain! intern-identity! intern-handle! verify-stamp! handle-event!)

(defn ^:no-doc push-bindings!
  "CLJS body `binding` (B10): binds `entries` [[k getter setter value] ...]
   in the running run. Returns what `pop-bindings!` restores."
  [entries]
  (require-body!)
  #?(:clj (throw (invalid-ex :invariant "push-bindings! is CLJS only"))
     :cljs (let [r (processing-run*)
                 olds (mapv (fn [[_ gt]] (gt)) entries)
                 prev (when r (g r rw/R-BIND))]
             (when r
               (let [c (ctx)
                     t (or (aget c 3) (let [t (volatile! {})] (aset c 3 t) t))]
                 (doseq [[k gt st] entries]
                   (when-not (contains? @t k) (vswap! t assoc k [st (gt)]))))
               (s! r rw/R-BIND
                   (reduce (fn [m [k gt st v]] (assoc m k [gt st v])) (or prev {}) entries)))
             (doseq [[_ _ st v] entries] (st v))
             [(some? r) prev olds entries])))

(defn ^:no-doc pop-bindings!
  "CLJS: leaves a body `binding` (push-bindings!)."
  [[in-run? prev olds entries]]
  #?(:cljs (do (dorun (map (fn [[_ _ st] o] (st o)) entries olds))
               (when in-run? (when-let [r (processing-run*)] (s! r rw/R-BIND prev)))))
  nil)

;; ---------------------------------------------------------------------------
;; World, ids, gate

(def ^:no-doc ^:dynamic *world*
  "The world host operations act on outside a body. Bind it with `with-world`
   and read it with `current-world`."
  nil)

;; The process-wide fallback of `current-world` (`set-default-world!`): held
;; strongly until replaced or cleared, consulted after every other selection.
(defonce ^:private default-world* (clojure.core/atom nil))

#?(:clj
   (defmacro ^:no-doc with-world
     "Runs `body` with `w` as the world that host operations, and the spins
      and tasks created in `body`, act on: a `binding` of `*world*`."
     [w & body]
     `(binding [*world* ~w] ~@body)))

#?(:clj
   (def ^:private frame-access
     ;; clojure.lang.Var$Frame is package-private: its constructor, its
     ;; bindings (Var -> TBox) and TOP, by reflection, once
     (delay (let [c (Class/forName "clojure.lang.Var$Frame")
                  ctor (doto (.getDeclaredConstructor c (into-array Class [clojure.lang.Associative c]))
                         (.setAccessible true))
                  bindings (doto (.getDeclaredField c "bindings") (.setAccessible true))
                  prev (doto (.getDeclaredField c "prev") (.setAccessible true))
                  top (doto (.getDeclaredField c "TOP") (.setAccessible true))]
              [ctor bindings (.get top nil) prev]))))

;; The Jolt cache follows the caller's logical thread so background work
;; cannot evict its frame. Both cache entries hold frames weakly.
#?(:jolt (def ^:private ^ThreadLocal host-frame-cache (ThreadLocal.))
   :clj (def ^:private host-frame-cache (volatile! nil)))
#?(:clj (def ^:private host-prev-cache (volatile! nil)))    ; [weak prev frame, weak stripping]

#?(:clj
   (defn- prev-plus-world
     "When frame `f` is its predecessor plus a binding of `*world*` (a host
      `(binding [*world* w] ...)` around a creation), the predecessor;
      else nil. Compares TBox identity, allocates nothing."
     [f]
     (let [[_ ^java.lang.reflect.Field bf _ ^java.lang.reflect.Field pf] @frame-access
           p (.get pf f)]
       (when p
         (let [fb (.get bf f) pb (.get bf p)]
           (when (and (not (contains? pb #'*world*))
                      (== (count fb) (inc (count pb)))
                      (reduce-kv (fn [ok k v] (if (identical? v (get fb k)) ok (reduced false))) true pb))
             p))))))

(defn- host-frame
  "The frame a creation by host code starts from: the thread's, without
   `*world*`. The run's frame lives in its row, which the world's forks and
   bases share, so it must not name the world (no engine- or layer-placed
   reference to a world in a row); inside a body the engine acts in the
   processing world anyway. JVM: the other vars keep their TBoxes (a set!
   reaches the run as before); the frame's predecessors are dropped, a body
   never pops below its run's frame. Unchanged when `*world*` is not bound;
   never nil (slice! would fall back to the thread's frame)."
  []
  #?(:jolt (let [f (thread-frame)
                 c (.get host-frame-cache)]
             (or (when (and c (identical? f (.get (aget c 0))))
                   (.get (aget c 1)))
                 (let [stripped (jh/capture-binding-frame-without #'*world*)]
                   (.set host-frame-cache
                         (object-array [(java.lang.ref.WeakReference. f)
                                        (java.lang.ref.WeakReference. stripped)]))
                   stripped)))
     :clj (let [f (thread-frame)]
            (if (nil? (.getThreadBinding ^clojure.lang.Var #'*world*))
              f
              ;; creations in a loop under one binding see one frame: the last
              ;; stripping is reused (both held weakly: the source names a world,
              ;; and the cache must not keep the host's bindings)
              (let [^objects c @host-frame-cache
                    hit (when (and c (identical? f (.get ^java.lang.ref.WeakReference (aget c 0))))
                          (.get ^java.lang.ref.WeakReference (aget c 1)))]
                (or hit
                    ;; a binding per creation makes a new frame each time, over
                    ;; the same predecessor: its stripping is the predecessor's
                    ;; bindings over TOP, cached by the predecessor
                    (when-let [p (prev-plus-world f)]
                      (let [^objects pc @host-prev-cache
                            stripped (or (when (and pc (identical? p (.get ^java.lang.ref.WeakReference (aget pc 0))))
                                           (.get ^java.lang.ref.WeakReference (aget pc 1)))
                                         (let [[^java.lang.reflect.Constructor ctor ^java.lang.reflect.Field bf top] @frame-access
                                               stripped (.newInstance ctor (object-array [(.get bf p) top]))]
                                           (vreset! host-prev-cache (object-array [(java.lang.ref.WeakReference. p)
                                                                                   (java.lang.ref.WeakReference. stripped)]))
                                           stripped))]
                        ;; f's stripping is p's: the next creation under this
                        ;; binding hits the frame cache without walking p
                        (vreset! host-frame-cache (object-array [(java.lang.ref.WeakReference. f)
                                                                 (java.lang.ref.WeakReference. stripped)]))
                        stripped))
                    (let [[^java.lang.reflect.Constructor ctor ^java.lang.reflect.Field bf top] @frame-access
                          stripped (.newInstance ctor (object-array [(dissoc (.get bf f) #'*world*) top]))]
                      (vreset! host-frame-cache (object-array [(java.lang.ref.WeakReference. f)
                                                               (java.lang.ref.WeakReference. stripped)]))
                      stripped)))))
     :cljs (thread-frame)))

(defn ^:no-doc report!
  "Reports `t` (`what` failed) on this thread. Never throws: a report is
   never part of a transition (an observer's or an isolated caller's throw
   cannot interrupt the engine through its report)."
  [what t]
  (try #?(:clj (binding [*out* *err*] (println what "failed:" t))
          :cljs (js/console.error what "failed:" t))
       (catch #?(:clj Throwable :cljs :default) _ nil))
  nil)

(defn- take-ids!
  ^long [w ^long n]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLong counter (g w rw/W-NEXT)]
            (.getAndAdd counter n))
     :cljs (let [counter (g w rw/W-NEXT) id (aget counter 0)]
             (aset counter 0 (+ id n))
             id)))

(defn- alloc-trace
  "Verify mode: the family's allocation trace (an atom of {first-id [n world-id]}, `:allocs`; ids, so
   the trace keeps no world alive), nil otherwise."
  [w]
  (when (some? (g w rw/W-LOG)) (:allocs (g w rw/W-FAMILY))))

(defn- alloc-ids!
  "Reserve an item's contiguous ids from the family counter, shared by a world
   and its forks. Returns the first id. Verify mode also records which world
   took them (`alloc-trace`), atomically with the counter: its id, or the
   first id taken when it has none yet (a world taking its own id)."
  ^long [w ^long n]
  (if-let [t (alloc-trace w)]
    (locking t
      (let [id (take-ids! w n)]
        (swap! t assoc id [n (or (g w rw/ID) id)])
        id))
    (take-ids! w n)))

(defn- alloc-world-id!
  "A fresh id for a new world (a fork, an instance) from the family counter.
   Verify mode attributes it to no world's own rows (`:world`, `alloc-trace`):
   `w` takes it outside its own items (a savepoint's basis, an instance), a
   fork whose `init-state` throws leaves it unused (§8.1 F7), and the world it
   names starts after it."
  ^long [w]
  (if-let [t (alloc-trace w)]
    (locking t
      (let [id (take-ids! w 1)]
        (swap! t assoc id [1 :world])
        id))
    (take-ids! w 1)))

(defn- alloc-id!
  "A fresh id from the family counter, shared by a world and its forks."
  ^long [w]
  (alloc-ids! w 1))

(defn- peek-id ^long [w]
  #?(:clj (let [^java.util.concurrent.atomic.AtomicLong n (g w rw/W-NEXT)] (.get n))
     :cljs (aget (g w rw/W-NEXT) 0)))

(defn ^:no-doc relative-allocations
  "Verify mode: the ids from `lo` up to the family counter that are not `w`'s
   own (`alloc-trace`): the family's other worlds' and those naming a world
   (`alloc-world-id!`), ascending; nil outside verify mode. The counter is
   read under the trace's lock, so every id below it is recorded."
  [w lo]
  (when-let [t (alloc-trace w)]
    (locking t
      (let [hi (peek-id w)
            m @t
            start (or (some-> (first (rsubseq m <= lo)) key) lo)]
        (vec (for [[id [n o]] (subseq m >= start)
                   :while (< id hi)
                   :when (not= o (g w rw/ID))
                   v (range id (+ id n))
                   :when (and (>= v lo) (< v hi))]
               v))))))

(defn- register! [w row]
  (when-let [reg (g w rw/W-REG)]
    (hs/mput! reg (g row rw/ID) row))
  row)

(defn- unregister!
  "`row` leaves `w` (Rule R, a retired resource). A debtor row (computation,
   task, source, resource) is marked removed in every mode, so a handle that
   still names it refuses it (`unremoved-row`); the verify registry drops it."
  [w row]
  (when-let [reg (g w rw/W-REG)]
    (hs/mdel! reg (g row rw/ID)))
  (let [t (long (g row rw/TYPE))]
    (when (or (== t rw/T-COMP) (== t rw/T-TASK) (== t rw/T-SOURCE) (== t rw/T-RES) (== t rw/T-ROUTER))
      (s! row rw/REMOVED true)))
  nil)

(defn- gone?
  "Whether Rule R already removed `row` (known only with the verification
   registry). After T21 revoked the handles, a finalizer may still hold one
   to a row nothing retains: its write, delivery, post, release or close
   (Z#40) reaches nobody and is not an item of the log."
  [w row]
  (when-let [reg (g w rw/W-REG)]
    (nil? (hs/mget reg (g row rw/ID)))))

(defn- new-scope [w id kind parent]
  (let [s (rw/new-row (g w rw/W-EPOCH) (g w rw/ID) rw/S-SIZE)]
    (s! s rw/TYPE rw/T-SCOPE)
    (s! s rw/ID id)
    (s! s rw/S-PARENT parent)
    (s! s rw/S-KIND kind)
    (s! s rw/S-WORLD (g w rw/W-FAMILY))     ; its world family (forks share it)
    (s! s rw/S-OPEN true)
    (s! s rw/S-TASKS (hs/oset))
    (s! s rw/S-CHILDREN (alist))
    (when parent (aadd! (gm parent rw/S-CHILDREN) s))
    (register! w s)))

;; Option maps (Q2). Every entry point that takes options checks them
;; before it submits anything.

(defn ^:no-doc options
  "Q2: the options map `opts` of the entry point `op`, checked before any
   submission, in one pass that also drops its nil-valued keys (nil means
   omitted); `opts` itself when none is nil. Throws
   `:org.replikativ.spindel.core/invalid` for a non-map (`:reason op`,
   `:expected :map`), a key outside `known`
   (`:reason :unknown-option`, `:op`, `:key`) and, on CLJS, a non-nil key
   of `jvm-only` (`:reason` the key). `known` includes `jvm-only`."
  ([op known opts] (options op known #{} opts))
  ([op known jvm-only opts]
   (cond
     (nil? opts) nil
     (not (map? opts))
     (throw (invalid-ex op (str (name op) ": options must be a map") {:expected :map}))
     :else
     (reduce-kv (fn [m k v]
                  (cond
                    (not (contains? known k))
                    (throw (invalid-ex :unknown-option (str (name op) ": unknown option " (pr-str k)) {:op op :key k}))
                    (nil? v) (dissoc m k)
                    #?@(:cljs [(contains? jvm-only k)
                               (throw (invalid-ex k (str (name op) ": option " (pr-str k) " is JVM-only") {:op op :key k}))])
                    :else m))
                opts opts))))

(defn- option-error
  "The refusal `options` throws for `opts`, or nil: a body effect delivers
   it to its run."
  [op known jvm-only opts]
  (try (options op known jvm-only opts) nil
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e e)))

;; A turn's time slice (H2). JS: 5 ms, so a long drain yields to paint and
;; input. JVM: none by default; the drainer runs on its own thread, and the
;; clock read per unit cost 2-7% in the quickbench graphs.
(def ^:private default-slice-ms #?(:clj nil :cljs 5))

#?(:cljs
   (defn- printable-world!
     "A world prints as #world[id] (§3). Printed as the array it is, it would
      walk its state, which reaches the world. The JVM prints the array as
      an #object without its elements."
     [w]
     (specify! w IPrintWithWriter
               (-pr-writer [this wr _] (-write wr (str "#world[" (aget this rw/ID) "]"))))))

(defn- world*
  [{:keys [verify? verify-rows? hook inline? budget slice-ms executor]
    :or {inline? true budget 4096 slice-ms default-slice-ms}}]
  #?(:clj (when (and (instance? java.util.concurrent.ThreadPoolExecutor executor)
                     (instance? java.util.concurrent.ThreadPoolExecutor$CallerRunsPolicy
                                (.getRejectedExecutionHandler ^java.util.concurrent.ThreadPoolExecutor executor)))
            (throw (invalid-ex :executor "world: a CallerRunsPolicy executor would run submissions on the caller (H2)"))))
  (prohibit-initializer-reentry!)
  (let [w #?(:clj (rw/new-row nil nil rw/W-SIZE) :cljs (printable-world! (rw/new-row nil nil rw/W-SIZE)))
        next #?(:clj (java.util.concurrent.atomic.AtomicLong. 1)
                :cljs (doto (long-array 1) (aset 0 1)))]
    (s! w rw/TYPE rw/T-WORLD)
    (s! w rw/W-LOCK (hs/lock))
    (s! w rw/W-NEXT next)
    (s! w rw/W-READY (alist))
    (s! w rw/W-RESUME (alist))
    (s! w rw/W-START (alist))
    (s! w rw/W-CLEANUP (alist))
    (s! w rw/W-DRAINING false)
    (s! w rw/W-RQ (alist))
    (s! w rw/W-PURPLE (alist))
    (s! w rw/W-PINS (hs/vmap))
    (s! w rw/W-CALLBACKS (alist))
    (s! w rw/W-INGRESS (hs/mpsc))
    (s! w rw/W-SCHEDULED (hs/aref))
    (s! w rw/W-SEALED (hs/flag false))
    (s! w rw/W-ADMITTING (hs/kids))
    (s! w rw/W-SUBMITTING (hs/submissions))
    (s! w rw/W-COMPLETE-SUBS (clojure.core/atom []))
    (s! w rw/W-EXEC (or executor (hs/executor)))
    (s! w rw/W-INLINE (boolean inline?))
    (s! w rw/W-BUDGET (long budget))
    (s! w rw/W-SLICE (hs/ms->ticks slice-ms))
    (s! w rw/W-ROOTS (hs/lmap))
    (s! w rw/W-RELEASED false)
    (s! w rw/W-UNBORN false)
    (s! w rw/W-AFTER (alist))
    (s! w rw/W-STATE {})
    (s! w rw/W-ATOMS {})
    (s! w rw/W-FAMILY (cond-> (lt/family)
                        verify? (assoc :owner-events (clojure.core/atom []) :close-events (clojure.core/atom [])
                                       ;; §4.4 evidence: handle events, stamped from one counter
                                       :handle-events (clojure.core/atom [])
                                       ;; their identities (`intern-handle!`), apart from the
                                       ;; journal's interner: a handle made or probed on a host
                                       ;; thread must not shift the journal's identity numbers
                                       :handle-ids [(hs/weak-id-map)
                                                    #?(:clj (java.util.concurrent.atomic.AtomicLong. 0) :cljs (volatile! 0))]
                                       :stamps #?(:clj (java.util.concurrent.atomic.AtomicLong. 0) :cljs (volatile! 0))
                                       ;; F7 evidence: which world took each id of the shared counter
                                       :allocs (clojure.core/atom (sorted-map)))))
    (s! w rw/W-ANCHOR (object-array [w (g w rw/W-FAMILY)]))
    (s! w rw/W-WATCHES (lt/index))
    (s! w rw/W-SWEEP-GEN 0)
    (s! w rw/W-SWEEP-PENDING (hs/flag false))
    (s! w rw/W-META-CLOSED false)
    (s! w rw/W-RUNS 0)                       ; C1 W1; run rows, kids, subscriptions and
    (s! w rw/W-COMPLETE false)               ; the outstanding set are made on first use
    (when (or verify? verify-rows?)
      (s! w rw/W-REG (hs/lmap)))
    (when verify?
      (s! w rw/W-LOG (alist))
       ;; intern-identity!: [strong weak counter], shared by the family's
       ;; forks; IDs start after 1 and 2 (the model's cancelled and closed)
      (s! w rw/W-INTERN #?(:clj [(java.util.concurrent.ConcurrentHashMap.) (hs/weak-id-map)
                                 (java.util.concurrent.atomic.AtomicLong. 2)]
                           :cljs [(js/Map.) (hs/weak-id-map) (volatile! 2)]))
      (s! w rw/W-HOOK hook))
    ;; §4.4 evidence: the family's identity, which a :lineage refusal names
    (when verify?
      (swap! (:handle-events (g w rw/W-FAMILY)) conj [:h-family (intern-handle! (g w rw/W-FAMILY) (g w rw/W-FAMILY))]))
    (let [id (alloc-ids! w 2)]
      (s! w rw/ID id)
      (s! w rw/W-EPOCH (rw/epoch id 0 (g w rw/W-FAMILY)))
      (s! w rw/W-ROOT (new-scope w (inc id) :root nil)))
    (lt/register-world! (g w rw/W-FAMILY) w (g w rw/ID) (g w rw/W-WATCHES) 0 request-atom-sweep!)
    w))

;; Internal verification options of `world`, not part of its contract:
;; `:verify? true` keeps an id->row registry and a commit log (tests and the
;; formal oracle); `:hook` runs after every commit in verify mode. Forks and
;; savepoint instances inherit them.

(defn ^:no-doc world
  "A new world. `:verify-rows? true` keeps an id->row registry for
   diagnostics (row counts in `diagnostics/census`); forks and savepoint
   instances inherit it. A turn ends after `:budget`
   units (ingress items, slices and host callbacks, one unit each) or,
   checked between units, once `:slice-ms` milliseconds have passed (H2;
   0: no time slice; default 5 on JS, none on the JVM). `:executor` (JVM)
   runs the world's drainer, default offloads and op starts; it must run
   every submission asynchronously, never on the submitting thread's stack
   (H2). Runtime detection covers the drainer only: a pool with a
   CallerRunsPolicy is refused here, and a drainer started on the
   submitting thread inside `execute` is moved to a fresh thread while the
   submission throws `:org.replikativ.spindel.core/invalid :executor`; offloads and op starts
   run in `execute`, or an executor that waits for its submissions, are not
   detected. Capacity (H2): work that waits for this world's progress
   (after-gate callbacks, an offload function, also on a direct `:pool`)
   must not occupy a worker the next drain needs; a single-worker executor
   leaves no worker for it, the default (a virtual thread per submission)
   always does. Options are `:budget`, `:slice-ms`, `:inline?`,
   `:executor` (JVM only; refused on CLJS with `:reason :executor`) and
   `:verify-rows?`; an unknown key is refused before the world is made, a
   key given as nil is omitted."
  ([] (world {}))
  ([opts]
   (world* (options :world #{:budget :slice-ms :inline? :executor :verify-rows? :verify? :hook}
                    #{:executor} opts))))

(declare handoff! unlock-gate!)

(defn- atom-maintenance!
  "Metadata only: no ingress, dormant activation, engine drain or callbacks.
   Like every holder of the gate, it hands off after releasing it (H2)."
  [w]
  (let [lk (g w rw/W-LOCK)]
    (if (hs/try-lock! lk)
      (do
        (try
          ;; Reset before reading generation/scanning: a new request now queues
          ;; a second pass, while a request before reset is covered by this one.
          (hs/flag-set! (g w rw/W-SWEEP-PENDING) false)
          (let [generation (lt/generation (g w rw/W-FAMILY))]
            (when-not (g w rw/W-META-CLOSED)
              (s! w rw/W-ATOMS
                  (persistent!
                   (reduce-kv (fn [m id entry]
                                (if (hs/deref-weak (first entry)) (assoc! m id entry) m))
                              (transient {}) (g w rw/W-ATOMS)))))
            (s! w rw/W-SWEEP-GEN generation))
          (finally (unlock-gate! w lk))))
      ;; A busy gate cannot lose the pending request. The dedicated scheduler
      ;; is asynchronous even when the world's application executor is inline.
      (hs/metadata-later! #(atom-maintenance! w) 1))))

(defn- request-atom-sweep! [w]
  (when (and (not (g w rw/W-META-CLOSED))
             (hs/flag-cas! (g w rw/W-SWEEP-PENDING) false true))
    (try (hs/metadata-later! #(atom-maintenance! w))
         (catch #?(:clj Throwable :cljs :default) t
           ;; nothing was scheduled: a later request must not find it pending
           (hs/flag-set! (g w rw/W-SWEEP-PENDING) false)
           (throw t)))))

(declare host!)

#?(:clj
   (defmacro ^:no-doc gated
     "H1: runs `body` as a host item of world `w`: directly when this thread
      already holds the world (a slice or a callback), else enqueued and
      processed per H2. Returns the body's value when it ran before return."
     [w & body]
     `(host! ~w (fn [] ~@body))))

(declare handle-op!)

#?(:clj
   (defmacro ^:no-doc hgate
     "`gated` for operation `op` on handle `h` (§5.0, `handle-op!`): on a
      handle whose creating item has not run, nothing runs inline. `op` nil:
      a withdrawal, never refused."
     [op h w & body]
     `(handle-op! ~op ~h ~w (fn [] ~@body))))

(defn- lexical-parts
  "The engine-owned fields of the engine's lexical failure wrapper `x`:
   [cause failures]. Only called on a registered wrapper, whose data map and
   cause the engine set (no user method runs)."
  [x]
  [(ex-cause x) (:failures (ex-data x))])

#?(:clj
   (defmacro ^:no-doc rv
     "M5: the world's view of the row a reference names (m5 design v3). An
      owned row is itself; others resolve through the world's forward map
      (stage 1b). Non-rows (callbacks, nil) pass through."
     [w x]
     (let [r (with-meta (gensym "r") {:tag 'objects})
           o (gensym "o")
           ww (with-meta (gensym "w") {:tag 'objects})
           h (with-meta (gensym "h") {:tag 'objects})
           i (gensym "i")
           cljs? (rw/cljs? &env)
           arr? (fn [v] (if cljs? `(cljs.core/array? ~v) `(instance? ~(symbol "[Ljava.lang.Object;") ~v)))
           ;; path compression: a reference read from a field of an owned row,
           ;; or from a list, is written back resolved, so later reads in this
           ;; world take the fast path (lists reached through owned rows and
           ;; world queues are this world's copies)
           field? (and (seq? x) (= 'g (first x)) (= 3 (count x)))
           elem? (and (seq? x) (= 'anth (first x)) (= 3 (count x)))
           slow (fn [write-back]
                  `(let [c# (resolve-row ~ww ~r)] ~write-back c#))]
       (cond
         field?
         `(let [~h ~(second x) ~o (aget ~h ~(nth x 2))]
            (if ~(arr? o)
              (let [~r ~o ~ww ~w]
                (if (identical? (aget ~r (unchecked-dec-int (alength ~r))) (aget ~ww rw/W-EPOCH))
                  ~r
                  (let [c# (resolve-row ~ww ~r)]
                    (when (identical? (aget ~h (unchecked-dec-int (alength ~h))) (aget ~ww rw/W-EPOCH))
                      (aset ~h ~(nth x 2) c#))
                    c#)))
              ~o))
         elem?
         `(let [l# ~(second x) ~i ~(nth x 2) ~o (anth l# ~i)]
            (if ~(arr? o)
              (let [~r ~o ~ww ~w]
                (if (identical? (aget ~r (unchecked-dec-int (alength ~r))) (aget ~ww rw/W-EPOCH))
                  ~r
                  (let [c# (resolve-row ~ww ~r)] (when-not (identical? c# ~r) (aput! l# ~i c#)) c#)))
              ~o))
         :else
         `(let [~o ~x]
            (if ~(arr? o)
              (let [~r ~o ~ww ~w]
                (if (identical? (aget ~r (unchecked-dec-int (alength ~r))) (aget ~ww rw/W-EPOCH))
                  ~r
                  (resolve-row ~ww ~r)))
              ~o))))))

(declare own-copy!)

(declare lineage-ex copy-containers!)

;; --- MVCC fork tokens (fork-memory design §2.1, §2.6, §7) -----------------------
;; A fork's token holds a cell `[ordinal state rows owner]`, also listed (in
;; ordinal order) by the owner: state :live, :shared or :dead; `rows` is an
;; identity set of the owner's rows with a saved version this fork is
;; responsible for: the version whose range holds the cell's ordinal, while
;; the cell is the newest live one in that range (a row's version ranges are
;; disjoint, so a cell is responsible for at most one version per row);
;; `owner` is the owner world, weakly. A cell dies when its token is collected
;; (Cleaner) or its fork finishes unshared; then the owner prunes exactly those
;; rows and hands each one's covering version, if a live fork still reads it,
;; to the newest live cell in its range. So the index holds at most one entry
;; per saved version.

(declare internal!)

(defn- cell-ordinal ^long [^objects c] (long (aget c 0)))
;; :pruned: the owner has pruned the cell (it is out of the owner's list).
;; A :dead cell's prune is still queued.
(defn- cell-live? [^objects c] (let [st (aget c 1)] (not (or (= :dead st) (= :pruned st)))))

(defn- first-at-least
  "Index of the first cell in `l` with ordinal >= a."
  ^long [l ^long a]
  (loop [lo 0 hi (acount l)]
    (if (< lo hi)
      (let [mid (quot (+ lo hi) 2)]
        (if (< (cell-ordinal (anth l mid)) a) (recur (inc mid) hi) (recur lo mid)))
      lo)))

(defn- live-token-in?
  "Whether a fork of `w` with an ordinal in [a, b] is still alive."
  [w ^long a ^long b]
  (when-let [l (g w rw/W-TOKENS)]
    (when (<= a b)
      (loop [i (first-at-least l a)]
        (when (< i (acount l))
          (let [c (anth l i)]
            (when (<= (cell-ordinal c) b)
              (if (cell-live? c) true (recur (inc i))))))))))

(defn- newest-live-cell
  "The cell of the newest live fork of `w` with an ordinal in [a, b]."
  [w ^long a ^long b]
  (when-let [l (g w rw/W-TOKENS)]
    (when (<= a b)
      (loop [i (dec (first-at-least l (inc b)))]
        (when (>= i 0)
          (let [c (anth l i)]
            (when (>= (cell-ordinal c) a)
              (if (cell-live? c) c (recur (dec i))))))))))

(defn- list-row!
  "Cell `c` becomes responsible for a version of row `r` (idempotent)."
  [^objects c r]
  (hs/mput! (or (aget c 2) (let [m (hs/imap)] (aset c 2 m) m)) r true))

(defn- prune-versions
  "The entries of version vector `vs` some live fork of `w` can still read."
  [w vs]
  (when vs
    (not-empty (filterv (fn [[k m]] (live-token-in? w k m)) vs))))

(defn- successor-cell
  "The newest cell of `w` other than `c` with an ordinal in [a, b] that is
   not pruned yet: live, or ended with its prune still queued. A version
   handed to it is pruned by that cell's own prune at the latest."
  [w c a b]
  (when-let [l (g w rw/W-TOKENS)]
    (when (<= (long a) (long b))
      (loop [i (dec (first-at-least l (inc (long b))))]
        (when (>= i 0)
          (let [c2 (anth l i)]
            (when (>= (cell-ordinal c2) (long a))
              (if (or (identical? c2 c) (= :pruned (aget ^objects c2 1)))
                (recur (dec i))
                c2))))))))

(defn- prune-cell!
  "A fork of `w` ended: prune the rows its cell `c` lists. For each, the
   version covering the cell's ordinal (the one this cell is responsible
   for) is kept only with a successor, the newest unpruned cell in its
   range, chosen once here under the owner's gate and given the row at the
   same time; the row's other versions stay with their own cells unless no
   live fork reads them. Pruned cells leave the owner's list; ended cells
   whose prune is still queued stay, as successors."
  [w ^objects c]
  (let [rows (aget c 2)
        o (cell-ordinal c)]
    (aset c 1 :pruned)
    (aset c 2 nil)
    (when rows
      (doseq [^objects r (hs/mkeys rows)]
        (when-let [succ (rw/locking-row
                         r
                         (let [vs (rw/versions r)
                               cover (some (fn [[k m :as v]] (when (<= (long k) o (long m)) v)) vs)
                               succ (when cover (successor-cell w c (nth cover 0) (nth cover 1)))
                               others (prune-versions w (into [] (remove #(identical? % cover)) vs))]
                           (rw/set-versions! r (not-empty (cond-> (or others []) succ (conj cover))))
                           succ))]
          (list-row! succ r)))))
  ;; this cell leaves the owner's list: found by its ordinal (the list is
  ;; sorted, ordinals are unique), so a prune is not a scan of all cells
  (when-let [l (g w rw/W-TOKENS)]
    (let [i (first-at-least l (cell-ordinal c))]
      (when (and (< i (acount l)) (identical? c (anth l i)))
        (hs/remove-at! l i)))))

(defn- prune-later!
  "Prunes cell `c` of `w` under its gate, on the metadata thread: never an
   ingress item, so it is not work (W6, L12) and no quiescence check sees it.
   A busy gate retries later, as the other metadata jobs."
  [w c]
  (let [lk (g w rw/W-LOCK)]
    (if (hs/try-lock! lk)
      (let [prev (enter-world! w)]
        (try (prune-cell! w c) (finally (unlock-gate! w lk prev))))
      (hs/metadata-later! #(prune-later! w c) 1))))

(defn- cell-ended!
  "Cell `c` is dead: its owner prunes, off the calling thread (a Cleaner
   thread, or the finishing fork's)."
  [^objects c]
  (when-let [w (hs/deref-weak (aget c 3))]
    (hs/metadata-later! #(prune-later! w c))))

(defn- register-token!
  "A fork of `w` at ordinal `o`: its token and cell."
  [w ^long o]
  (let [c (doto (object-array 4) (aset 0 #?(:clj (Long/valueOf o) :cljs o)) (aset 1 :live) (aset 3 (hs/weak w)))
        t (rw/token o c)
        l (or (g w rw/W-TOKENS) (let [l (alist)] (s! w rw/W-TOKENS l) l))]
    (aadd! l c)
    ;; the action holds the cell weakly: as a GC root it must not keep the
    ;; owner's rows (and through them the owner and its forks) reachable; while
    ;; the owner lives, its list keeps the cell
    (let [wc (hs/weak c)]
      (hs/on-collect! t (fn [] (when-let [^objects c (hs/deref-weak wc)] (aset c 1 :dead) (cell-ended! c)))))
    t))

(defn- own-token
  "The token world `w` got when it was forked (nil for a root)."
  [w]
  (nth (first (g w rw/W-LINEAGE)) 3 nil))

(defn- share-token!
  "Something is derived from `w` (a fork, an instance): its token is shared
   with the derived world's lineage and ends only when unreachable."
  [w]
  (when-let [t (own-token w)] (rw/token-share! t)))

(defn- finish-token!
  "`w` has finished: released, with no work, cleanup or retirement left.
   Its token ends now unless shared, and the owner prunes its versions."
  [w]
  (when-let [t (own-token w)]
    (when (rw/token-finish! t) (cell-ended! (rw/token-cell t)))))

;; --- owner side -------------------------------------------------------------

(defn- image
  "An immutable version of row `r`: a clone with its own containers, no
   versions, no handle reference. A resource's version holds no controller:
   only forks read it, and they drop it anyway (F1)."
  [^objects r]
  (let [c (aclone r)]
    (copy-containers! c)
    (rw/set-versions! c nil)
    (when (== rw/T-RES (long (aget c rw/TYPE))) (aset c rw/Z-CTL nil))
    c))

;; A clone made for one reader only (`version-of` of an unchanged row): marked
;; by an identity sentinel in its versions slot, so `own-copy!` can take it
;; over instead of cloning it again.
(def ^:private fresh-mark (object-array 0))

(defn- fresh-image [^objects r]
  (let [c (image r)] (rw/set-versions! c fresh-mark) c))

(defn- preserve!
  "§2.3: `w` owns `r`, stamped with an older epoch of `w`. If a fork that may
   read `r` is alive, the row's current state becomes a version for the forks
   since its stamp, listed on the newest such fork's cell; then `r` is
   restamped and returned, mutable in place."
  [w ^objects r]
  (let [cur (g w rw/W-EPOCH)
        s (rw/epoch-ordinal (rw/stamp r))
        m (dec (rw/epoch-ordinal cur))
        c (newest-live-cell w s m)]
    (rw/locking-row r
                    (let [before (rw/versions r)
                          kept (when before (prune-versions w before))]
                      (rw/set-versions! r (if c (conj (or kept []) [s m (image r)]) kept)))
                    (aset r (unchecked-dec-int (alength r)) cur))
    (when c (list-row! c r))
    r))

;; --- fork side --------------------------------------------------------------

(defn- same-id?
  "Equality of two row or world IDs (boxed longs), without Util.equiv."
  #?(:clj {:inline (fn [a b] `(.equals ~(with-meta a {:tag 'Object}) ~b))})
  [a b]
  #?(:clj (.equals ^Object a b) :cljs (== a b)))

(defn- version-of
  "Row `x`'s state as seen by forks of its owner at ordinal `f`: a clone of
   the live row if it has not changed since, else its saved version. Never
   the live row itself."
  [^objects x ^long f]
  (rw/locking-row x
                  (if (<= (rw/epoch-ordinal (rw/stamp x)) f)
                    (fresh-image x)
                    (or (some (fn [[k m v]] (when (<= (long k) f (long m)) v)) (rw/versions x))
                        (throw (invalid-ex :invariant "MVCC: no version for a live fork" {:row (aget x rw/ID) :ordinal f}))))))

(defn- view
  "§2.4: the version of `r` this world sees, through its lineage (nearest
   first): an ancestor's copy as it was at the fork, or the ancestor's own row."
  [w ^objects r]
  (let [id (aget r rw/ID)
        owner (rw/epoch-world (rw/stamp r))]
    (loop [l (g w rw/W-LINEAGE)]
      (if-let [[a _cut f _tok m] (first l)]
        (if-let [x (get m id)]
          (version-of x f)
          (if (same-id? owner a) (version-of r f) (recur (rest l))))
        (throw (lineage-ex r))))))

(defn- require-family-row!
  "Safety net of the world boundary: a row of another family never resolves
   (its owner ID could collide with this world's). Boundary operations
   refuse it first; reaching here is an engine bug, refused as lineage."
  [w ^objects r]
  (when-not (identical? (rw/epoch-family (rw/stamp r)) (g w rw/W-FAMILY))
    (throw (lineage-ex r))))

(defn ^:no-doc resolve-row
  "This world's own row for reference `r` (the `rv` slow path): an owned row
   stamped by an older epoch is preserved and restamped (MVCC, §2.3); an
   inherited row is copied into this world from the version it sees (§2.4)."
  [w r]
  (let [^objects r r]
    (require-family-row! w r)
    (if (same-id? (rw/epoch-world (rw/stamp r)) (g w rw/ID))
      (preserve! w r)
      (if-let [c (get (g w rw/W-FWD) (aget r rw/ID))]
        (if (identical? (rw/stamp c) (g w rw/W-EPOCH)) c (preserve! w c))
        (own-copy! w r (view w r))))))

(defn- peek-row
  "Read-only view of row `r` in `w`, without copying it: `r` when `w` owns it,
   its own copy, else the version it sees. Never written through; a write
   needs `rv`."
  [w r]
  (let [^objects r r]
    (require-family-row! w r)
    (if (same-id? (rw/epoch-world (rw/stamp r)) (g w rw/ID))
      r
      (or (get (g w rw/W-FWD) (aget r rw/ID)) (view w r)))))

(defn- copy-list! [^objects c i]
  (when-let [l (aget c (int i))] (aset c (int i) (hs/lcopy l))))

(defn- copy-containers!
  "The mutable containers of a copied row are copied too, so neither world
   mutates the other's (design v3 §4). Elements stay basis pointers; readers
   resolve them through rv."
  [^objects c]
  (let [t (gl c rw/TYPE)]
    (when (or (== t rw/T-COMP) (== t rw/T-TASK) (== t rw/T-SOURCE) (== t rw/T-RES) (== t rw/T-ROUTER))
      (aset c rw/OUTS (hs/lcopy (aget c rw/OUTS)))
      (aset c rw/HREF nil))                     ; handles are per world (design v3 §5)
    (condp == t
      rw/T-COMP (do (copy-list! c rw/C-INS) (copy-list! c rw/C-BASIS) (copy-list! c rw/C-ADOPT) (copy-list! c rw/C-ADOPT-BASE))
      rw/T-SOURCE (when (== rw/SRC-MAILBOX (gl c rw/X-KIND))
                    (aset c rw/X-VALUE (hs/dcopy (aget c rw/X-VALUE))))
      rw/T-RUN (do (copy-list! c rw/R-RES) (copy-list! c rw/R-SCOPES)
                   (when-let [m (aget c rw/R-ORD)] (aset c rw/R-ORD (hs/mcopy m))))
      rw/T-SCOPE (do (aset c rw/S-TASKS (hs/oset-copy (aget c rw/S-TASKS)))
                     (aset c rw/S-CHILDREN (hs/lcopy (aget c rw/S-CHILDREN)))
                     (when-let [l (aget c rw/S-SOURCES)] (aset c rw/S-SOURCES (hs/lcopy l))))
      rw/T-ACT (do (aset c rw/A-SLOTS (aclone ^objects (aget c rw/A-SLOTS)))
                   (aset c rw/A-MEMBERS (aclone ^objects (aget c rw/A-MEMBERS))))
      nil)
    c))

(declare mailbox-buffer)

;; A private T7 source for changes of application state. The value is
;; constant. Only the T2 version matters, and it belongs to one world.
#?(:clj (defonce ^:private state-change (Object.)))

(defn- own-copy!
  "Copies version `v` of the inherited row `r` into world `w`: stamps the
   epoch, keeps the creator's own row as its origin (S1: a handle of the copy
   rebinds into any world that inherited the row; held, never read, and no
   world is reachable through it), copies its containers, records it in the
   copy map (and the verify registry)."
  [w ^objects r ^objects v]
  (let [fresh? (identical? fresh-mark (rw/versions v))
        c (if fresh? v (aclone v))]
    (aset c (unchecked-dec-int (alength c)) (aget ^objects w rw/W-EPOCH))
    (rw/set-origin! c r)
    (rw/set-versions! c nil)
    (when-not fresh? (copy-containers! c))
    ;; F1: a resource's physical controller (timer, thread, external
    ;; callbacks) belongs to the world that set it; a copy elsewhere drops it
    (when (and (== rw/T-RES (long (aget c rw/TYPE)))
               (not= (aget c rw/Z-ORIGIN) (aget ^objects w rw/ID)))
      (aset c rw/Z-CTL nil))
    (aset ^objects w rw/W-FWD (assoc (aget ^objects w rw/W-FWD) (aget c rw/ID) c))
    ;; L12: a mergeable fork keeps, for every source it inherited and
    ;; touches, the identity its parent resolves, its version number and its
    ;; value at the fork (C2: the resolver's base; a frozen fork's first copy
    ;; of a row precedes its first change, so it is the fork-time state)
    (when-let [mb (aget ^objects w rw/W-MBASE)]
      (when (and (== rw/T-SOURCE (long (aget c rw/TYPE)))
                 (not= rw/SRC-LINK (long (aget c rw/X-KIND)))   ; a fork realizes its own (C0)
                 (< (long (aget c rw/ID)) (long (aget ^objects w rw/ID)))
                 ;; No application state, including its invalidations, crosses L12.
                 #?(:clj (not (identical? state-change (aget c rw/X-VALUE))) :cljs true)
                 (nil? (get mb (aget c rw/ID))))
        ;; A fresh image can become the writable row itself. Freeze its
        ;; mailbox now, before the first write changes the fork-time queue.
        (let [base (if (== rw/SRC-MAILBOX (gl v rw/X-KIND)) (mailbox-buffer v) (aget v rw/X-VALUE))
              prefix (when (== rw/SRC-STREAM (gl v rw/X-KIND)) (g v rw/X-READ))]
          (aset ^objects w rw/W-MBASE (assoc mb (aget c rw/ID) [r (gl v rw/VERSION) base prefix])))))
    (when-let [reg (aget ^objects w rw/W-REG)]
      (when (some? (hs/mget reg (aget c rw/ID))) (hs/mput! reg (aget c rw/ID) c)))
    c))

(defn- force! [x]
  (loop [x x]
    (if (pr/thunk? x) (recur (pr/force-thunk x)) x)))

;; ---------------------------------------------------------------------------
;; Commit log (verify mode only, §11.4)

(defn ^:no-doc logging? #?(:clj {:inline (fn [w] `(some? (g ~w rw/W-LOG)))}) [w] (some? (g w rw/W-LOG)))

#?(:cljs (def ^:private neg-zero (js-obj)))

(defn ^:no-doc intern-identity!
  "Verify mode: the identity Nat of a value (§11.4). nil is 0; every other
   value interns by identity: it is never hashed, compared, traversed or
   forced, so no user code runs. Objects are held weakly, except JVM
   keywords: they are interned objects, and a strong hold keeps their ID
   independent of collection. JS primitives have no identity and key by
   value under SameValue (`Object.is`: -0 and 0 differ, NaN is one value).
   Lookup and allocation are one atomic step on the family's interner,
   which a fork shares with its parent (inherited IDs agree across the
   family's projections)."
  [w x]
  (if (nil? x)
    0
    (let [[strong weak n] (g w rw/W-INTERN)]
      #?(:clj (let [make #(.incrementAndGet ^java.util.concurrent.atomic.AtomicLong n)]
                (if (identical? clojure.lang.Keyword (class x))
                  (.computeIfAbsent ^java.util.concurrent.ConcurrentHashMap strong x
                                    (reify java.util.function.Function (apply [_ _] (make))))
                  (or (hs/wid-get weak x) (hs/wid-intern! weak x make))))
         :cljs (let [t (js* "typeof ~{}" x)
                     make #(vswap! n inc)]
                 (if (or (identical? t "object") (identical? t "function"))
                   (hs/wid-intern! weak x make)
                   ;; a Map keys by SameValueZero: -0 gets its own key
                   (let [k (if (and (identical? t "number") (js/Object.is x -0)) neg-zero x)
                         v (.get strong k)]
                     (if (some? v) v (let [v (make)] (.set strong k v) v)))))))))

(defn- intern-handle!
  "Verify mode: the identity Nat of a handle (or a family) in the §4.4
   handle evidence, from the family's own evidence interner: interned by
   identity, held weakly. Kept apart from the journal's `intern-identity!`,
   since evidence is recorded on host threads too (a creation's handle, a
   release), whose interleaving with the turns must not shift the
   journal's numbers."
  [fam x]
  (let [[weak n] (:handle-ids fam)]
    #?(:clj (or (hs/wid-get weak x)
                (hs/wid-intern! weak x #(.incrementAndGet ^java.util.concurrent.atomic.AtomicLong n)))
       :cljs (hs/wid-intern! weak x #(vswap! n inc)))))

(defn ^:no-doc intern-opaque!
  "Verify mode: the Nat of a value in a value position (§11.4, the model's
   values): 1 for the engine's cancelled signal and 2 for its closed signal
   (`control-id`, the model's constants), else its identity
   (`intern-identity!`)."
  [w x]
  (or (control-id x) (intern-identity! w x)))

(defn- coherence-evidence! [w event & args]
  (when-let [hook (:org.replikativ.spindel.core/coherence (meta (g w rw/W-HOOK)))]
    (try (apply hook w event args)
         (catch #?(:clj Throwable :cljs :default) t (report! "coherence observer" t)))))

(defn- opaque-item
  "An item's journal form: `[:opaque x]` a value (`intern-opaque!`),
   `[:opaque-seq xs]` values element-wise, `[:identity x]` and
   `[:identity-seq xs]` (captures) identities (`intern-identity!`),
   `[:control x]` the control channel of x (0, 1 cancelled, 2 closed)."
  [w x]
  (cond (and (vector? x) (= :opaque (first x)) (== 2 (count x))) (intern-opaque! w (second x))
        (and (vector? x) (= :opaque-seq (first x)) (== 2 (count x)))
        (mapv #(intern-opaque! w %) (second x))
        (and (vector? x) (= :identity (first x)) (== 2 (count x))) (intern-identity! w (second x))
        ;; captures: element-wise, one identity ID per captured value
        (and (vector? x) (= :identity-seq (first x)) (== 2 (count x)))
        (mapv #(intern-identity! w %) (second x))
        (and (vector? x) (= :control (first x)) (== 2 (count x))) (or (control-id (second x)) 0)
        (vector? x) (mapv #(opaque-item w %) x)
        :else x))

(defn- holding-supply
  "Verify mode: runs `(f)` as the extent of an enclosing item (T21's
   wind-down, T28) whose own entry, committed after it, takes the terminal
   supply of every router it settled; the entries of nested items do not."
  [w f]
  (if (some? (g w rw/W-LOG))
    (do (s! w rw/W-SUPPLY-HOLD (inc (long (or (g w rw/W-SUPPLY-HOLD) 0))))
        (try (f) (finally (s! w rw/W-SUPPLY-HOLD (dec (long (g w rw/W-SUPPLY-HOLD)))))))
    (f)))

(defn- log-accept!
  "Verify mode: appends the accepted entry for `item0`; returns the logged
   item (the observer's argument)."
  [w item0]
  (let [item (opaque-item w item0)
        ;; §4.3: the terminal supply of the routers this item settled
        ;; (not inside an enclosing item: its own entry takes it)
        supply (when-let [s (when (zero? (long (or (g w rw/W-SUPPLY-HOLD) 0))) (g w rw/W-SUPPLY))]
                 (s! w rw/W-SUPPLY nil)
                 (into {} (map (fn [[rid tag o as]] [rid {:tag tag :outcome (opaque-item w o) :aliases (opaque-item w as)}])) s))]
    (let [mail (g w rw/W-MAIL-DELIVERIES)]
      (when mail (s! w rw/W-MAIL-DELIVERIES nil))
      (aadd! (g w rw/W-LOG) (cond-> {:item item :accepted true}
                              supply (assoc :supply supply)
                              mail (merge mail))))
    item))

(defn- observe-commit!
  "Verify mode: the commit observer (`W-HOOK`) on the logged `item` (nil:
   nothing logged), once the transition is complete. It is isolated: its
   throw is reported (`report!`) and never interrupts the transition."
  [w item]
  (when item
    (when-let [hook (g w rw/W-HOOK)]
      (try (hook w item)
           (catch #?(:clj Throwable :cljs :default) t (report! "commit observer" t)))))
  nil)

(def ^:no-doc verify-checks
  "Verify modes only (test builds set it): {:pass (fn [w]) :commit (fn [w
   item]) :sweep (fn [w rid])}, run at the backward search's entry and after
   every commit of a world with a registry (`:verify?` or `:verify-rows?`;
   `item` is nil without a log); each throws on a divergence from the
   reference Rule R. :sweep records (without throwing) a router T21's
   wind-down found still running (`router-sweep!`)."
  (clojure.core/atom nil))

(defn ^:no-doc reg-commit!
  "`:verify-rows?` mode, at the end of a transition: the reference Rule R
   check (`verify-checks`)."
  [w]
  (when-let [f (:commit @verify-checks)] (f w nil))
  nil)

(defn ^:no-doc log-commit!
  "Verify mode, at the end of a transition: the accepted entry, the
   reference Rule R check (`verify-checks`), then the commit observer
   (`observe-commit!`)."
  [w item0]
  (let [item (log-accept! w item0)
        index (dec (acount (g w rw/W-LOG)))]
    (when-let [f (:commit @verify-checks)] (f w item))
    (observe-commit! w item)
    index))

(declare flush-stream-reads!)

#?(:clj
   (defmacro ^:no-doc receipt-commit!
     "Run Rule R and return this transition's journal index in verify mode."
     [w item]
     `(let [world# ~w]
        (rule-r! world#)
        (let [index# (cond (some? (g world# rw/W-LOG)) (log-commit! world# ~item)
                           (some? (g world# rw/W-REG)) (reg-commit! world#))]
          (when (g world# rw/W-STREAM-READS) (flush-stream-reads! world#))
          index#))))

#?(:clj
   (defmacro ^:no-doc commit!
     "End of a transition: Rule R (§5.1), then the log entry in verify mode.
      The item form is only evaluated when logging."
     [w item]
     `(do (receipt-commit! ~w ~item) nil)))

(defn- refuse!
  ([w item] (refuse! w item nil nil))
  ([w item refusal-state] (refuse! w item refusal-state nil))
  ([w item refusal-state reason]
   (when-let [log (g w rw/W-LOG)]
     (let [item (opaque-item w item)]
       (aadd! log (cond-> {:item item :accepted false}
                    refusal-state (assoc :refusal-state refusal-state)
                    reason (assoc :reason reason)))
       (when-let [hook (and refusal-state (:org.replikativ.spindel.core/refused-await (meta (g w rw/W-HOOK))))]
         (try (hook w (dec (acount log)) item)
              (catch #?(:clj Throwable :cljs :default) t (report! "refusal observer" t))))))
   nil))

;; ---------------------------------------------------------------------------
;; Status (§2)

(defn- comp? #?(:clj {:inline (fn [row] `(== rw/T-COMP (gl ~row rw/TYPE)))}) [row] (== rw/T-COMP (gl row rw/TYPE)))
(defn- task? #?(:clj {:inline (fn [row] `(== rw/T-TASK (gl ~row rw/TYPE)))}) [row] (== rw/T-TASK (gl row rw/TYPE)))
(defn- source? #?(:clj {:inline (fn [row] `(== rw/T-SOURCE (gl ~row rw/TYPE)))}) [row] (== rw/T-SOURCE (gl row rw/TYPE)))
(defn- act? #?(:clj {:inline (fn [row] `(== rw/T-ACT (gl ~row rw/TYPE)))}) [row] (== rw/T-ACT (gl row rw/TYPE)))
(defn- res? #?(:clj {:inline (fn [row] `(== rw/T-RES (gl ~row rw/TYPE)))}) [row] (== rw/T-RES (gl row rw/TYPE)))

(defn- live? [c]
  (and (not (g c rw/C-IDLE))
       (some? (g c rw/C-DONE-EPOCH))
       (== (gl c rw/C-DONE-EPOCH) (gl c rw/C-EPOCH))
       (zero? (gl c rw/C-PENDING))))

(defn- current? [c r]
  (and (some? r) (== (gl r rw/R-EPOCH) (gl c rw/C-EPOCH))))

(defn- run-current?
  "A task run is always current; a computation run iff its epoch matches."
  [w r]
  (let [x (rv w (g r rw/R-OF))]
    (or (not (comp? x)) (current? x r))))

(defn- needs-run? [w c]
  (and (not (g c rw/C-IDLE))
       (not (and (some? (g c rw/C-DONE-EPOCH))
                 (== (gl c rw/C-DONE-EPOCH) (gl c rw/C-EPOCH))))
       (not (current? c (rv w (g c rw/C-RUN))))))

(defn- deferred?
  "A source delivered once: a deferred or a link (C0)."
  [d]
  (and (source? d) (let [k (gl d rw/X-KIND)] (or (== k rw/SRC-DEFERRED) (== k rw/SRC-LINK)))))
(defn- link? [d] (and (source? d) (== rw/SRC-LINK (gl d rw/X-KIND))))
(defn- mailbox? [d] (and (source? d) (== rw/SRC-MAILBOX (gl d rw/X-KIND))))
(defn- stream? [d] (and (source? d) (== rw/SRC-STREAM (gl d rw/X-KIND))))

;; A link's memoized error (C0 Q1): every reader of the position gets it.
(deftype ^:no-doc Failure [err])
#?(:clj (doseq [v [#'->Failure]] (alter-meta! v assoc :no-doc true)))
(defn- failure-err [^Failure f] (.-err f))
(defn- closed? [d] (and (source? d) (not (g d rw/X-OPEN))))

(defn- final?
  "D1, for the kinds implemented so far."
  [d]
  (cond (task? d) (boolean (g d rw/K-DONE))
        (closed? d) true
        (deferred? d) (pos? (gl d rw/VERSION))
        :else false))

(defn- settled?
  "A debtor whose result can be consumed now. Await readiness (T6's fast
   path, T22): a live computation, a fired resource, a final debtor (D1: a
   completed task, a delivered deferred, a closed source: one without a
   value gives err :org.replikativ.spindel.core/closed, Z#53), or a source read at once (signal, cell).
   Await never reaches an open mailbox or semaphore: they are consumed by
   their own operations and T22 refuses them (Z#54). Observation (T8) uses
   the same predicate, so an observer of an open mailbox or semaphore is
   delivered at once with the source's raw value (its queue, its permit
   count) and never again; T8 gives consuming sources no observer contract."
  [d]
  ;; one dispatch by row type and source kind
  (let [t (gl d rw/TYPE)]
    (cond (== t rw/T-COMP) (live? d)
          (== t rw/T-TASK) (boolean (g d rw/K-DONE))
          (== t rw/T-RES) (== rw/Z-FIRED (gl d rw/Z-PHASE))
          (== t rw/T-SOURCE) (let [k (gl d rw/X-KIND)]
                               (if (or (== k rw/SRC-DEFERRED) (== k rw/SRC-LINK))
                                 (or (pos? (gl d rw/VERSION)) (not (g d rw/X-OPEN)))   ; delivered or closed (D1)
                                 true))
          :else true)))

(defn- hot? [row] (pos? (gl row rw/HOT)))

(declare blocked?)

(defn- eligible?
  "§4.5.7: every dirty computation debtor (a marked in-edge) has settled or
   is blocked."
  [w c]
  (or (zero? (gl c rw/C-PENDING))
      (let [ins (g c rw/C-INS)]
        (loop [i 0]
          (if (< i (acount ins))
            (let [e (rv w (anth ins i))]
              (if (and (g e rw/E-MARKED) (not (blocked? w (rv w (g e rw/E-DEBTOR)) 0)))
                false
                (recur (inc i))))
            true)))))

(defn- parked-members
  "The member edges of `x`'s current run when it is parked, else nil."
  [w x]
  (let [r (cond (comp? x) (let [r (rv w (g x rw/C-RUN))] (when (current? x r) r))
                (task? x) (rv w (g x rw/K-RUN)))]
    (when (and r (== rw/ACT-PARKED (gl r rw/R-ACT)))
      (when-let [a (rv w (g r rw/R-ACTV))] (g a rw/A-MEMBERS)))))

(defn- blocked-walk?
  "§4.5.6 exactly, without recursion: a depth-first walk keeping a result per
   entity. An entity met while still on the walk closes a cycle; it is not
   derivable, nor is anything that needs it (all members must be blocked)."
  [w x0]
  (let [memo (volatile! {})                       ; id -> true, false or :open
        frame (fn [x] (vswap! memo assoc (g x rw/ID) :open)
                (object-array [x (parked-members w x) 0 false]))]
    (loop [stack [(frame x0)]]
      (let [^objects f (peek stack)
            x (aget f 0) ^objects ms (aget f 1) i (long (aget f 2))]
        (if (and ms (< i (alength ms)))
          (let [e (rv w (aget ms i))
                d (when e (rv w (g e rw/E-DEBTOR)))
                known (when (and d (not (source? d)) (not (res? d))) (get @memo (g d rw/ID) :org.replikativ.spindel.core/none))]
            (cond
              (nil? e) (do (aset f 2 (#?(:clj num :cljs identity) (inc i))) (recur stack))
              (or (source? d) (res? d) (true? known)) (do (aset f 2 (#?(:clj num :cljs identity) (inc i))) (aset f 3 true) (recur stack))
              (= :org.replikativ.spindel.core/none known) (recur (conj stack (frame d)))   ; resumes at i with d's result
              :else (do (aset f 1 nil) (aset f 3 false) (recur stack))))   ; false or a cycle
          ;; done: blocked iff it had members and all were blocked
          (let [ok (boolean (and ms (aget f 3)))
                stack (pop stack)]
            (vswap! memo assoc (g x rw/ID) ok)
            (if (empty? stack)
              ok
              (let [^objects p (peek stack)]
                (if ok
                  (do (aset p 2 (#?(:clj num :cljs identity) (inc (long (aget p 2))))) (aset p 3 true))
                  (do (aset p 1 nil) (aset p 3 false)))
                (recur stack)))))))))

(defn- blocked?
  "§4.5.6, the least predicate: the entity's current run is parked and every
   unfilled member's debtor is a source or a blocked entity. A cycle is not
   blocked (a user deadlock). Shallow chains recurse without allocating;
   from depth 64 on, the exact walk takes over (no depth bound, no deep
   stack)."
  [w x depth]
  (if (>= (long depth) 64)
    (blocked-walk? w x)
    (let [r (cond (comp? x) (let [r (rv w (g x rw/C-RUN))] (when (current? x r) r))
                  (task? x) (rv w (g x rw/K-RUN)))]
      (and r (== rw/ACT-PARKED (gl r rw/R-ACT))
           (let [a (rv w (g r rw/R-ACTV))
                 ^objects ms (when a (g a rw/A-MEMBERS))]
             (and ms
                  (loop [i 0 any? false]
                    (if (< i (alength ms))
                      (if-let [e (rv w (aget ms i))]
                        (let [d (rv w (g e rw/E-DEBTOR))]
                          (if (or (source? d) (res? d) (blocked? w d (inc (long depth))))
                            (recur (inc i) true)
                            false))
                        (recur (inc i) any?))
                      any?))))))))

(defn- maybe-schedule!
  "§4.5.7: a hot needs-run computation that is eligible is queued for
   dispatch."
  [w c]
  (when (and (needs-run? w c) (hot? c) (not (g c rw/C-QUEUED)) (eligible? w c))
    (s! c rw/C-QUEUED true)
    (aadd! (g w rw/W-READY) c)))

;; ---------------------------------------------------------------------------
;; Retention counts and demand (§3, §10.8, §10.10)

(defn- roots-map [w] (g w rw/W-ROOTS))

;; A host edge's creditor (an observe edge, a host await) is this marker; its
;; callback lives in its world's W-HOST-CBS, by edge id. Edge rows are shared
;; with forks (their W-ROOTS copies, basis pointers), and a callback is host
;; data closing over anything, the world among it: no row holds one (no
;; engine- or layer-placed reference to a world in a row). A fork never calls
;; an inherited host edge's callback (Z#45), so the table is not inherited.
(def ^:private host-cred :org.replikativ.spindel.core/host)

(defn ^:no-doc host-cred?
  "Whether `x`, an edge's creditor, is the host marker."
  [x]
  (identical? host-cred x))

(defn- claimed
  "§4.3: callback `cb` of a registration behind its shared claim flag. Every
   delivery path (in-item, the after-gate queue, T21's released deliveries,
   coalesced observe deliveries) claims immediately before invoking it: a
   one-shot registration takes the flag (at most one invocation), a
   multi-shot one requires it still set. A withdrawal clears the flag
   first, synchronously: no claim succeeds after it returns; a claim won
   before (the in-flight winner) may still invoke."
  [flag cb one-shot?]
  (if one-shot?
    (fn [v err?] (when (hs/flag-cas! flag true false) (cb v err?)))
    (fn [v err?] (when (hs/flag? flag) (cb v err?)))))

(defn- host-cb
  "The callback of host edge `e`, made in `w` (nil once it is unlinked)."
  [w e]
  (some-> (g w rw/W-HOST-CBS) (hs/mget (g e rw/ID))))

(defn- id-of ^long [x] (gl x rw/ID))

(defn- idx-of
  "Position of row `x` in list `l` by stable ID (M5: a list may hold the
   basis row while `x` is this world's copy)."
  ^long [l x]
  (let [id (id-of x) n (acount l)]
    (loop [i 0] (cond (== i n) -1 (== id (id-of (anth l i))) i :else (recur (inc i))))))

(defn- last-idx-of ^long [l x]
  (let [id (id-of x)]
    (loop [i (dec (acount l))] (cond (neg? i) -1 (== id (id-of (anth l i))) i :else (recur (dec i))))))

(defn- remove-row! [l x]
  (let [i (idx-of l x)] (when-not (neg? i) (hs/remove-at! l i) true)))

(defn- ref-inc! [row] (s! row rw/REFS (inc (gl row rw/REFS))))

(defn- purple!
  "§10.10: `row` lost a §3.2 retainer and may have lost its last root path;
   Rule R searches it backward (`cycle-pass!`)."
  [w row]
  (when row (aadd! (g w rw/W-PURPLE) row)))

(defn- ref-dec!
  "One retention reference fewer. At 0 the row is Rule R work (W-RQ); above
   0 a computation or task may still have lost its last root path through a
   cycle of references (§10.10), unless `move?`: the same holder took a new
   reference to it in the same step (a T11 cut moving an edge to a baseline,
   a re-await moving a baseline back to an edge)."
  ([w row] (ref-dec! w row false))
  ([w row move?]
   (let [n (dec (gl row rw/REFS))]
     (s! row rw/REFS n)
     (if (zero? n)
       (aadd! (g w rw/W-RQ) row)
       (when (and (not move?) (or (comp? row) (task? row))) (purple! w row))))))

;; Reverse pointers for the backward search (§10.10), written where REFS is

(defn- creator-field ^long [x] (if (comp? x) rw/C-CREATOR rw/K-CREATOR))
(defn- bases-field ^long [x] (if (comp? x) rw/C-BASES rw/K-BASES))

(defn- set-creator!
  "`x` entered (`c`) or left (nil) its creator's basis or adoption lists."
  [x c]
  (when (or (comp? x) (task? x)) (s! x (creator-field x) c)))

(defn- basis-release!
  "`x` leaves its creator's basis or adoption lists. A computation that
   still owns it records it (weakly), to detach it if the computation is
   removed while `x` survives (§3.3 step 2)."
  [w x]
  (let [o (g x rw/OWNER)]
    (when (and o (not (fn? o)) (not (number? o)) (== rw/T-COMP (gl o rw/TYPE)))
      (let [o (rv w o)
            l (conj (or (g o rw/C-OWNED) []) (hs/weak x))]
        ;; dead entries are pruned when the list doubles (as `own-source!`)
        (if (> (count l) (long (or (g o rw/C-OWNED-PRUNE) 8)))
          (let [live (filterv hs/deref-weak l)]
            (s! o rw/C-OWNED live)
            (s! o rw/C-OWNED-PRUNE (max 8 (* 2 (count live)))))
          (s! o rw/C-OWNED l)))))
  (set-creator! x nil)
  (ref-dec! w x))

(declare close-source!)

(defn- remove-comp!
  "§3.3 step 3 for a computation, then step 2 for what it owned (W#6, X#5,
   Z#23, Z#25): every task, source or computation it still owns that
   survives gets owner := none, without being cancelled; a detached source
   is closed."
  [w c]
  (unregister! w c)
  ;; B1: a removed computation's certificate holds no debtor
  (when (sequential? (g c rw/C-VALIDITY)) (s! c rw/C-VALIDITY nil))
  (when-let [l (g c rw/C-OWNED)]
    (s! c rw/C-OWNED nil)
    (doseq [ref l]
      (when-let [x0 (hs/deref-weak ref)]
        (let [x (rv w x0)
              o (g x rw/OWNER)]
          (when (and o (not (fn? o)) (not (number? o)) (== (id-of o) (id-of c)))
            (s! x rw/OWNER nil)
            (when (== rw/T-SOURCE (gl x rw/TYPE)) (close-source! w x))))))))

(defn- base-add!
  "`c` holds an adoption baseline on `x`, a multiset (one holder may hold
   several): nil, the holder's row (one baseline), or a persistent map
   holder ID -> [holder count]. Replaced, never mutated: forks share it."
  [x c]
  (when (or (comp? x) (task? x))
    (let [f (bases-field x) v (g x f) id (g c rw/ID)]
      (s! x f (cond (nil? v) c
                    (map? v) (assoc v id [(or (first (get v id)) c) (inc (long (or (second (get v id)) 0)))])
                    (= id (g v rw/ID)) {id [v 2]}
                    :else {(g v rw/ID) [v 1] id [c 1]})))))

(defn- base-del! [x c]
  (when (or (comp? x) (task? x))
    (let [f (bases-field x) v (g x f) id (g c rw/ID)]
      (cond (nil? v) nil
            (map? v) (when-let [[h n] (get v id)]
                       (let [m (if (> (long n) 1) (assoc v id [h (dec (long n))]) (dissoc v id))]
                         (s! x f (cond (empty? m) nil
                                       (and (== 1 (count m)) (== 1 (long (second (val (first m))))))
                                       (first (val (first m)))
                                       :else m))))
            (= id (g v rw/ID)) (s! x f nil)))))

(defn- run-ended!
  "§10.10 T3: a done run no longer holds its run scope (§3.2), which in turn
   may stop holding its parent (a materialized run scope closes only at
   retirement); an unmaterialized run scope stands for the task's owner."
  [w r]
  ;; references only, read without copying: the pass resolves them
  (if-let [s (g r rw/R-SROW)]
    (do (purple! w s) (purple! w (g (peek-row w s) rw/S-PARENT)))
    (let [x (some->> (g r rw/R-OF) (peek-row w))]
      (when (task? x)
        (let [o (g x rw/OWNER)]
          (when (and o (not (fn? o)) (== rw/T-SCOPE (gl o rw/TYPE))) (purple! w o)))))))

(defn- inherited-savepoints!
  "§10.10 T6: a fork's `pubs` start empty (§8.1), so the runs parked on the
   parent's armed savepoints are not held by root 6 in child `c`."
  [w c zs]
  ;; the parent's rows read without copying or versioning them
  (doseq [z zs]
    (let [z (peek-row w z)]
      (when (= :savepoint (g z rw/Z-KIND))
        (when-let [r (g z rw/OWNER)] (aadd! (g c rw/W-PURPLE) (g (peek-row w r) rw/R-OF)))))))

(declare hot-inc! hot-dec!)

(defn- hot-inc! [w row]
  (let [h (inc (gl row rw/HOT))]
    (s! row rw/HOT h)
    (when (and (== h 1) (comp? row))
      (let [ins (g row rw/C-INS)]
        (dotimes [i (acount ins)] (hot-inc! w (rv w (g (rv w (anth ins i)) rw/E-DEBTOR)))))
      (maybe-schedule! w row))))

(defn- hot-dec! [w row]
  (let [h (dec (gl row rw/HOT))]
    (s! row rw/HOT h)
    (when (and (zero? h) (comp? row))
      (let [ins (g row rw/C-INS)]
        (dotimes [i (acount ins)] (hot-dec! w (rv w (g (rv w (anth ins i)) rw/E-DEBTOR))))))))

(defn- demands? [w e]
  (let [k (gl e rw/E-KIND)]
    (or (== k rw/EK-OBSERVE) (== k rw/EK-WAIT)
        (and (== k rw/EK-DEP) (hot? (rv w (g e rw/E-CRED)))))))

;; ---------------------------------------------------------------------------
;; Edges

(defn- attach-edge!
  "Wires an edge under its world's gate. Dynamic items assign its id after
   all of their edges have been wired, before delivery, commit or callbacks."
  [w kind cred debtor at]
  (let [e (rw/new-row (g w rw/W-EPOCH) (g w rw/ID) rw/E-SIZE)
        outs (gm debtor rw/OUTS)]
    (s! e rw/TYPE rw/T-EDGE)
    (s! e rw/E-KIND kind)
    (s! e rw/E-CRED cred)
    (s! e rw/E-DEBTOR debtor)
    (s! e rw/E-AT at)
    (s! e rw/E-ARMED true)
    (s! e rw/E-MARKED false)
    (s! e rw/E-IDX (acount outs))
    (aadd! outs e)
    (ref-inc! debtor)
    (when (demands? w e) (hot-inc! w debtor))
    e))

(defn- publish-host-edge! [w e cb]
  (let [id (id-of e)]
    (s! e rw/E-ORIGIN (g w rw/ID))
    (hs/mput! (or (g w rw/W-HOST-CBS) (let [m (hs/vmap)] (s! w rw/W-HOST-CBS m) m)) id cb)
    (hs/mput! (roots-map w) id e))
  e)

(defn- stamp-edge! [w e id]
  (s! e rw/ID id)
  (register! w e))

(defn- link-id!
  "Links and publishes an edge whose id was already reserved."
  [w id kind cred debtor at]
  (let [host? (or (== kind rw/EK-OBSERVE) (and (== kind rw/EK-WAIT) (fn? cred)))
        e (attach-edge! w kind (if host? host-cred cred) debtor at)]
    (stamp-edge! w e id)
    (when host? (publish-host-edge! w e cred))
    e))

(defn- link!
  "A new edge on `debtor`. It retains the debtor (§3.2) and demands it when
   its creditor is demanded."
  [w kind cred debtor at]
  (link-id! w (alloc-id! w) kind cred debtor at))

(defn- item-edge! [w edges kind cred debtor at]
  (let [e (attach-edge! w kind cred debtor at)]
    (aadd! edges e)
    e))

(defn- finish-edge-block!
  "Reserve prefix ids and one id per edge in item order. A nil edge consumes
   its id without leaving a row. No staged row escapes the world gate."
  ^long [w edges ^long prefix]
  (let [n (acount edges)
        first-id (alloc-ids! w (+ prefix n))]
    (dotimes [i n]
      (when-let [e (anth edges i)]
        (stamp-edge! w e (+ first-id prefix i))))
    first-id))

(defn- linked? [w e]
  (let [outs (g (rv w (g e rw/E-DEBTOR)) rw/OUTS)
        i (gl e rw/E-IDX)]
    (and (< i (acount outs)) (identical? e (rv w (anth outs i))))))

(defn- unmark! [w e]
  (when (g e rw/E-MARKED)
    (s! e rw/E-MARKED false)
    (let [c (rv w (g e rw/E-CRED))
          p (dec (gl c rw/C-PENDING))]
      (s! c rw/C-PENDING p)
      (when (zero? p) (pending-zero! w c)))))

(defn- unlink!
  "Removes an edge. A marked edge discharges its mark (X#1). `move?`: the
   creditor keeps the debtor by a baseline taken in this step (T11 cut)."
  ([w e] (unlink! w e false))
  ([w e move?]
   (let [debtor (rv w (g e rw/E-DEBTOR))
         outs (gm debtor rw/OUTS)
         i (gl e rw/E-IDX)
         last-e (rv w (apop! outs))]
     (when-not (identical? last-e e)
       (aput! outs i last-e)
       (s! last-e rw/E-IDX i))
     (when (demands? w e) (hot-dec! w debtor))
     (when (== rw/EK-WAIT (gl e rw/E-KIND))
       (if (g e rw/E-PUT)
         (do (s! debtor rw/X-PUTTERS (dissoc (g debtor rw/X-PUTTERS) (id-of e)))
             (s! e rw/E-PUT nil))
         (when (and (source? debtor) (<= rw/SRC-MAILBOX (gl debtor rw/X-KIND) rw/SRC-SEMAPHORE))
           (s! debtor rw/X-WAITERS (dissoc (g debtor rw/X-WAITERS) (id-of e))))))
     (s! e rw/E-ACT nil)
     (hs/mdel! (roots-map w) (id-of e))
     (some-> (g w rw/W-HOST-CBS) (hs/mdel! (id-of e)))
     (unregister! w e)
     (unmark! w e)
     (ref-dec! w debtor move?))))

(defn- edge-site [e] [(g e rw/E-AT) (g (g e rw/E-DEBTOR) rw/ID)])

(defn- fewer-unread [n]
  (when (> (long n) 1) (dec (long n))))

(defn- remove-dep!
  "Removes a dep edge and its prefix candidate, if any (T10, D2)."
  [w e]
  (when (linked? w e)
    (let [c (rv w (g e rw/E-CRED))
          ins (gm c rw/C-INS)
          i (idx-of ins e)]
      (when-not (neg? i)
        (hs/remove-at! ins i)
        (when-let [r (rv w (g c rw/C-RUN))]
          (when (> (gl r rw/R-CURSOR) i) (s! r rw/R-CURSOR (dec (gl r rw/R-CURSOR)))))
        (when-let [unread (g c rw/C-UNREAD)]
          (if (number? unread)
            ;; INS already lost e. Was its old position in the unread tail?
            (when (>= i (- (inc (acount ins)) (long unread)))
              (s! c rw/C-UNREAD (fewer-unread unread)))
            (s! c rw/C-UNREAD (dissoc unread (edge-site e))))))
      (unlink! w e))))

;; ---------------------------------------------------------------------------
;; Mark and settle (§4.5)

(defn- mark-from!
  "§4.5.1: marks every dep out-edge of the computations reachable from `d`."
  [w d]
  (let [outs (g d rw/OUTS)]
    (dotimes [i (acount outs)]
      (let [e (rv w (anth outs i))]
        (when (and (== rw/EK-DEP (gl e rw/E-KIND)) (not (g e rw/E-MARKED)))
          (s! e rw/E-MARKED true)
          (let [c (rv w (g e rw/E-CRED))]
            (s! c rw/C-PENDING (inc (gl c rw/C-PENDING)))
            (mark-from! w c)))))))

(defn- invalidate!
  "A dep fire that is not a delivery (§4.5.3): an epoch step."
  [w e]
  (s! e rw/E-ARMED false)
  (let [c (rv w (g e rw/E-CRED))]
    (s! c rw/C-EPOCH (inc (gl c rw/C-EPOCH)))
    (mark-from! w c)
    (maybe-schedule! w c)))

(declare public-link-result)

(defn- debtor-result
  "[value err?] of a settled debtor. A link's next position is delivered as
   a fresh public alias (B4)."
  [d]
  (cond (comp? d) [(g d rw/C-RESULT) (boolean (g d rw/C-ERR))]
        (task? d) [(g d rw/K-RESULT) (boolean (g d rw/K-ERR))]
        (res? d) [(g d rw/Z-RESULT) (boolean (g d rw/Z-ERR))]
        (instance? Failure (g d rw/X-VALUE)) [(failure-err (g d rw/X-VALUE)) true]
        (and (link? d) (pos? (gl d rw/VERSION)))
        (let [res (public-link-result (g d rw/X-VALUE))]
          ;; A partially filled await-all has already dropped its member
          ;; edge. Keep the result kind on the internal slot for projection.
          (if (and (first res) (not (second res)) (logging? (processing-world*)))
            (with-meta res {:link-result true})
            res))
        ;; Observers must never receive the mutable deque shared at a fork.
        (and (mailbox? d) (g d rw/X-OPEN)) [(mailbox-buffer d) false]
        (g d rw/X-OPEN) [(g d rw/X-VALUE) false]
        ;; Z#53: a closed source keeps a signal's or cell's value and a
        ;; delivered deferred's; a mailbox, a semaphore or an undelivered
        ;; deferred has none, so its waiters get an error
        (let [kind (gl d rw/X-KIND)]
          (or (== kind rw/SRC-MAILBOX) (== kind rw/SRC-SEMAPHORE)
              (and (or (== kind rw/SRC-DEFERRED) (== kind rw/SRC-LINK)) (zero? (gl d rw/VERSION)))))
        [(closed-ex) true]
        :else [(g d rw/X-VALUE) false]))

(defn- record-read!
  "Credit is earned by a successful link delivery, never by demand,
   readiness, or a losing arm. Record the position for this turn."
  [w d res]
  (when (and (link? d) (g d rw/X-PUSH-ORIGIN)
             ;; Pull links use this slot for the numeric X-RETRIED marker.
             (not (number? (g d rw/X-PUSH-ORIGIN)))
             (not (nth res 1)) (some? (nth res 0)))
    (s! w rw/W-STREAM-READS (conj (or (g w rw/W-STREAM-READS) []) d)))
  res)

(defn- read-result [w d] (record-read! w d (debtor-result d)))

(defn- act-done? [a]
  (or (zero? (gl a rw/A-REMAINING)) (some? (g a rw/A-WINNER))))

(declare resume-at-fill!)

(defn- fill-slot! [a ^objects ms ^objects sl i res]
  (aset ms i nil)
  (aset sl i res)
  (s! a rw/A-REMAINING (dec (gl a rw/A-REMAINING)))
  ;; any/select: the first fill wins; all: the first err ends it (Z#61)
  (when (and (nil? (g a rw/A-WINNER))
             (or (= :any (g a rw/A-MODE)) (= :select (g a rw/A-MODE))
                 (and (= :all (g a rw/A-MODE)) (nth res 1))))
    (s! a rw/A-WINNER i)))

(defn- slot-fill!
  "Fills every slot whose member is `e` (Z#7): the slot its E-SLOT names
   when it is a member there, else every slot holding it (a repeated
   operand). A complete activation that is not on the host stack is queued
   for resumption."
  [w a e res]
  (when-not (act-done? a)
    (let [^objects ms (gm a rw/A-MEMBERS)
          ^objects sl (gm a rw/A-SLOTS)
          n (alength ms)
          j (g e rw/E-SLOT)]
      (if (and (some? j) (< -1 (long j) n) (identical? e (rv w (aget ms (long j)))))
        (fill-slot! a ms sl (long j) res)
        (dotimes [i n]
          (when (identical? e (rv w (aget ms i)))
            (fill-slot! a ms sl i res))))
      (record-read! w (peek-row w (g e rw/E-DEBTOR)) res)
      (when (act-done? a) (resume-at-fill! w a)))))

(defn- fire-dep!
  "T9: a current parked member receives the result. Every other armed dep
   fire invalidates the creditor, including a member of a stale run."
  [w e]
  (when (g e rw/E-ARMED)
    (let [a (rv w (g e rw/E-ACT))
          r (when a (rv w (g a rw/A-RUN)))]
      (if (and r (== rw/ACT-PARKED (gl r rw/R-ACT)) (run-current? w r))
        (let [d (rv w (g e rw/E-DEBTOR))]
          (s! e rw/E-ACT nil)
          (s! e rw/E-SEEN (g d rw/VERSION))
          (let [res (debtor-result d)]
            (when (logging? w) (coherence-evidence! w :read r (gl e rw/E-AT) d res (final? d)))
            (slot-fill! w a e res)))
        (invalidate! w e)))))

(defn- log-mail-delivery! [w r index sending? v err?]
  (let [result (cond err? :closed
                     sending? (if v :accepted :refused)
                     :else (intern-opaque! w v))]
    (s! w rw/W-MAIL-DELIVERIES
        (update (g w rw/W-MAIL-DELIVERIES) :mail-deliveries
                (fnil conj []) [(id-of r) index result]))))

(defn- fire-wait!
  "T9 on a wait edge: fills its activation's slot, or resolves the host
   promise; the edge is consumed (D2). `res`: the debtor's result unless
   given."
  ([w e]
   (let [d (rv w (g e rw/E-DEBTOR))]
     (if (and (mailbox? d) (not (run-current? w (rv w (g (rv w (g e rw/E-CRED)) rw/A-RUN)))))
       ;; T9 marks a stale take fired without delivering. Keep its member
       ;; until T14 retires the stale activation, but take it out of FIFO.
       (do (s! e rw/E-ARMED false)
           (s! d rw/X-WAITERS (dissoc (g d rw/X-WAITERS) (id-of e))))
       (fire-wait! w e (if (g e rw/E-PUT) [false false] (debtor-result d))))))
  ([w e res]
   (let [cred (rv w (g e rw/E-CRED))
         sending? (and (logging? w) (some? (g e rw/E-PUT)))
         cb (when (host-cred? cred) (host-cb w e))]
     (unlink! w e)
     (if (and (some? cred) (not (host-cred? cred)) (act? cred))
       (let [r (rv w (g cred rw/A-RUN))]
         (when (and (identical? cred (rv w (g r rw/R-ACTV))) (run-current? w r)
                    (== rw/ACT-PARKED (gl r rw/R-ACT)))
           (slot-fill! w cred e res)
           (when (and sending? (stream? (rv w (g e rw/E-DEBTOR))))
             (let [[v err?] (g cred rw/A-RESULT)]
               (s! w rw/W-MAIL-DELIVERIES
                   (update (g w rw/W-MAIL-DELIVERIES) :stream-deliveries
                           (fnil conj []) [(id-of r) (if (and (not err?) (boolean? v)) v :invalid)]))))
           (when (and (logging? w) (mailbox? (rv w (g e rw/E-DEBTOR))))
             (let [[result err?] (g cred rw/A-RESULT)
                   select? (= :select (g cred rw/A-MODE))
                   index (when select? (if err? (:arm-index (ex-data result)) (first result)))
                   value (if (and select? (not err?)) (second result) result)]
               (log-mail-delivery! w r index sending? value err?)))))
       (when (= (g e rw/E-ORIGIN) (g w rw/ID))         ; Z#45
         (record-read! w (peek-row w (g e rw/E-DEBTOR)) res)
         (aadd! (g w rw/W-CALLBACKS) [cb res]))))))

(defn- comp-run-cancelled!
  "The debtor side of cancelling `c`'s current run outside `live` (§3.3
   step 1.2; not a replacement, which has none): its waiters fail with
   :org.replikativ.spindel.core/cancelled and the armed dep edges on it are invalidated."
  [w c]
  (when (pos? (acount (g c rw/OUTS)))
    (let [outs (acopy (g c rw/OUTS))
          res [(cancelled-ex :org.replikativ.spindel.core/cancelled) true]]
      (dotimes [i (acount outs)]
        (let [e (rv w (anth outs i))
              k (gl e rw/E-KIND)]
          (cond (and (== k rw/EK-DEP) (g e rw/E-ARMED)) (invalidate! w e)
                (== k rw/EK-WAIT) (fire-wait! w e res)))))))

(defn- settle!
  "§4.5.2: `d` became live (or final). Changed out-edges fire before they
   are unmarked; unfilled members of a current activation are delivered
   either way (Z#20). Wait edges are consumed."
  [w d]
  (when (pos? (acount (g d rw/OUTS)))
    (let [outs (acopy (g d rw/OUTS))
          ver (g d rw/VERSION)]
      (dotimes [i (acount outs)]
        (let [e (rv w (anth outs i))
              k (gl e rw/E-KIND)]
          (cond
            (== k rw/EK-DEP)
            (do (when (or (g e rw/E-ACT) (not= ver (g e rw/E-SEEN)))
                  (fire-dep! w e))
                (unmark! w e))
            (== k rw/EK-OBSERVE) (deliver-observe! w e)
            (and (== k rw/EK-WAIT) (g e rw/E-ARMED)) (fire-wait! w e))))
    ;; T10: dep edges on a final debtor are removed after their delivery.
      (when (and (final? d) (pos? (acount (g d rw/OUTS))))
        (let [outs (acopy (g d rw/OUTS))]
          (dotimes [i (acount outs)]
            (let [e (rv w (anth outs i))]
              (when (and (== rw/EK-DEP (gl e rw/E-KIND)) (g e rw/E-ARMED) (nil? (g e rw/E-ACT)))
                (remove-dep! w e)))))))))

(defn- pending-zero! [w c]
  (cond
    (live? c) (settle! w c)
    :else (maybe-schedule! w c)))

;; ---------------------------------------------------------------------------
;; Observe delivery (§4.2)

(defn- deliver-observe! [w e]
  (let [d (rv w (g e rw/E-DEBTOR))
        ver (g d rw/VERSION)
        seen (g e rw/E-SEEN)]
    (when (and (settled? d) (or (nil? seen) (> (long ver) (long seen))))
      (s! e rw/E-SEEN ver)
      ;; Z#45: an observe edge a fork inherited keeps its demand, but its
      ;; callback belongs to the parent's host and is not called here
      (when (= (g e rw/E-ORIGIN) (g w rw/ID))
        (let [id (id-of e)
              pending (g w rw/W-OBS-DELIVERIES)]
          (when-not (contains? pending id)
            (aadd! (g w rw/W-CALLBACKS) [(host-cb w e) nil id]))
          (s! w rw/W-OBS-DELIVERIES (assoc pending id (read-result w d))))))))

;; ---------------------------------------------------------------------------
;; Runs and scopes

(defn- copy-run-rows
  "A fork's or instance's own copy of the unretired runs it inherits
   (W-RUN-ROWS): the parent keeps changing its map in place."
  [w]
  (when-let [m (g w rw/W-RUN-ROWS)] (when (pos? (hs/msize m)) (hs/mcopy m))))

(defn- new-run! [w id x epoch]
  (let [r (rw/new-row (g w rw/W-EPOCH) (g w rw/ID) rw/R-SIZE)]
    (s! r rw/TYPE rw/T-RUN)
    (s! r rw/ID id)
    (s! r rw/R-SCOPE (inc (long id)))          ; run scope id; T4/T5/T11 order: run, scope
    (s! r rw/R-OF x)
    (s! r rw/R-EPOCH epoch)
    (s! r rw/R-ACT rw/ACT-ACTIVE)
    (s! r rw/R-MODE 0)
    (s! r rw/R-SLICE false)
    (s! r rw/R-EIDX 0)
    (s! r rw/R-CURSOR 0)
    (s! r rw/R-PATH (g x (if (comp? x) rw/C-PATH rw/K-PATH)))   ; §8.2 P3: fixed at creation
    (when (comp? x) (s! r rw/R-BIND (g x rw/C-BIND)))           ; a task's: start-task!
    (if (comp? x)
      (do (s! x rw/C-STARTED true)
          (s! x rw/C-RUN r)
          (s! x rw/C-RUNS (inc (gl x rw/C-RUNS))))   ; §3.2: until its retirement
      (s! x rw/K-RUN r))
    (s! w rw/W-RUNS (inc (gl w rw/W-RUNS)))     ; C1 W1: until its retirement
    ;; T21's wind-down enumerates them
    (hs/mput! (or (g w rw/W-RUN-ROWS) (let [m (hs/vmap)] (s! w rw/W-RUN-ROWS m) m)) (g r rw/ID) r)
    (when (and (task? x) (g x rw/K-LOCAL))      ; Z#77: retired in every fork of `w`
      (s! w rw/W-LOCAL (assoc (g w rw/W-LOCAL) (g r rw/ID) r)))
    (register! w r)))

(defn- run-scope!
  "The run scope row of `r`, materialized on first use (Z#26 parent rule)."
  [w r]
  (or (rv w (g r rw/R-SROW))
      (let [x (rv w (g r rw/R-OF))
            owner (when (task? x) (rv w (g x rw/OWNER)))
            parent (when (and owner (== rw/T-SCOPE (gl owner rw/TYPE))) owner)
            s (new-scope w (g r rw/R-SCOPE) :run parent)]
        (s! s rw/S-HELD true)
        (s! s rw/S-RUN r)
        (s! r rw/R-SROW s)
        (when (task? x)                     ; C1c: the task completes with this scope
          (s! s rw/S-TASK x)
          (s! x rw/K-SROW s)
          (when (g x rw/K-LOCAL) (s! s rw/S-LOCAL true)))   ; Z#77
        s)))

(deftype ^:no-doc EngineAfter [f]
  ;; An after-gate entry of the engine lane (`run-after!`), or a subscriber
  ;; the engine registered (an engine host wait, a built-in adapter's close
  ;; join): work another world, an owner or a blocking host wait depends
  ;; on. Callable as `f`.
  #?@(:clj [clojure.lang.IFn (invoke [_] (f)) (invoke [_ x] (f x))]
      :cljs [IFn (-invoke [_] (f)) (-invoke [_ x] (f x))]))
#?(:clj (doseq [v [#'->EngineAfter]] (alter-meta! v assoc :no-doc true)))

(defn- sub-after
  "The after-gate entry delivering subscription [live cb] once: engine work
   when the engine registered it for its own host wait (an `EngineAfter`
   delivery of `await-complete`/`await-joined`, which never blocks), else
   an after-gate action (a user callback)."
  [live cb]
  (if (instance? EngineAfter cb)
    (EngineAfter. #(when (hs/flag-cas! live true false) (cb)))
    #(when (hs/flag-cas! live true false) (cb))))

(def ^:private completion-announced
  ;; W-COMPLETE-SUBS's value once completion is announced (H2): the one
  ;; transition from the pending list to this marker announces completion
  ;; and takes the list; later subscriptions are delivered at once
  #?(:clj (Object.) :cljs (js-obj)))

(defn- announced?
  "Whether world `w`'s completion is announced (H2): its completion
   subscriptions (an atom made with the world) hold `completion-announced`.
   Any thread."
  [w]
  (identical? @(g w rw/W-COMPLETE-SUBS) completion-announced))

(defn- announce-completion!
  "The announcement (H2), one atomic transition: W-COMPLETE-SUBS goes from
   the pending [live cb] list to `completion-announced`. Returns the list
   taken ([] if already announced)."
  [w]
  (let [[taken _] (reset-vals! (g w rw/W-COMPLETE-SUBS) completion-announced)]
    (if (identical? taken completion-announced) [] taken)))

(defn- deliver-subs!
  "Runs each live subscription [live cb] of `subs` once, after the gate."
  [w subs]
  (doseq [[live cb] subs]
    (when (hs/flag? live) (aadd! (g w rw/W-AFTER) (sub-after live cb)))))

(defn- task-complete!
  "C1c L1: task `k` is complete once done, its run retired, and its run
   scope removed or never materialized. Set once; its host joins fire."
  [w k]
  (when (and (g k rw/K-DONE) (not (g k rw/K-COMPLETE)) (nil? (rv w (g k rw/K-RUN)))
             (let [s (rv w (g k rw/K-SROW))] (or (nil? s) (g s rw/S-COMPLETE))))
    (s! k rw/K-COMPLETE true)
    (when-let [m (g w rw/W-JOIN-SUBS)]
      (let [id (g k rw/ID)]
        (when-let [subs (get m id)]
          (s! w rw/W-JOIN-SUBS (dissoc m id))
          (deliver-subs! w subs))))))

(defn- current-scope!
  "The innermost open explicit scope of the run, else its run scope."
  [w r]
  (let [ss (g r rw/R-SCOPES)]
    (if (and ss (pos? (acount ss)))
      (rv w (anth ss (dec (acount ss))))
      (run-scope! w r))))

(defn- remove-scope-if-empty!
  "T16/Z#18: a closed scope row goes once its subtree has no rows left. A run
   scope stays while its run is in cleanup (T13 step 4, Z#52), and while a
   counted fork it owns runs (C1c stage B: W-OWNED-N, or W-NORMALIZE in a
   fork until its first turn)."
  [w s]
  (when (and (not (g s rw/S-OPEN))
             (not (g s rw/S-HELD))
             (not (g s rw/S-COMPLETE))          ; removed already (a double visit)
             (not= :root (g s rw/S-KIND))       ; the administrative allowance (I11a)
             (zero? (hs/oset-count (g s rw/S-TASKS)))
             (zero? (acount (g s rw/S-CHILDREN)))
             (empty? (g s rw/S-OBLIG))            ; §4.3: no pending close obligation
             (not (contains? (g w rw/W-OWNED-N) (id-of s)))
             (not (contains? (g w rw/W-NORMALIZE) (id-of s))))
    (unregister! w s)
    (s! s rw/S-COMPLETE true)                 ; C1c L1
    (when-let [k (rv w (g s rw/S-TASK))] (task-complete! w k))
    (when-let [p (rv w (g s rw/S-PARENT))]
      (let [cs (gm p rw/S-CHILDREN)
            i (idx-of cs s)]
        (when-not (neg? i) (hs/remove-at! cs i))
        (remove-scope-if-empty! w p)))))

(declare close-source!)

(declare release-world* request-close! owner-world)

;; Fork ownership (F2; lifecycle design E1-E3, Z#58). A holder is
;; [strong-child weak-child released-flag]. A fork made by the (fork) effect is
;; held strongly by the forking run's scope: its lifetime is bounded by that
;; scope, whose close releases it and runs its finalizers. A host fork and an
;; activated instance are held weakly by the root scope: while anything can
;; still act in them (the host, a timer, an offload thread, a drainer) they
;; are reachable and the root's close releases them; once nothing can, they
;; are collected (nothing in them can run again).
(defn- holder-child [^objects h] (or (aget h 0) (hs/deref-weak (aget h 1))))
(defn- holder-dead? [^objects h] (or (hs/flag? (aget h 2)) (nil? (holder-child h))))

(declare install-owner-edge! accept-child! kid-collected! kid-collector hold-child!)

(defn- own-child!
  "F2: the fork marker of `child` in `w`, owned by `scope`, held strongly or
   weakly (see above). An owner that has closed releases the child at once.
   C1c stage B: a strong child (the fork effect's) of an open owner is
   counted on its scope until the owner runs [:owned-done s child]."
  [w scope child strong?]
  (let [early? (or (g w rw/W-RELEASED) (not (g scope rw/S-OPEN)))
        sid (when (and strong? (not early?)) (id-of scope))]
    (when sid
      (let [m (g w rw/W-OWNED-N)]
        (s! w rw/W-OWNED-N (assoc m sid [scope (inc (long (second (get m sid [nil 0]))))]))))
    (accept-child! w child sid))      ; C1 R2: an obligation until it completes
  (hold-child! w scope child strong?))

(defn- with-close-lock
  "The intrinsic monitor on the gate object orders request, reserve and
   acknowledgement in one world. It never acquires the gate itself. When a
   cut also needs the ownership graph, acquire the family monitor first."
  [w f]
  (rw/locking-row (g w rw/W-LOCK) (f)))

(defn- close-owned-child! [owner child]
  ;; The holder can now go. Keep this particular reservation live until
  ;; its acknowledgement runs in owner ingress (also on a transfer).
  (when (with-close-lock owner #(g owner rw/W-CLOSE))
    (let [token (hs/kid-token (g child rw/W-KID-TOKEN))]
      (when (and token (not (keyword? token)) (identical? owner (hs/deref-weak (aget ^objects token 0))))
        (s! owner rw/W-CLOSING-KIDS (assoc (g owner rw/W-CLOSING-KIDS) token child)))))
  (request-close! child nil))

(defn- hold-child!
  "F2: `scope` of `w` holds `child` (strongly or weakly) until it closes,
   which releases the child; a closed owner releases it at once."
  [w scope child strong?]
  (if (or (g w rw/W-RELEASED) (not (g scope rw/S-OPEN)))
    (do (close-owned-child! w child) child)
    (let [sid (id-of scope)
          h (doto (object-array 3)
              (aset 0 (when strong? child)) (aset 1 (hs/weak child)) (aset 2 (hs/flag false)))
          m (or (g w rw/W-OWNED) (let [m (hs/vmap)] (s! w rw/W-OWNED m) m))
          ^objects e (or (hs/mget m sid) (let [e (object-array [(alist) 16])]
                                           (hs/mput! m sid e) e))
          l (aget e 0)]
    ;; dead holders (released, or collected) are pruned when the list doubles
      (when (>= (acount l) (long (aget e 1)))
        (loop [i (dec (acount l))]
          (when-not (neg? i)
            (when (holder-dead? (anth l i)) (hs/remove-at! l i))
            (recur (dec i))))
        (aset e 1 #?(:clj (num (max 16 (* 2 (acount l)))) :cljs (max 16 (* 2 (acount l))))))
      (aadd! l h)
      (s! child rw/W-HOLDER h)
      child)))

(defn- release-owned!
  "F2: the owner scope `sid` closed: each live child is released (T21) through
   its own ingress. The child is scheduled only after this world's gate is
   released (W-AFTER), so no thread takes two gates (E3)."
  [w sid]
  (when-let [m (g w rw/W-OWNED)]
    (when-let [^objects e (hs/mget m sid)]
      (let [l (aget e 0)]
        (dotimes [i (acount l)]
          (let [^objects h (anth l i)]
            (when-let [c (holder-child h)]
              (when (hs/flag-cas! (aget h 2) false true)
                (close-owned-child! w c)))
            (aset h 0 nil))))
      (hs/mdel! m sid))))

(declare retire-subscription!)

(defn- close-scope!
  "T16: cancels the work owned by the subtree, closes its scopes and the
   sources they own, and releases the forks it owns (F2). With `cleanup`
   (T21's wind-down), {:done? :keep?}, predicates on runs: a run already
   cancelled (in cleanup) is not cancelled again, and the run scopes of runs in
   cleanup or executing a finally clause, with the scopes below them, stay
   open (Z#56/Z#66: their finalizers' waits and writes go on)."
  ([w s] (close-scope! w s nil))
  ([w s cleanup]
   (when (g s rw/S-OPEN)
    ;; §10.10 T2: the scope no longer holds its parent as an open root does.
    ;; A parent found dead before (a finally region of a cancelled run opened
    ;; this scope in its cleanup) is searched as new: dead again, it queues
    ;; its own parent again
     (let [p (g s rw/S-PARENT)]
       (when (and p (g (peek-row w p) rw/S-DEAD)) (s! (rv w p) rw/S-DEAD false))
       (purple! w p))
     (s! s rw/S-OPEN false)
     ;; Close owned streams before a departing subscriber can admit a
     ;; waiting writer. Only streams surviving this scope may refill.
     (when-let [xs (g s rw/S-SOURCES)]
       (s! s rw/S-SOURCES nil)
       (dotimes [i (acount xs)]
        ;; resolve after the weak deref: the reference may name a basis row
         (when-let [x (rv w (hs/deref-weak (anth xs i)))] (close-source! w x))))
     (when-let [subs (g s rw/S-SUBSCRIPTIONS)]
       (s! s rw/S-SUBSCRIPTIONS nil)
       (doseq [[id ref] subs]
         (when-let [x (hs/deref-weak ref)]
           (retire-subscription! w x id))))
     (when (pos? (hs/oset-count (g s rw/S-TASKS)))
       (doseq [t (hs/oset-vals (g s rw/S-TASKS))]
         (when-let [r (rv w (g (rv w t) rw/K-RUN))]
           (when-not (and cleanup ((:done? cleanup) r)) (cancel! w r :org.replikativ.spindel.core/cancelled)))))
     ;; §5 (c): an obligation still registered once the tasks are cancelled
     (router-backstop! w s)
     (when (pos? (acount (g s rw/S-CHILDREN)))
       (let [cs (acopy (g s rw/S-CHILDREN))]
         (dotimes [i (acount cs)]
           (let [c (rv w (anth cs i))]
             (when-not (and cleanup (= :run (g c rw/S-KIND))
                            (when-let [r (rv w (g c rw/S-RUN))] ((:keep? cleanup) r)))
               (close-scope! w c cleanup))))))
     (release-owned! w (id-of s)))
   (remove-scope-if-empty! w s)))

(declare release-ownership!)

(declare maybe-complete!)

(defn- inherited-row?
  "Fork = snapshot (§3.4): `w` did not create row `x`; it inherited it at a
   cut (a fork, a basis, an instance). One creator read and a compare."
  [w x]
  (not (same-id? (rw/creator x) (g w rw/ID))))

(defn- forked-retry?
  "B3: whether `v`, the error the completing run `r` of a realizer ends
   with, is the forked error this world injected into it at its first turn
   (`activate-dormant!`): `r` was inherited by `w`, and `v` is the very
   instance recorded on `w`'s image of it for `w`. Anything else (a
   wrapped, forged, fork-local or inherited forked error, one from another
   world's injection) is an ordinary error."
  [w r v]
  (and (inherited-row? w r)
       (when-let [rec (g r rw/R-FORKED)]
         (and (identical? v (nth rec 1)) (same-id? (nth rec 0) (g w rw/ID))))))

(defn- held?
  "§3.4 `held_W(x)`: an own row with an unended generation (`handles > 0`),
   or an inherited row until T21 starts in `w` (A1: then ordinary Rule R
   applies, with its detach and close). An inherited row's `handles` is
   frozen at the cut and never read."
  [w x]
  (if (inherited-row? w x)
    (not (g w rw/W-T21))
    (pos? (gl x rw/HANDLES))))

(defn- handle-held?
  "Whether the host keeps computation `c` (§3.4: idle, not removed): `held?`,
   and for an own computation not from T21's wind-down on (it closes the
   root scope, which nothing else closes): T21 revoked the host admissions.
   Verify mode also zeroes the counts (its registry finds them); production
   cannot find a computation that is idle already then (G1, as T19)."
  [w c]
  (if (inherited-row? w c)
    (not (g w rw/W-T21))
    (and (pos? (gl c rw/HANDLES)) (g (peek-row w (g w rw/W-ROOT)) rw/S-OPEN))))

(defn- retire!
  "T13, in Z#18 order."
  [w r]
  (let [x (rv w (g r rw/R-OF))]
    ;; by ID: `r` may be any version of the run (a view, an inherited row)
    (if (comp? x)
      (do (when (some-> (g x rw/C-RUN) id-of (== (id-of r))) (s! x rw/C-RUN nil))
          (s! x rw/C-RUNS (dec (gl x rw/C-RUNS))))
      (when (some-> (g x rw/K-RUN) id-of (== (id-of r))) (s! x rw/K-RUN nil)))
    (s! r rw/R-MODE 2)                       ; retired
    (when-let [s (rv w (g r rw/R-SROW))]
      (s! s rw/S-HELD false)
      (close-scope! w s))
    (unregister! w r)
    (s! w rw/W-RUNS (dec (gl w rw/W-RUNS)))     ; C1 W1
    (hs/mdel! (g w rw/W-RUN-ROWS) (g r rw/ID))
    (when (and (task? x) (g x rw/K-LOCAL))      ; Z#77
      (s! w rw/W-LOCAL (not-empty (dissoc (g w rw/W-LOCAL) (g r rw/ID)))))
    (when (task? x) (task-complete! w x))       ; C1c L1: if its run scope is gone
    ;; the spent task and its owner chain go with the run (Z#56)
    (when (and (task? x) (g x rw/K-DONE)) (release-ownership! w x))
    ;; a task kept only as this run's tombstone goes now
    (when (and (task? x) (zero? (gl x rw/REFS)) (not (held? w x))) (aadd! (g w rw/W-RQ) x))
    ;; a computation kept only as this run's tombstone (§3.2) goes now
    (when (and (comp? x) (zero? (gl x rw/REFS)) (not (handle-held? w x))) (aadd! (g w rw/W-RQ) x))
    ;; last: a complete world implies every task in it is complete (C1c)
    (maybe-complete! w (g r rw/ID))))

(defn- fins ^long [r] (count (:regions (g r rw/R-FINS))))

(defn- no-finalizers? [r]
  (or (nil? (g r rw/R-FINS))
      (and (zero? (fins r)) (zero? (long (or (g r rw/R-INFIN) 0))))))

(defn- retire-check!
  "T13: retired iff done, no slice, no finalizers, no resources."
  [w r]
  (when (and (== rw/ACT-DONE (gl r rw/R-ACT)) (not (g r rw/R-SLICE))
             (no-finalizers? r) (nil? (g r rw/R-RES)) (not (== 2 (gl r rw/R-MODE))))
    (retire! w r)))

(defn- release-members!
  "An activation is removed: dep members stay with the computation (W#2),
   wait members are removed with it (D2)."
  [w a]
  (let [^objects ms (g a rw/A-MEMBERS)]
    (dotimes [i (alength ms)]
      (when-let [e (rv w (aget ms i))]
        (aset ms i nil)
        (if (== rw/EK-DEP (gl e rw/E-KIND))
          (s! e rw/E-ACT nil)
          (when (linked? w e) (unlink! w e))))))
  (unregister! w a))

(defn- drop-activation! [w r]
  (when-let [a (rv w (g r rw/R-ACTV))]
    (s! r rw/R-ACTV nil)
    (release-members! w a)
    a))

(declare link-cancelled! cancel!)

(defn- cancel-subtree!
  "C1 R4: a cancellation request reaches the whole subtree of scope `s` at
   once: the runs of its tasks and of the tasks of its explicit child scopes
   are cancelled, and the worlds these scopes own are released (their
   completion obligations stay until the children complete). Sources still
   close, and scopes are still removed, at retirement (Z#18)."
  [w s reason]
  (when (pos? (hs/oset-count (g s rw/S-TASKS)))
    (doseq [t (hs/oset-vals (g s rw/S-TASKS))]
      (when-let [cr (rv w (g (rv w t) rw/K-RUN))] (cancel! w cr reason))))
  (release-owned! w (id-of s))
  (let [cs (acopy (g s rw/S-CHILDREN))]
    (dotimes [i (acount cs)]
      (let [c (rv w (anth cs i))]
        (when (= :explicit (g c rw/S-KIND)) (cancel-subtree! w c reason))))))

(defn- cancel!
  "T14 `cancel(R)`. Also `cancel(R, replace)` (Y#2): only T11 and demotion
   issue a replace, always on a computation run, which has no debtor side, so
   it is the same operation; on a task run a replace is an ordinary cancel."
  [w r reason]
  ;; C1: a run that completed but still holds an unfinished await-op (its
  ;; result delivered, its start still running) gets that op cancelled
  (when (and (== rw/ACT-DONE (gl r rw/R-ACT)) (g r rw/R-RES))
    (doseq [z (vec (g r rw/R-RES))] (cancel-resource! w (rv w z))))
  (when-not (== rw/ACT-DONE (gl r rw/R-ACT))
    (s! r rw/R-ACT rw/ACT-DONE)
    (run-ended! w r)
    (s! r rw/R-MODE 1)
    ;; Finalizers (T14, B3): a parked run with open finally regions unwinds
    ;; in a cleanup slice through its activation's error continuation. A run
    ;; whose slice is on the stack unwinds at its next effect.
    (when-let [a (drop-activation! w r)]
      (when (pos? (fins r))
        (aadd! (g w rw/W-CLEANUP) [r (g a rw/A-E) (cancelled-ex reason)])))
    ;; Resources are told to cancel; they join through their acknowledgement.
    (when-let [zs (g r rw/R-RES)]
      (doseq [z (vec zs)] (cancel-resource! w (rv w z))))   ; M5: this world's copy, never the basis
    ;; children: the whole run-scope subtree, now (C1 R4)
    (when-let [s (rv w (g r rw/R-SROW))] (cancel-subtree! w s reason))
    (let [x (rv w (g r rw/R-OF))]
      (when (task? x)
        ;; debtor side (R#14): the task fails with :org.replikativ.spindel.core/cancelled
        (let [c (cancelled-ex reason)]
          ;; §5 (b): a router's worker settles its obligation with it, at once
          (when-let [rid (g x rw/K-ROUTER)] (router-transition! w (get (g w rw/W-ROUTERS) rid) :cancelled c))
          (finish-task! w x c true))
        (when-let [l (g x rw/K-LINK)] (link-cancelled! (rv w l)))))
    (retire-check! w r)))

(defn- slice!
  "Runs `f` as a slice of `r` on the host stack, restoring the caller's
   active run afterwards (I10)."
  [r f]
  (let [prev (processing-run*)
        c (ctx)
        #?@(:clj [pf (thread-frame)
                  rf (or (g r rw/R-BIND) pf)]
            :cljs [po (aget c 3)])]
    (s! r rw/R-SLICE true)
    (aset c 1 r)
    (aset c 2 #?(:clj (Long/valueOf (inc (.longValue ^Long (aget c 2)))) :cljs (inc (aget c 2))))
    #?(:clj (when-not (identical? pf rf) (clojure.lang.Var/resetThreadBindingFrame rf))
       :cljs (let [m (g r rw/R-BIND)]
               (aset c 3 nil)
               (when m (let [t (volatile! {})] (aset c 3 t) (install-bindings! m t)))))
    (try
      (try (force! (f))
           (catch #?(:clj Throwable :cljs :default) t
             (complete! (or (processing-run*) r) t true)))
      (finally
        ;; re-resolve: a fork effect in this slice made `r` a shared basis row
        (aset c 2 #?(:clj (Long/valueOf (dec (.longValue ^Long (aget c 2)))) :cljs (dec (aget c 2))))
        #?(:clj (let [f (thread-frame)]
                  (s! (rv (processing-world*) r) rw/R-BIND f)
                  (when-not (identical? f pf) (clojure.lang.Var/resetThreadBindingFrame pf)))
           :cljs (let [t (aget c 3)]
                   (when t
                     (let [r (rv (processing-world*) r)]
                       (when-let [m (g r rw/R-BIND)] (s! r rw/R-BIND (read-back m))))
                     (reduce-kv (fn [_ _ [st outer]] (st outer)) nil @t))
                   (aset c 3 po)))
        (let [w (processing-world*) r (rv w r)]
          ;; a done run whose slice still holds the flag (a cleanup slice, or a
          ;; cancelled run unwinding) returns here: an explicit item
          ;; (Z#49); T13 retires it within that item, as T12 does (Z#34)
          (if (and (g r rw/R-SLICE) (== rw/ACT-DONE (gl r rw/R-ACT)))
            (do (s! r rw/R-SLICE false)
                (aset c 1 prev)
                (retire-check! w r)
                (commit! w [:slice-exit (g r rw/ID)]))
            (do (s! r rw/R-SLICE false)
                (aset c 1 prev)
                (retire-check! w r))))))))

(defn- ok-k [v] (complete! (processing-run*) v false))
(defn- err-k [t] (complete! (processing-run*) t true))

(defn- release-adopted! [w x]
  ;; §5.2: a task the new run did not re-spawn is cancelled
  (when (and (task? x) (rv w (g x rw/K-RUN))) (cancel! w (rv w (g x rw/K-RUN)) :org.replikativ.spindel.core/cancelled))
  (basis-release! w x))

(defn- take-rejected!
  "Z#83: the keyed rows rejected from the kept prefix (C-REJ) leave the
   basis, in one pass; returns them. They belong to the adoption basis."
  [w c]
  (when-let [rej (g c rw/C-REJ)]
    (s! c rw/C-REJ nil)
    (let [ids (into #{} (map #(g % rw/ID)) rej)
          basis (gm c rw/C-BASIS)
          n (acount basis)]
      (loop [i 0 j 0]
        (if (< i n)
          (let [x (rv w (anth basis i))]
            (if (contains? ids (g x rw/ID))
              (recur (inc i) j)
              (do (aput! basis j x) (recur (inc i) (inc j)))))
          (dotimes [_ (- n j)] (apop! basis))))
      rej)))

(defn- compare-dep-sites [a b]
  (compare (gl a rw/E-AT) (gl b rw/E-AT)))

(defn- order-deps! [ins]
  ;; Stable sort preserves allocation order within a site. The rows' sites
  ;; are immutable across overlays. Validate allocates in validity order.
  ;; Demotion pops the edges, so a restored run of distinct sites is
  ;; descending. Jolt's sort takes n log n even then. Reverse only a
  ;; strictly descending run so ties keep their allocation order.
  #?(:jolt (let [n (acount ins)]
             (loop [i 1]
               (cond
                 (>= i n) (when (> n 1) (java.util.Collections/reverse ins))
                 (pos? (compare-dep-sites (anth ins (dec i)) (anth ins i))) (recur (inc i))
                 :else (.sort ^java.util.ArrayList ins compare-dep-sites))))
     :clj (.sort ^java.util.ArrayList ins compare-dep-sites)
     :cljs (.sort ins compare-dep-sites)))

(defn- release-prefix! [w c]
  (when-let [kept (g c rw/C-KEPT-K)]
    ;; The same compaction releases rejected and skipped creations once.
    (s! c rw/C-REJ (into (or (g c rw/C-REJ) []) (vals kept)))
    (s! c rw/C-KEPT-K nil))
  (when-let [unread (g c rw/C-UNREAD)]
    (s! c rw/C-UNREAD nil)
    (let [ins (gm c rw/C-INS)
          n (acount ins)]
      (if (number? unread)
        (let [from (- n (long unread))]
          (dotimes [i unread] (unlink! w (rv w (anth ins (+ from i)))))
          (dotimes [_ unread] (apop! ins)))
        (loop [i 0 j 0]
          (if (< i n)
            (let [e (rv w (anth ins i))]
              (if (contains? unread (edge-site e))
                (do (unlink! w e) (recur (inc i) j))
                (do (aput! ins j e) (recur (inc i) (inc j)))))
            (do (dotimes [_ (- n j)] (apop! ins))
                (order-deps! ins))))))))

(defn- release-adoption! [w c]
  (s! c rw/C-KEPT-K nil)
  (s! c rw/C-UNREAD nil)
  (doseq [x (take-rejected! w c)] (release-adopted! w (rv w x)))
  (when-let [ab (g c rw/C-ADOPT)]
    (s! c rw/C-ADOPT nil)
    (dotimes [i (acount ab)] (release-adopted! w (rv w (anth ab i)))))
  (when-let [abk (g c rw/C-ADOPT-K)]
    (s! c rw/C-ADOPT-K nil)
    (doseq [x (vals abk)] (release-adopted! w (rv w x))))
  (when-let [bs (g c rw/C-ADOPT-BASE)]
    (s! c rw/C-ADOPT-BASE nil)
    (dotimes [i (acount bs)]
      (let [d (rv w (g (rv w (anth bs i)) rw/E-DEBTOR))]
        (base-del! d c)
        (ref-dec! w d)))))

(defn- drop-adoption!
  "Ends the references of an adoption basis `ab` (and its keyed part `abk`)
   and baselines `bs` that computation `c` no longer holds."
  [w c ab abk bs]
  (when ab (dotimes [i (acount ab)] (basis-release! w (rv w (anth ab i)))))
  (doseq [x (vals abk)] (basis-release! w (rv w x)))
  (when bs (dotimes [i (acount bs)]
             (let [d (rv w (g (rv w (anth bs i)) rw/E-DEBTOR))]
               (base-del! d c)
               (ref-dec! w d)))))

(defn- release-ownership!
  "A done task leaves its owner scope once its run has retired: until then the
   cleanup entry keeps it as a tombstone, and its owner chain (§3.2, Z#56)."
  [w k]
  (let [owner (rv w (g k rw/OWNER))]
    (when (and owner (not (fn? owner)) (== rw/T-SCOPE (gl owner rw/TYPE)))
      (when (hs/oset-del! (gm owner rw/S-TASKS) (id-of k))
        (ref-dec! w k))
      (remove-scope-if-empty! w owner))))

(declare link-done! link-cancelled!)

(defn- finish-task!
  "Sets a task's result and fires its creditors; ownership retention ends
   with its run (release-ownership!)."
  [w k v err?]
  (when-not (g k rw/K-DONE)
    (s! k rw/K-DONE true)
    (s! k rw/K-RESULT v)
    (s! k rw/K-ERR (boolean err?))
    (s! k rw/VERSION (inc (gl k rw/VERSION)))
    (settle! w k)
    (when-not (rv w (g k rw/K-RUN))
      (task-complete! w k)
      (release-ownership! w k))))

(defn- cutoff-changed?
  "T12's `=` cutoff (§3.4) for a current run of computation `x`: whether the
   result `[v err?]` publishes. A comparison that throws is a failed cutoff:
   the result publishes as changed."
  [x v err?]
  (or (nil? (g x rw/C-DONE-EPOCH))
      (not= (boolean err?) (boolean (g x rw/C-ERR)))
      (try (not= v (g x rw/C-RESULT))
           (catch #?(:clj Throwable :cljs :default) _ true))))

(defn- complete!
  "T12."
  [r v err?]
  (when (and r (== rw/ACT-ACTIVE (gl r rw/R-ACT)) (nil? (some-> (g r rw/R-FINS) :pending)))
    (let [w (processing-world*)
          x (rv w (g r rw/R-OF))]
      (when (and (logging? w) (comp? x))
        (coherence-evidence! w :complete r x [v err?]))
      (if (comp? x)
        ;; the cutoff runs user code (`=`): it is decided before the run is
        ;; done, so a throw cannot leave a done run without its completion
        (let [changed? (when (current? x r) (cutoff-changed? x v err?))]
          (s! r rw/R-ACT rw/ACT-DONE)
          (run-ended! w r)
          (when (some? changed?)
            (when changed?
              (s! x rw/VERSION (inc (gl x rw/VERSION)))
              (s! x rw/C-RESULT v)
              (s! x rw/C-ERR (boolean err?)))
            (s! x rw/C-DONE-EPOCH (g r rw/R-EPOCH))
            (release-prefix! w x)
            (release-adoption! w x))
          (when (live? x) (settle! w x))
          ;; T12 includes slice exit (the model folds it): retire now if allowed
          (s! r rw/R-SLICE false)
          (retire-check! w r)
          ;; §11.4: the produced result's identity, its control channel, and
          ;; for a current run the cutoff's outcome (:equal / :changed), which
          ;; replay consumes and never recomputes; :none for a stale run
          (commit! w [:complete (g r rw/ID) (if err? 2 1) [:identity v] [:control v]
                      (case changed? true :changed false :equal :none)]))
        (let [l (g x rw/K-LINK)
              ;; B3: decided from this run before it can retire, on the
              ;; error path of a realizer only
              retry? (and err? l (forked-retry? w r v))]
          (s! r rw/R-ACT rw/ACT-DONE)
          (run-ended! w r)
          ;; Q10: children not awaited and not detached are cancelled, in the
          ;; whole run-scope subtree (C1 R4)
          (when-let [s (rv w (g r rw/R-SROW))] (cancel-subtree! w s :org.replikativ.spindel.core/cancelled))
          ;; §5 (a): a router's worker ended; its tagged catch staged the outcome
          (when-let [rid (g x rw/K-ROUTER)]
            (let [rt (get (g w rw/W-ROUTERS) rid)
                  [tag o] (or (some-> (pk w rt) (g rw/RT-STAGED)) (if err? [:failed v] [:ended nil]))]
              (router-transition! w rt tag o)))
          (finish-task! w x v err?)
          (s! r rw/R-SLICE false)
          (retire-check! w r)
          (commit! w [:complete (g r rw/ID) (if err? 2 1) [:identity v] [:control v] :none])
          ;; a realizer's completion realizes its link in the next item (C0)
          (when l (link-done! w (rv w l) v err? retry?))))))
  nil)

;; ---------------------------------------------------------------------------
;; Dispatch (T5, T11)

(defn- earliest-fired [w c]
  (let [ins (g c rw/C-INS)]
    (loop [i 0]
      (when (< i (acount ins))
        (let [e (rv w (anth ins i))]
          (if (g e rw/E-ARMED) (recur (inc i)) i))))))

(defn- restore-ordinals!
  "T11 resume: the creation counts continue from the creations kept in the
   basis (§5.2): positional ordinals per site, keyed counts per [site K]."
  [w c r]
  (when-let [basis (g c rw/C-BASIS)]
    (when (pos? (acount basis))
      (let [ords (hs/vmap)]
        (dotimes [i (acount basis)]
          (let [key (g (rv w (anth basis i)) rw/KEY)]
            (if (vector? key)
              (let [sk (subvec key 0 2)
                    nxt (inc (long (nth key 2)))
                    kord (or (g r rw/R-KORD) {})]
                (when (> nxt (long (get kord sk 0))) (s! r rw/R-KORD (assoc kord sk nxt))))
              (let [key (long key)
                    ord (mod key 1048576)                 ; floors, as the encode: site -1 is negative
                    site (quot (- key ord) 1048576)       ; exact: key - ord is a multiple of 2^20
                    nxt (inc ord)
                    cur (long (or (hs/mget ords site) 0))]
                (when (> nxt cur) (hs/mput! ords site nxt))))))
        (s! r rw/R-ORD ords)))))

;; ---------------------------------------------------------------------------
;; Delta log (§4.4): a signal or cell keeps the deltas of its last writes,
;; truncated at a constant bound. X-DLOG is nil (nothing known before the
;; current version) or [from ds], `ds` holding one entry per version in
;; (from, version]. A write with unknown deltas (a plain write) resets it.

(def ^:no-doc ^:const delta-bound 32)

(defn- log-deltas! [x ver ds]
  (if (nil? ds)
    (s! x rw/X-DLOG nil)
    (let [[from l] (or (g x rw/X-DLOG) [(dec (long ver)) []])
          l (conj l ds)]
      (s! x rw/X-DLOG (if (> (count l) delta-bound)
                        [(inc (long from)) (into [] (subvec l 1))]
                        [from l])))))

(defn- deltas-since
  "The composed deltas of `x` since version `since`, or nil when they are
   not available (a plain write or truncation in between)."
  [x since]
  (when-let [[from l] (g x rw/X-DLOG)]
    (let [since (long since) from (long from)]
      (when (>= since from)
        (reduce into [] (subvec l (- since from)))))))

(defn- source-interval
  "D-V3: the interval `w` delivers from source `x`, with the provenance
   token [family source world] as numbers (no rows retained). Equal tokens
   with meeting versions denote one row state; a fork has its own world id."
  [w x old v ds seen version]
  (iv/source-interval old v ds seen version (:rank (g w rw/W-FAMILY)) (g x rw/ID) (g w rw/ID)))

(defn- resume-k
  "Resumes a parked body at `k` with `v`. A throw from the resumed code
   before its next suspension belongs to the handler that was in scope at
   the suspension (`ek`), as it would without the suspension: the lexical
   `try` around the effect has returned by now."
  [k ek v]
  (try (k v) (catch #?(:clj Throwable :cljs :default) t (ek t))))

(defn- baseline-version [e]
  (or (g e rw/E-SEEN) (g e rw/E-UNDELIVERED-BASE-VERSION)))

(defn- has-base?
  "The model's `has-base` of a dep edge (§4.4): it consumed a version (a
   track, a delivered await re-armed with its result, a reactivation edge),
   or its debtor is a signal or cell (an await's baseline). A pending await
   of a computation, task, deferred or link has none."
  [w e]
  (or (some? (baseline-version e))
      (let [d (rv w (g e rw/E-DEBTOR))]
        (and (source? d) (<= (gl d rw/X-KIND) rw/SRC-CELL)))))

(defn- cut-workers!
  "§4.1 at T11's cut: the routers the computation's runs made are bound to
   the run. Each worker whose obligation is still registered is cancelled,
   in the basis' order, whether its creation lies in the suffix or in the
   retained prefix: a later run never adopts it (it makes its own router)."
  [w c]
  (when-let [b (g c rw/C-BASIS)]
    (let [krs (loop [i 0 acc []]
                (if (< i (acount b))
                  (let [x (pk w (anth b i))
                        kr (when (and (task? x) (g x rw/K-ROUTER)) (g x rw/K-RUN))]
                    (recur (inc i) (if kr (conj acc kr) acc)))
                  acc))]
      (doseq [kr krs]
        (when-let [kr (rv w kr)] (cancel! w kr :org.replikativ.spindel.core/cancelled))))))

(defn- dispatch!
  "T11 (and T5 for first demand): starts the
   computation's next run, re-entering at its earliest fired dep edge when
   that site is re-entrant (X#2)."
  [w c]
  (s! c rw/C-QUEUED false)
  (when (needs-run? w c)
    (let [old (rv w (g c rw/C-RUN))
          initial? (and (not (g c rw/C-STARTED))
                        (== 1 (gl c rw/C-EPOCH)) (nil? (g c rw/C-ADOPT))
                        (nil? (g c rw/C-ADOPT-BASE))
                        (zero? (acount (g c rw/C-INS))))
          _ (when old (cancel! w old :org.replikativ.spindel.core/cancelled))
          _ (cut-workers! w c)
          rej (take-rejected! w c)
          _ (when (or (g c rw/C-UNREAD) (g c rw/C-KEPT-K))
              (release-prefix! w c)
              (doseq [x (take-rejected! w c)] (release-adopted! w (rv w x))))
          ins (gm c rw/C-INS)
          restart? (g c rw/C-RESTART)
          ei (when-not restart? (earliest-fired w c))
          e (when ei (rv w (anth ins ei)))
          epoch (gl c rw/C-EPOCH) ; expiry firings are visible; cut-induced firings must stale this run
          k (when e (g e rw/E-CONT))
          body? (nil? k)
          at (if e (gl e rw/E-AT) -1)]
      (s! c rw/C-RESTART false)
      ;; The cut (`comp-cut-row`): the latest suffix replaces the adoption
      ;; basis and baselines, also when it is empty. The previous ones are
      ;; dropped once the suffix holds its references; Rule R cancels a
      ;; task nothing else retains (§3.3 step 1.2).
      (let [old-ab (g c rw/C-ADOPT)
            old-abk (g c rw/C-ADOPT-K)
            old-bs (g c rw/C-ADOPT-BASE)]
        (s! c rw/C-ADOPT nil)
        (s! c rw/C-ADOPT-K nil)
        (s! c rw/C-ADOPT-BASE nil)
        ;; Suffix: dep edges after E are removed; those with a baseline keep
        ;; their debtors through the adoption baselines (§4.4, Z#21; the
        ;; model's `bases-of`). The baselines take their references before
        ;; any suffix edge is unlinked.
        (let [keep (if ei (inc (long ei)) 0)]
          (when (> (acount ins) keep)
            (let [bs (alist)
                  gone (alist)]
              (loop []
                (when (> (acount ins) keep)
                  (let [x (rv w (apop! ins))]
                    (when (has-base? w x)
                      (let [d (rv w (g x rw/E-DEBTOR))]
                        (ref-inc! d)
                        (base-add! d c))
                      (aadd! bs x))
                    (aadd! gone x))
                  (recur)))
              ;; an edge whose debtor took a baseline is a move (§10.10);
              ;; `has-base?` reads the edge alone, so it answers as above
              (dotimes [i (acount gone)]
                (let [e (anth gone i)] (unlink! w e (has-base? w e))))
              (s! c rw/C-ADOPT-BASE bs))))
        (when (and e body? (pos? (acount ins)))
          (s! c rw/C-UNREAD (acount ins)))
        ;; Suffix creations become the adoption basis: keyed ones (Z#82) by
        ;; their creation key, positional ones in a list. The rows the last
        ;; run rejected from the basis (Z#83) were adoption rows: dropped.
        (let [basis (g c rw/C-BASIS)]
          (when (and basis (pos? (acount basis)))
            (let [ab (alist)
                  kept (alist)
                  abk (loop [i 0 abk (transient {})]
                        (if (< i (acount basis))
                          (let [x (rv w (anth basis i))]
                            (if (or restart? (> (gl x rw/AT) at))
                              (let [key (g x rw/KEY)]
                                (if (vector? key)
                                  (recur (inc i) (assoc! abk key x))
                                  (do (aadd! ab x) (recur (inc i) abk))))
                              (do (aadd! kept x) (recur (inc i) abk))))
                          (persistent! abk)))]
              (s! c rw/C-BASIS kept)
              (s! c rw/C-ADOPT ab)
              (s! c rw/C-ADOPT-K (not-empty abk))
              ;; A run that restarts from the body (E without a continuation)
              ;; counts its creations afresh, so it re-creates the kept prefix
              ;; too. The index holds every creation still awaiting a revisit.
              (when (and e body? (pos? (acount kept)))
                (s! c rw/C-KEPT-K (loop [i 0 kk {}]
                                    (if (< i (acount kept))
                                      (let [x (anth kept i) key (g x rw/KEY)]
                                        (recur (inc i) (assoc kk key x)))
                                      kk))))))
          (drop-adoption! w c old-ab old-abk old-bs)
          (doseq [x rej] (basis-release! w (rv w x)))))
      ;; A forced restart cut all the old edges above. An empty INS
      ;; after that cut is not evidence of a fresh T5 demand.
      (let [t5? (and initial? (not restart?) (nil? e))
            r (new-run! w (alloc-ids! w 2) c epoch)
            ;; E is consumed in this commit (T11): re-armed with its delivery
            go (if (and e k)
                 (let [d (rv w (g e rw/E-DEBTOR))]
                   (restore-ordinals! w c r)
                   (s! r rw/R-CURSOR (acount ins))
                   (s! r rw/R-EIDX (inc at))
                   (s! e rw/E-ARMED true)
                   (let [track? (g e rw/E-TRACK)
                         seen (when track? (baseline-version e))
                         version (g d rw/VERSION)
                         ds (when (some? seen) (deltas-since d seen))]
                     (s! e rw/E-SEEN version)
                     (when (final? d) (remove-dep! w e))
                     (if track?
                       (let [old (g e rw/E-BASE) v (g d rw/X-VALUE)
                             ek (g e rw/E-ERRK)]
                         (s! e rw/E-BASE v)
                         (when (logging? w)
                           (coherence-evidence! w :resume r k at d [v false] (final? d)))
                         #(resume-k k ek (source-interval w d old v ds seen version)))
                       (let [[v err? :as res] (debtor-result d)
                             ek (g e rw/E-ERRK)]
                         (when (logging? w)
                           (coherence-evidence! w :resume r k at d res (final? d)))
                         (when (and (source? d) (not (deferred? d))) (s! e rw/E-BASE v))
                         (if err? #(ek v) #(resume-k k ek v))))))
                 ;; Restart from the body. E (if any) is re-armed (removed if its
                 ;; debtor is final); its baseline advances when the new run reads
                 ;; it (Z#22).
                 (do (when e
                       (if (final? (rv w (g e rw/E-DEBTOR))) (remove-dep! w e) (s! e rw/E-ARMED true)))
                     #((g c rw/C-BODY) ok-k err-k)))]
        (commit! w [(if t5? :start :dispatch) (g c rw/ID) (g r rw/ID)])
        ;; the new run's first slice is a scheduling choice (D0)
        (s! r rw/R-SLICE true)
        (commit! w [:schedule (g r rw/ID)])
        (slice! r go)))))

;; ---------------------------------------------------------------------------
;; Body effects

(defn- valid-run
  "The active run if an effect token is valid (§2): the run exists, holds the
   slice and is not done."
  []
  (let [r (processing-run*)]
    (when-not r (throw (invalid-ex :outside-body "effect outside a body")))
    (when (and (g r rw/R-SLICE) (not (== rw/ACT-DONE (gl r rw/R-ACT)))) r)))

(defn ^:no-doc in-task?
  "Engine layers: whether this thread runs a slice of a task body now, not of
   a computation's."
  []
  (let [r (processing-run*)]
    (boolean (and r (not (comp? (rv (processing-world*) (g r rw/R-OF))))))))

(defn ^:no-doc isolated-task-turn?
  "A running task with no other live runs or pending lexical finalizers in
  its world. For a compiler which can replace an unobservable child call."
  []
  (when-let [r (processing-run*)]
    (let [w (processing-world*)]
      (and (g r rw/R-SLICE)
           (== 1 (gl w rw/W-RUNS))
           (zero? (fins r))
           (not (comp? (rv w (g r rw/R-OF))))))))

(defn- unwind!
  "An effect of a cancelled run: with open finally regions the body unwinds
   through `ek` (the cleanup continues in this slice, B8); otherwise the
   continuation is dropped (L4)."
  [ek]
  (let [r (processing-run*)]
    (when (and r (g r rw/R-SLICE) (== rw/ACT-DONE (gl r rw/R-ACT)) (pos? (fins r)))
      (ek (cancelled-ex :org.replikativ.spindel.core/cancelled)))))

(defn- next-at! ^long [r]
  (let [at (gl r rw/R-EIDX)]
    (s! r rw/R-EIDX (inc at))
    at))

(defn- adoption-baseline!
  "Consumes a suffix baseline for (at, d) (§4.4)."
  [w c at d]
  (when-let [bs (gm c rw/C-ADOPT-BASE)]
    (loop [i 0]
      (when (< i (acount bs))
        (let [x (rv w (anth bs i))]
          (if (and (== at (gl x rw/E-AT)) (identical? d (rv w (g x rw/E-DEBTOR))))
            (do (aput! bs i (rv w (anth bs (dec (acount bs)))))
                (apop! bs)
                (base-del! d c)
                (ref-dec! w d true)       ; a move: the new edge holds d (§10.10)
                x)
            (recur (inc i))))))))

(defn- raise-rank!
  "I12 by height adjustment: `c` must rank above `d`. Raising propagates to
   c's creditors; reaching `d` again means the new edge closes a cycle. The
   raise is planned first and written only when it closes no cycle: a
   refused edge (:org.replikativ.spindel.core/cycle) changes no rank."
  [w c d]
  (let [need (inc (gl d rw/C-RANK))]
    (if (>= (gl c rw/C-RANK) need)
      true
      (let [plan (loop [todo [[c need]] plan {}]
                   (if-let [[x n] (peek todo)]
                     (let [todo (pop todo)
                           id (g x rw/ID)
                           cur (max (gl x rw/C-RANK) (long (or (second (get plan id)) 0)))]
                       (cond
                         (identical? x d) nil
                         (>= cur (long n)) (recur todo plan)
                         :else
                         (let [outs (g x rw/OUTS)]
                           (recur (loop [i 0 todo todo]
                                    (if (< i (acount outs))
                                      (let [e (rv w (anth outs i))]
                                        (recur (inc i)
                                               (if (== rw/EK-DEP (gl e rw/E-KIND))
                                                 (conj todo [(rv w (g e rw/E-CRED)) (inc (long n))])
                                                 todo)))
                                      todo))
                                  (assoc plan id [x n])))))
                     plan))]
        (if (nil? plan)
          false
          (do (doseq [[x n] (vals plan)] (s! x rw/C-RANK n))
              true))))))

(defn ^:no-doc cycle-ex [c d]
  (invalid-ex :cycle "dependency cycle" {:rows [(g c rw/ID) (g d rw/ID)]}))

(defn- revisit-dep! [w c d at unread]
  ;; Before any reshape the unread candidates are exactly the tail of INS.
  ;; This path needs no per-edge index and does not allocate a lookup key.
  (loop [pending unread]
    (if (number? pending)
      (let [ins (g c rw/C-INS) n (acount ins)
            from (- n (long pending)) e (rv w (anth ins from))]
        (if (and (== at (gl e rw/E-AT)) (identical? d (rv w (g e rw/E-DEBTOR))))
          (do (s! c rw/C-UNREAD (fewer-unread pending)) e)
          (let [sites (loop [i from m {}]
                        (if (< i n)
                          (let [edge (rv w (anth ins i))]
                            (recur (inc i) (assoc m (edge-site edge) edge)))
                          m))]
            (s! c rw/C-UNREAD sites)
            (recur sites))))
      ;; Keep the map, even when empty: new edges append until the single
      ;; ordering pass at completion, replacement or demotion.
      (let [site [at (g d rw/ID)]]
        (when-let [e (get pending site)]
          (s! c rw/C-UNREAD (dissoc pending site))
          (rv w e))))))

(defn- site-edge!
  "The dep edge of `c` at site `at` on `d`: reused when the prefix already
   has it, otherwise created. Returns [edge reused?]. Computation debtors
   have already passed T6's cycle check."
  [w r c d at k ek edges]
  (let [unread (g c rw/C-UNREAD)]
    (if-let [e (when unread (revisit-dep! w c d at unread))]
      (do (s! e rw/E-CONT k) (s! e rw/E-ERRK ek)
          (s! r rw/R-CURSOR (inc (gl r rw/R-CURSOR)))
          [e true])
      (do (when (and (comp? d) (not (raise-rank! w c d)))
            (throw (invalid-ex :invariant "admitted dependency violates I12")))
          (let [e (if edges
                    (item-edge! w edges rw/EK-DEP c d at)
                    (link! w rw/EK-DEP c d at))]
            (s! e rw/E-CONT k) (s! e rw/E-ERRK ek)
            (aadd! (gm c rw/C-INS) e)
            (s! r rw/R-CURSOR (inc (gl r rw/R-CURSOR)))
            [e false])))))

(defn- reentrant-k
  "§2: `cont` is the continuation only for `one` awaits in a run without
   finalizers (no open region and no running finally clause) or resources.
   A site inside a running clause is not re-entrant: T11 would resume the
   new run inside a clause it never entered (B3, B8)."
  [r k]
  (when (and (no-finalizers? r) (nil? (g r rw/R-RES))) k))

(defn- running-finalizer?
  #?(:clj {:inline (fn [] `(when-let [r# (processing-run*)] (pos? (long (or (g r# rw/R-INFIN) 0)))))})
  []
  (when-let [r (processing-run*)] (pos? (long (or (g r rw/R-INFIN) 0)))))

(defn- finalizer-refusal []
  (when (running-finalizer?)
    (invalid-ex :finalizer "effect outside the lexical finalizer domain")))

(defn ^:no-doc require-body! []
  (prohibit-initializer-reentry!)
  (when-let [refusal (finalizer-refusal)] (throw refusal)))

(defn ^:no-doc refuse-in-finalizer!
  "Throws the :finalizer refusal when this thread runs a lexical finalizer
   (the domain check of a host operation on another world, made before
   anything else)."
  []
  (when-let [refusal (finalizer-refusal)] (throw refusal)))

(defn ^:no-doc guard-catch!
  "An ordinary catch outside a canceled run's finalizer may not resume
   the protected body. A catch executing inside the finalizer stays local."
  []
  (when-let [r (processing-run*)]
    (when (and (== 1 (gl r rw/R-MODE)) (zero? (long (or (g r rw/R-INFIN) 0))))
      (throw (cancelled-ex :org.replikativ.spindel.core/cancelled)))))

(defn ^:no-doc enter-finally!
  "Body contract: a `finally` region opens (rewritten by the body macros)."
  []
  (require-body!)
  (when-let [r (processing-run*)]
    (let [state (g r rw/R-FINS)
          region (inc (long (or (:generation state) 0)))]
      (s! r rw/R-FINS (assoc state :generation region :regions (conj (or (:regions state) []) region)))
      (commit! (processing-world*) [:finally-enter (g r rw/ID) region]))))

(defn ^:no-doc lexical-result
  "Verification view of the value actually carried by a continuation. Only
   the engine's own wrapper is opened (§11.4: a user error is not read)."
  [[value error?]]
  (if (and error? (lexical-failure? value))
    (lexical-parts value)
    [value []]))

(defn- engine-cancelled?
  "Whether `x` is the engine's cancelled signal (§11.4: not read)."
  [x]
  (= 1 (control-id x)))

(defn- log-result [outcome]
  (let [[primary failures] (lexical-result outcome)]
    [[:opaque primary] [:opaque-seq failures]]))

(defn ^:no-doc exit-finally!
  "A `finally` region closes; its block runs now (C1 W4: the run is in a
   finally clause until `leave-finalizer!`)."
  []
  (when-let [r (processing-run*)]
    (s! r rw/R-FINS (update (g r rw/R-FINS) :regions pop))
    (s! r rw/R-INFIN (inc (long (or (g r rw/R-INFIN) 0))))
    (commit! (processing-world*) (if-let [[region [v error?] k ek] (:pending (g r rw/R-FINS))]
                                   [:finalizer-enter (id-of r) region (if error? 2 1) (log-result [v error?]) [:opaque k] [:opaque ek]]
                                   [:finally-exit (id-of r)]))))

(defn ^:no-doc leave-finalizer!
  "The finally clause entered by `exit-finally!` ended (also by a throw).
   Without a running clause it is refused, as in the model (a refused log
   entry), and throws: the body broke the region protocol."
  ([] (leave-finalizer! nil nil nil) nil)
  ([outcome delivered request-cut]
   (when-let [r (processing-run*)]
     (let [boundary (:pending (g r rw/R-FINS))
           n (long (or (g r rw/R-INFIN) 0))]
       (if (zero? n)
         (do (refuse! (processing-world*) [:finally-leave (g r rw/ID)])
             (throw (invalid-ex :finalizer "finally-leave without a running finally clause (B3)" {:op :finally-leave})))
         (do (s! r rw/R-FINS (dissoc (g r rw/R-FINS) :pending))
             (s! r rw/R-INFIN (dec n))
             (receipt-commit! (processing-world*) (if (and boundary outcome)
                                                    (let [[region [_ body-failed?] k ek] boundary
                                                          route (cond (== 1 (gl r rw/R-MODE)) :cancelled
                                                                      (or body-failed? (second outcome)) :unwind
                                                                      :else :returned)]
                                                      [:finalizer-exit (id-of r) region (if (second outcome) 2 1)
                                                       [:opaque (first outcome)] route [:opaque (if (= :returned route) k ek)]
                                                       (if (= :cancelled route) (engine-cancelled? (first delivered)) (log-result delivered)) (first request-cut) (second request-cut)])
                                                    [:finally-leave (id-of r)]))))))))

(defn ^:no-doc begin-finalizer!
  "T23. Keep the protected outcome on the run until the clause exits."
  [outcome k ek]
  (let [r (processing-run*)]
    (when (or (not (pos? (fins r))) (:pending (g r rw/R-FINS)))
      (throw (invalid-ex :finalizer "no open lexical region at finalizer entry")))
    (s! r rw/R-FINS (assoc (g r rw/R-FINS) :pending [(peek (:regions (g r rw/R-FINS))) outcome k ek]))
    (exit-finally!)))

(declare continue! close-event!)

(defn ^:no-doc log-cleanup-failure! [event]
  (log/error :world/cancellation-cleanup-failure event))

(defn ^:no-doc finish-finalizer!
  "T26. Clear the boundary before resuming its saved outer continuation."
  [[failure failed?]]
  (let [r (processing-run*)
        [region [body body-failed?] k ek] (:pending (g r rw/R-FINS))
        w (processing-world*)
        cancellation-failure? (and failed? (== 1 (gl r rw/R-MODE)))
        request-cut (when (or cancellation-failure? (logging? w))
                      (with-close-lock w #(vector (some? (g w rw/W-CLOSE))
                                                  (when (logging? w)
                                                    (close-event! w [:finalizer-cut (id-of w) (id-of r) region])))))]
    (when cancellation-failure?
      (let [run (id-of r) release (gl r rw/R-EIDX)]
        (if (first request-cut)
          (with-close-lock w #(s! w rw/W-CLOSE-FAILURES
                                  (update (or (g w rw/W-CLOSE-FAILURES) (sorted-map)) run
                                          (fnil conj []) [region release failure])))
          (let [event {:world (id-of w) :run run :region region :release release :error failure}]
            (aadd! (g w rw/W-AFTER) #(log-cleanup-failure! event))))))
    (let [outcome
          (cond
            (== 1 (gl r rw/R-MODE)) [(cancelled-ex :org.replikativ.spindel.core/cancelled) true]
            (and failed? body-failed?)
            (let [[cause prior] (when (lexical-failure? body) (lexical-parts body))]
              [(lexical-failure (conj (vec prior) failure) (if prior cause body)) true])
            failed? [failure true]
            :else [body body-failed?])]
      (let [index (leave-finalizer! [failure failed?] outcome request-cut)]
      ;; Leave the clause's catch frame before the outer continuation runs.
        (if-let [log (g w rw/W-LOG)]
          (let [i index
                failed? (second outcome)
                receiver (if failed? ek k)
                deliver (fn [v]
                          (let [receipt [(intern-opaque! w receiver) failed? (engine-cancelled? v)
                                         (opaque-item w (log-result [v failed?]))]
                                entry (assoc (anth log i) :handoff receipt)]
                            #?(:clj (.set ^java.util.ArrayList log i entry) :cljs (aset log i entry)))
                          (receiver v))]
            (pr/->thunk #(continue! outcome (if failed? k deliver) (if failed? deliver ek))))
          (pr/->thunk #(continue! outcome k ek)))))))

(defn- kind-ok?
  "The kinds a host source operation applies to (the model's writable,
   deliverable, open-kind, takeable and t20-pin guards)."
  [x op]
  (case op
    (:cancel-task :fork-local? :join :detach) (task? x)
    :rerun (comp? x)
    :permits (and (source? x) (== rw/SRC-SEMAPHORE (gl x rw/X-KIND)))
    (:position :subscribe :append :close-stream) (stream? x)
    (:close :offer) (or (stream? x) (mailbox? x))
    (:ready? :position-id :unsubscribe) (link? x)
    (:write :swap :swap-deltas :swap-changed! :swap-await) (and (source? x) (<= (gl x rw/X-KIND) rw/SRC-CELL))
    ;; a router's reply is settled by its router only (§4.2)
    :deliver (and (source? x) (== rw/SRC-DEFERRED (gl x rw/X-KIND)) (not (g x rw/X-REPLY)))
    (:post :put) (mailbox? x)
    :release (and (source? x) (== rw/SRC-SEMAPHORE (gl x rw/X-KIND)))
    :take (and (source? x) (<= rw/SRC-MAILBOX (gl x rw/X-KIND) rw/SRC-SEMAPHORE))
    ;; tasks too (a pin keeps a task's row and result, e.g. tooling); the
    ;; model's t20-pin takes computations and sources only (to be widened)
    :pin (or (comp? x) (source? x) (task? x))))

(def ^:private kind-msg
  {:write "write! is for signals and cells" :deliver "deliver! is for deferreds"
   :post "post! is for mailboxes" :release "release is for semaphores"
   :take "take!/acquire! are for mailboxes and semaphores" :pin "pin! is for computations, tasks and sources"})

(declare await-group!)

(defn ^:no-doc track-effect!
  "T7, on signals and cells (Z#54)."
  [x k ek]
  (if-let [refusal (finalizer-refusal)]
    (do (refuse! (processing-world*) [:track (id-of (processing-run*)) (id-of x) [:opaque k] 0])
        (ek refusal))
    (if-not (and (source? x) (<= (gl x rw/X-KIND) rw/SRC-CELL))
      (ek (invalid-ex :track "track is for signals and cells"))
      (if-let [r (valid-run)]
        (let [w (processing-world*)
              c (rv w (g r rw/R-OF))]
          (cond
            (not (comp? c))
            ;; Inside a task: a snapshot read with no edge (Q1, Z#19).
            (do (next-at! r)
                (commit! w [:track (g r rw/ID) (g x rw/ID) [:opaque k] 0])
                (k (iv/interval (g x rw/X-VALUE))))
            ;; A stale T7 cannot deliver an interval. Wire its read as T6 one;
            ;; T9 invalidates and the replacement gets its own delivery.
            (not (current? c r)) (await-group! [x] :one k ek true)
            :else
            (let [at (next-at! r)
                  [e reused?] (site-edge! w r c x at (reentrant-k r k) ek nil)
                  v (g x rw/X-VALUE)
                  b (when-not reused? (adoption-baseline! w c at x))
                  old (if reused? (g e rw/E-BASE) (when b (g b rw/E-BASE)))
                  seen (cond reused? (baseline-version e) b (baseline-version b))
                  version (g x rw/VERSION)
                  ds (when (some? seen) (deltas-since x seen))]
              (when (logging? w)
                (when-let [kk (g e rw/E-CONT)] (coherence-evidence! w :capture r kk))
                (coherence-evidence! w :read r at x [v false] (final? x)))
              (s! e rw/E-TRACK true)
              (s! e rw/E-BASE v)
              (s! e rw/E-SEEN version)
              (s! e rw/E-ARMED true)
          ;; Z#48: a closed (final) source delivers once; its edge is consumed
              (when (final? x) (remove-dep! w e))
              (commit! w [:track (g r rw/ID) (g x rw/ID) [:opaque k] (if reused? 0 (g e rw/ID))])
              (k (source-interval w x old v ds seen version)))))
        (unwind! ek)))))

(defn- new-activation! [w aid r mode k ek ^objects members ^objects slots remaining]
  (let [a (rw/new-row (g w rw/W-EPOCH) (g w rw/ID) rw/A-SIZE)]
    (s! a rw/TYPE rw/T-ACT)
    (s! a rw/ID aid)
    (s! a rw/A-RUN r)
    (s! a rw/A-MODE mode)
    (s! a rw/A-SLOTS slots)
    (s! a rw/A-MEMBERS members)
    (s! a rw/A-REMAINING remaining)
    (s! a rw/A-R k)
    (s! a rw/A-E ek)
    (s! a rw/A-INLINE true)
    (register! w a)))

(defn- park! [r a]
  (s! r rw/R-ACTV a)
  (s! r rw/R-ACT rw/ACT-PARKED)
  (s! r rw/R-SLICE false))

(defn- group-result
  "The delivery of a complete activation: `one` its slot, `all` the vector of
   values (or, fail-fast, its first error: Z#61), `any` the winning slot."
  [mode ^objects slots winner]
  (case mode
    :one (aget slots 0)
    :any (aget slots (int winner))
    :select (let [[v err?] (aget slots (int winner))]
              (if err? [(closed-ex winner) true] [[winner v] false]))
    :all (if (some? winner)
           (aget slots (int winner))
           (let [n (alength slots)]
             (loop [i 0 acc (transient [])]
               (if (< i n)
                 (let [[v err?] (aget slots i)]
                   (if err? [v true] (recur (inc i) (conj! acc v))))
                 [(persistent! acc) false]))))))

(defn- continue! [res k ek]
  (let [[v err?] res] (if err? (ek v) (resume-k k ek v))))

(defn- cancel-losers!
  "`any` in a task run: loser tasks created by the run, with no other
   creditor, are cancelled (T6)."
  [w r ^objects members]
  (let [s (rv w (g r rw/R-SROW))]
    (dotimes [i (alength members)]
      (when-let [e (rv w (aget members i))]
        (let [d (rv w (g e rw/E-DEBTOR))]
          (when (and s (task? d) (identical? s (rv w (g d rw/OWNER)))
                     (== 1 (acount (g d rw/OUTS))) (rv w (g d rw/K-RUN)))
            (cancel! w (rv w (g d rw/K-RUN)) :org.replikativ.spindel.core/cancelled)))))))

(defn- resume-at-fill!
  "T6/T9: a complete activation resumes its run in the filling commit: the
   activation goes, the run becomes active, and its slice waits for a
   scheduling choice ([:schedule r]). An activation whose awaiting frame is
   still on the host stack continues there instead (I10)."
  [w a]
  (let [r (rv w (g a rw/A-RUN))]
    (s! r rw/R-ACTV nil)
    (s! r rw/R-ACT rw/ACT-ACTIVE)
    (when (and (or (= :any (g a rw/A-MODE)) (and (= :all (g a rw/A-MODE)) (some? (g a rw/A-WINNER))))
               (not (comp? (rv w (g r rw/R-OF)))))
      (cancel-losers! w r (g a rw/A-MEMBERS)))
    (release-members! w a)
    (s! a rw/A-RESULT (group-result (g a rw/A-MODE) (g a rw/A-SLOTS) (g a rw/A-WINNER)))
    (s! a rw/A-RESUMED true)
    (when-not (g a rw/A-INLINE)
      (aadd! (g w rw/W-RESUME) a))))

(declare notify-blocked-walk!)

(defn- notify-blocked!
  "§4.5.6-7: `x` parked. Creditors with a marked edge from it may now be
   eligible, and entities parked on it may now be blocked in turn."
  [x ^long depth]
  (if (>= depth 64)
    (notify-blocked-walk! x)
    (let [w (processing-world*)
          outs (g x rw/OUTS)]
      (dotimes [i (acount outs)]
        ;; an edge's kind never changes after link!: read it from the reference,
        ;; so an observe edge a fork inherited is neither viewed nor copied
        (let [e0 (anth outs i)
              k (gl e0 rw/E-KIND)]
          (cond
            (== k rw/EK-DEP)
            (let [e (peek-row w e0)
                  c (rv w (g e rw/E-CRED))]
              (when (g e rw/E-MARKED) (maybe-schedule! w c))
              (when (g e rw/E-ACT) (notify-blocked! c (inc depth))))
            (== k rw/EK-WAIT)
            (let [e (peek-row w e0)
                  a (rv w (g e rw/E-CRED))]
              (when (and (some? a) (not (host-cred? a)) (act? a))
                (notify-blocked! (rv w (g (rv w (g a rw/A-RUN)) rw/R-OF)) (inc depth))))))))))

(defn- notify-blocked-walk!
  "notify-blocked! from depth 64 on: the same propagation as a worklist,
   each entity once (a cycle of waits ends it)."
  [x0]
  (let [w (processing-world*)]
    (loop [todo [x0] seen #{}]
      (when-let [x (peek todo)]
        (let [todo (pop todo)
              id (g x rw/ID)]
          (if (contains? seen id)
            (recur todo seen)
            (let [outs (g x rw/OUTS)
                  todo (loop [i 0 todo todo]
                         (if (< i (acount outs))
                           (let [e0 (anth outs i)
                                 k (gl e0 rw/E-KIND)]
                             (recur (inc i)
                                    (cond
                                      (== k rw/EK-DEP)
                                      (let [e (peek-row w e0)
                                            c (rv w (g e rw/E-CRED))]
                                        (when (g e rw/E-MARKED) (maybe-schedule! w c))
                                        (if (g e rw/E-ACT) (conj todo c) todo))
                                      (== k rw/EK-WAIT)
                                      (let [e (peek-row w e0)
                                            a (rv w (g e rw/E-CRED))]
                                        (if (and (some? a) (not (host-cred? a)) (act? a))
                                          (conj todo (rv w (g (rv w (g a rw/A-RUN)) rw/R-OF)))
                                          todo))
                                      :else todo)))
                           todo))]
              (recur todo (conj seen id)))))))))

(defn- mine-of
  "The `any` loser candidates of an await (T6): member tasks the run created
   (owned by its run scope)."
  [w r ds]
  (let [s (rv w (g r rw/R-SROW))]
    (vec (for [d ds :let [d (row-view-of w d)]
               :when (and (task? d) s (identical? s (rv w (g d rw/OWNER))))]
           (g d rw/ID)))))

(declare validity-debtor)

(defn- comp-debtors
  "The computation debtors `y` depends on: its live dep edges, or for an
   idle `y` the debtors its validity records (the edges a reactivation
   would re-link)."
  [w y]
  (if (g y rw/C-IDLE)
    (let [vs (g y rw/C-VALIDITY)]
      ;; a fresh one is never reactivated: its validity re-links nothing
      (if (and (sequential? vs) (some? (g y rw/C-DONE-EPOCH)))
        (into [] (keep (fn [e] (let [d (validity-debtor w e)] (when (and d (comp? d)) d)))) vs)
        []))
    (let [ins (g y rw/C-INS)]
      (loop [i 0 acc []]
        (if (and ins (< i (acount ins)))
          (let [e (peek-row w (anth ins i))
                d (peek-row w (g e rw/E-DEBTOR))]
            (recur (inc i) (if (and d (comp? d)) (conj acc d) acc)))
          acc)))))

(defn- await-cycle
  "T6's cycle check on the unchanged world (the model's await-cycle, before
   any reactivation, edge or raise): the first computation member from
   which `x` is reachable through computation debtors, or nil."
  [w x ds]
  (let [xid (long (g x rw/ID))]
    (some (fn [h]
            (let [d (row-view-of w h)]
              (when (comp? d)
                (loop [todo [d] seen #{}]
                  (when-let [y (peek todo)]
                    (let [todo (pop todo) id (long (g y rw/ID))]
                      (cond (== id xid) d
                            (contains? seen id) (recur todo seen)
                            :else (recur (into todo (comp-debtors w y)) (conj seen id)))))))))
          ds)))

(defn- await-state [w r]
  {:next-id (peek-id w) :effect-index (gl r rw/R-EIDX) :cursor (gl r rw/R-CURSOR)})

(defn- refuse-await! [w r before item]
  (refuse! w item {:before before :after (await-state w r)}))

(declare resume-act!)

;; A slice that parks on a fresh debtor ordinarily calls it on the host
;; stack, then resumes before demanding the next sibling. Beyond this
;; many nested slices, keep those same return points on an explicit stack.
(def ^:private ^:const inline-demand-depth 16)

(defn- inline-resumable? [w r a]
  (and (g a rw/A-RESUMED) (== rw/ACT-ACTIVE (gl r rw/R-ACT)) (run-current? w r)))

(defn- leave-inline-await! [w a]
  (s! a rw/A-INLINE false)
  (when (g a rw/A-RESUMED) (aadd! (g w rw/W-RESUME) a))
  nil)

(defn- finish-parked-demand! [w r a k ek]
  (if (inline-resumable? w r a)
    (do (s! r rw/R-SLICE true)
        (set-active! r)
        (commit! w [:schedule (g r rw/ID)])
        (continue! (g a rw/A-RESULT) k ek))
    (leave-inline-await! w a)))

(defn- demand-member! [w ^objects members i]
  ;; T6 has admitted this read. A sibling may release the public handle
  ;; before its turn. Its outstanding edge still owns the debtor (T19).
  (when-let [e (rv w (aget members i))]
    (demand! w (rv w (g e rw/E-DEBTOR)))))

(defn- step-demand-frame! [w frames root]
  (let [^objects frame (anth frames (dec (acount frames)))
        a (rv w (aget frame 0)) i (long (aget frame 1))
        ^objects members (g a rw/A-MEMBERS)]
    (if (and (< i (alength members)) (not (act-done? a)))
      (do (aset frame 1 #?(:clj (Long/valueOf (inc i)) :cljs (inc i)))
          (demand-member! w members i))
      (do (apop! frames)
          ;; The root still has its original slice below the loop. Resume
          ;; each other activation with its run's saved bindings.
          (when-not (identical? frame root)
            (if (inline-resumable? w (rv w (g a rw/A-RUN)) a)
              (resume-act! w a)
              (leave-inline-await! w a)))))))

(defn- deep-demand! [w r a k ek]
  ;; Inside a deep dispatch the current slice can return as soon as it
  ;; parks. Its frame retains the activation and the next member index.
  ;; A child frame is popped and resumed before its parent's next member.
  (let [context (ctx) previous (aget context 7)
        frame (object-array [a 0])]
    (if (and previous (identical? w (nth previous 0)))
      (do (aadd! (nth previous 1) frame) nil)
      (let [frames (alist)]
        (aadd! frames frame)
        (aset context 7 [w frames])
        (try
          (while (pos? (acount frames)) (step-demand-frame! w frames frame))
          (finally (aset context 7 previous)))
        (finish-parked-demand! w r a k ek)))))

(defn- await-group!
  "T6: an activation over `ds` with `mode` (:one :all :any). A cycle is
   refused before anything changes (the model's refusal is atomic)."
  [ds mode k ek track?]
  (if-let [r (valid-run)]
    (let [w (processing-world*)
          x (peek-row w (g r rw/R-OF))
          in-comp? (comp? x)
          before (when (and in-comp? (logging? w)) (await-state w r))]
      (if-let [d (when in-comp? (await-cycle w x ds))]
        (do (when before
              (refuse-await! w r before [:await (id-of r) (mapv #(id-of (row-view-of w %)) ds) mode (:next-id before)]))
            (ek (cycle-ex x d)))
        (let [x (rv w (g r rw/R-OF))
              at (next-at! r)
              edges (alist)
              n (long (count ds))
              by-debtor (when (> n 1) (hs/imap))
              members (object-array n)
              slots (object-array n)
          ;; group sites restart (Y#3); `one` sites re-enter when allowed (§2)
              kk (when (= mode :one) (reentrant-k r k))]
          (when (and kk in-comp? (logging? w))
            (coherence-evidence! w :capture r kk))
          ;; Reactivation restores only edges already walked by await-cycle.
          ;; The member edges all leave x, so none can create a new path to x.
          (dotimes [i n]
            (let [d (row-of (nth ds i))]
              (when (and (comp? d) (g d rw/C-IDLE)) (validate! w d edges))))
          ;; A repeated debtor shares its first slot's member, including an
          ;; edge-less ready read whose member ID was consumed immediately.
          (dotimes [i n]
            (let [d (row-of (nth ds i))
                  first-i (when by-debtor (hs/mget by-debtor d))]
              (cond
                (some? first-i) (aset members i (aget members first-i))
                in-comp? (let [[e reused?] (site-edge! w r x d at kk ek edges)]
                           (when (or track? reused?) (s! e rw/E-TRACK track?))
                           ;; §4.4: an interval has a baseline exactly when
                           ;; its site saw an earlier version. A re-awaited
                           ;; site keeps the version it saw. A new edge records
                           ;; the source's state as the model's baseline, but
                           ;; no interval baseline version: its site has not
                           ;; received that state (a stale T7, an `any` loser),
                           ;; so a later T11 resume or adoption is a first read.
                           (if reused?
                             (do (s! e rw/E-ARMED true)
                                 (when-let [ver (g e rw/E-SEEN)]
                                   (s! e rw/E-UNDELIVERED-BASE-VERSION ver)
                                   (s! e rw/E-SEEN nil)))
                             (when (and (source? d) (not (deferred? d)))
                               (s! e rw/E-BASE (g d rw/X-VALUE))))
                           ;; §4.4: the re-await's own edge now retains the suffix debtor.
                           (when-not reused? (adoption-baseline! w x at d))
                           (aset members i e))
                (or (and (source? d) (not (deferred? d))) (settled? d))
                (aadd! edges nil)                               ; consumed at once (Z#28)
                :else (aset members i (item-edge! w edges rw/EK-WAIT nil d at)))
              (when-let [edge (aget members i)]
                ;; slot-fill! finds a member's slot by its edge.
                (s! edge rw/E-SLOT (if (some? first-i) -1 i)))
              (when (and by-debtor (nil? first-i))
                (hs/mput! by-debtor d i))))
      ;; Fast path: settled members fill their slots in this commit.
          (let [aid (finish-edge-block! w edges 1)
                remaining (volatile! n)
                winner (volatile! nil)
                deliver? (or (not in-comp?) (current? x r))]
            (dotimes [i n]
              (let [d (row-of (nth ds i))
                    e (rv w (aget members i))]
                (when (and (nil? @winner) (or (nil? e) (settled? d)))
                  (if-not deliver?
                    ;; Repeated slots share one edge. T9 fires it once.
                    (when (g e rw/E-ARMED) (invalidate! w e))
                    (do
                      (when e
                        (s! e rw/E-SEEN (g d rw/VERSION))
                        (when (and (source? d) (not (deferred? d))) (s! e rw/E-BASE (g d rw/X-VALUE))))
                      (let [res (read-result w d)]
                        (when (and in-comp? (logging? w))
                          (coherence-evidence! w :read r at d res (final? d)))
                        (aset slots i res))
                      (aset members i nil)
                      (vswap! remaining dec)
                      (when (or (= mode :any) (and (= mode :all) (nth (aget slots i) 1)))
                        (vreset! winner i)))))))
            (if (or (zero? @remaining) (some? @winner))
              (do
            ;; complete at once: unfilled any-losers and final dep edges go
                (dotimes [i n]
                  (when-let [e (rv w (aget members i))]
                    (aset members i nil)
                    (when (and (== rw/EK-WAIT (gl e rw/E-KIND)) (linked? w e)) (unlink! w e))))
                (when in-comp?
                  (doseq [d ds] (let [d (row-view-of w d)]
                                  (when (final? d)
                                    ;; a copy: remove-dep! shrinks C.ins
                                    (let [ins (acopy (g x rw/C-INS))]
                                      (dotimes [i (acount ins)]
                                        (let [e (rv w (anth ins i))]
                                          (when (and (== (id-of d) (id-of (g e rw/E-DEBTOR))) (== at (gl e rw/E-AT)))
                                            (remove-dep! w e)))))))))
                (commit! w [:await (g r rw/ID) (mapv #(id-of (row-view-of w %)) ds) mode [:opaque k] aid (mine-of w r ds)])
                (continue! (group-result mode slots @winner) k ek))
              (let [a (new-activation! w aid r mode k ek members slots @remaining)]
                (dotimes [i n]
                  (when-let [e (rv w (aget members i))]
                    (if (== rw/EK-DEP (gl e rw/E-KIND))
                      (s! e rw/E-ACT a)
                      (s! e rw/E-CRED a))))
                (park! r a)
                (commit! w [:await (g r rw/ID) (mapv #(id-of (row-view-of w %)) ds) mode [:opaque k] aid (mine-of w r ds)])
                (notify-blocked! x 0)
                (if (>= (long (aget (ctx) 2)) inline-demand-depth)
                  (deep-demand! w r a k ek)
                  (do (dotimes [i n]
                        (let [a (rv w a)]
                          (when-not (act-done? a) (demand-member! w (g a rw/A-MEMBERS) i))))
                      (finish-parked-demand! w r a k ek)))))))))
    (unwind! ek)))

(defn- single-await?
  "An `await` of one handle by run `r` takes `await-one!`: `r` runs a task."
  [w r]
  (and (some? r) (not (comp? (peek-row w (g r rw/R-OF))))))

(defn- await-one!
  "T6 for `(await h)` in a task run: await-group! of `[h]` in mode `one`,
   step for step (same id order, same commit items, same fast path and
   host-stack resumption), without the group's vectors, per-member loops and
   repeated handle resolution. A task run has no dep edges, cycle check or
   re-entry continuation, so only await-group!'s task branch applies."
  [h k ek]
  (if-let [r (valid-run)]
    (let [w (processing-world*)
          x (rv w (g r rw/R-OF))
          at (next-at! r)
          p (row-view-of w h)
          edges (when (and (comp? p) (g p rw/C-IDLE)) (alist))
          ;; Read-only unless it validates or links (SF4).
          d (if edges (let [d (row-of h)] (validate! w d edges) d) p)
          ready? (or (and (source? d) (not (deferred? d))) (settled? d))
          aid (if edges
                ;; The member id comes after all restored edges, even when consumed.
                (do (aadd! edges nil) (finish-edge-block! w edges 1))
                (alloc-ids! w 2))
          e (when-not ready?
              (link-id! w (+ aid (if edges (acount edges) 1)) rw/EK-WAIT nil (row-of h) at))]
      (if (nil? e)
        ;; Fast path: the member fills its slot in this commit
        (let [res (read-result w d)]
          (commit! w [:await (g r rw/ID) [(g d rw/ID)] :one [:opaque k] aid (mine-of w r [h])])
          (continue! res k ek))
        (let [members (object-array 1)
              _ (aset members 0 e)
              a (new-activation! w aid r :one k ek members (object-array 1) 1)]
          (s! e rw/E-CRED a)
          (park! r a)
          (commit! w [:await (g r rw/ID) [(g d rw/ID)] :one [:opaque k] aid (mine-of w r [h])])
          (notify-blocked! x 0)
          (if (>= (long (aget (ctx) 2)) inline-demand-depth)
            (deep-demand! w r a k ek)
            (do (let [a (rv w a)]
                  (when-not (act-done? a) (demand-member! w (g a rw/A-MEMBERS) 0)))
                (finish-parked-demand! w r a k ek))))))
    (unwind! ek)))

(declare consume-effect! refuse-unbound-in-body!)

(defn- consuming?
  "A mailbox or a semaphore: read only by its consuming operation (Z#54)."
  [x]
  (and (source? x)
       (let [kind (gl x rw/X-KIND)] (or (== kind rw/SRC-MAILBOX) (== kind rw/SRC-SEMAPHORE)))))

(defn- stream-ex [] (invalid-ex :await "a stream is read through its positions: (position s)"))

(defn ^:no-doc await-effect!
  "T6 with mode `one`; on a mailbox it is `take` (Z#54)."
  [h k ek]
  (let [w (processing-world*)
        _ (refuse-unbound-in-body! :await (require-handle :await h))
        d (row-view-of w h)]
    (if (running-finalizer?)
      (let [r (processing-run*)
            before (when (logging? w) (await-state w r))
            refusal (finalizer-refusal)]
        (when before (refuse-await! w r before [:await (id-of r) [(id-of d)] :one [:opaque k] 0 []]))
        (ek refusal))
      (cond
        (stream? d) (ek (stream-ex))
        (consuming? d)
        (if (== rw/SRC-MAILBOX (gl d rw/X-KIND))
          (consume-effect! (row-of h) k ek)
          (ek (invalid-ex :await "await on a semaphore: use acquire!")))
        :else (if (single-await? w (processing-run*))
                (await-one! h k ek)
                (await-group! [h] :one k ek false))))))

(defn- group-effect! [ds mode k ek]
  (let [ds (vec ds)
        w (processing-world*)
        op (if (= mode :any) :await-any :await-all)]
    (doseq [h ds] (require-handle op h) (refuse-unbound-in-body! op h))
    (if-let [refusal (or (when (and (= mode :any) (empty? ds))
                           (invalid-ex :await-any "await-any needs at least one input" {:expected :non-empty}))
                         (finalizer-refusal))]
      (ek refusal)
      (cond
        (some #(consuming? (row-view-of w %)) ds)
        (ek (invalid-ex op "a group await cannot take from a mailbox or semaphore"))
        (some #(stream? (row-view-of w %)) ds) (ek (stream-ex))
        :else (await-group! ds mode k ek false)))))

(defn ^:no-doc await-all-effect! [ds k ek] (group-effect! ds :all k ek))
(defn ^:no-doc await-any-effect! [ds k ek] (group-effect! ds :any k ek))

(defn- same-capture?
  "Formalism §1.6: `identical?`, or for a scalar the same value of the same type."
  [a b]
  (or (identical? a b)
      #?(:clj (and (or (number? a) (char? a) (keyword? a) (symbol? a) (boolean? a) (string? a))
                   (.equals ^Object a b))
         :cljs (cond (number? a) (and (number? b) (.is js/Object a b))
                     (or (keyword? a) (symbol? a) (string? a)) (= a b)
                     :else false))))

;; The operands of a built-in sequence operator (org.replikativ.spindel.seq)
;; as its head's initial state: compared element by element on adoption,
;; where the operator, not user code, decides how its step reads them.
;; Every other initial state keeps the conservative comparison.
(deftype ^:no-doc Operands [xs])
#?(:clj (doseq [v [#'->Operands]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc operands [xs] (Operands. xs))
(defn ^:no-doc operands? [x] (instance? Operands x))
(defn ^:no-doc operands-vec [^Operands o] (.-xs o))

(defn- same-init?
  "C0 adoption: a pull sequence's initial state is the same if it is
   `same-capture?`, or if both are `Operands` whose elements are, one by one."
  [a b]
  (or (same-capture? a b)
      (and (instance? Operands a) (instance? Operands b)
           (let [xa (.-xs ^Operands a) xb (.-xs ^Operands b)]
             (and (== (count xa) (count xb))
                  (loop [i 0]
                    (or (== i (count xa))
                        (and (same-capture? (nth xa i) (nth xb i)) (recur (inc i))))))))))

(defn- same-inputs? [a b]
  (let [^objects a a ^objects b b]
    (and (== (alength a) (alength b))
         (loop [i 0]
           (or (== i (alength a))
               (and (same-capture? (aget a i) (aget b i)) (recur (inc i))))))))

;; A host handle (§1): weak, never a liveness reason. `cell` holds the row
;; (set when the creating item commits), the source capsule (watches), handle
;; metadata and the alias's slot: the carrier of the generation it joined
;; (own rows), unbound, released, or nil (an inherited row's alias).
(declare host-call! write! deliver! post! handle-reset! handle-swap! cas-identity! handle-claim! handle-watch! handle-unwatch! handle-watches)

(deftype ^:no-doc Handle [^objects anchor ^objects cell row]
  ;; anchor: its world's W-ANCHOR, [world family], shared by all the world's
  ;; handles; the released world's completion clears the world, so a handle a row, a body or a snapshot
  ;; keeps does not keep a released world (no world in a row)
  ;; row: the creator's row when the handle was made bound (an alias, a
  ;; position, a body creation), else nil (a host creation's handle, bound
  ;; when its item commits). Aliases made bound are = when they name the
  ;; same row in the same world (B4: each delivery of a position is its own
  ;; object, released on its own); a handle made unbound is = only to itself.
  ;; @h is the host read (B7 outside bodies). On a signal or cell, reset! and
  ;; swap! write it; invoking a deferred delivers it (true when this call won),
  ;; invoking a mailbox posts to it (M6 R8).
  #?@(:clj [Object
            (equals [this o]
                    (or (identical? this o)
                        (and (some? row) (instance? Handle o)
                             (identical? row (.-row ^Handle o))
                             (identical? anchor (.-anchor ^Handle o)))))
            (hashCode [this]
                      (if (some? row)
                        (unchecked-add-int (unchecked-multiply-int 31 (System/identityHashCode anchor))
                                           (System/identityHashCode row))
                        (System/identityHashCode this)))
            clojure.lang.IDeref
            (deref [this] (value this))
            clojure.lang.IAtom
            (reset [this v] (handle-reset! this v))
            (swap [this f] (handle-swap! this #(f %)))
            (swap [this f a] (handle-swap! this #(f % a)))
            (swap [this f a b] (handle-swap! this #(f % a b)))
            (swap [this f a b xs] (handle-swap! this #(apply f % a b xs)))
            (compareAndSet [this o n] (true? (cas-identity! this o n)))
            clojure.lang.IRef
            (addWatch [this k f] (handle-watch! this k f) this)
            (removeWatch [this k] (handle-unwatch! this k) this)
            (getWatches [this] (handle-watches this))
            (getValidator [_] nil)
            (setValidator [_ _] (throw (invalid-ex :validator "signals take no validator")))
            clojure.lang.IFn
            (invoke [this v] (handle-claim! this v))
            (applyTo [this args] (if (== 1 (count args)) (handle-claim! this (first args))
                                     (throw (clojure.lang.ArityException. (count args) "Handle"))))]
      :cljs [IEquiv
             (-equiv [this o]
                     (or (identical? this o)
                         (and (some? row) (instance? Handle o)
                              (identical? row (.-row ^Handle o))
                              (identical? anchor (.-anchor ^Handle o)))))
             IHash
             (-hash [this] (if (some? row)
                             (hash-combine (goog/getUid anchor) (goog/getUid row))
                             (goog/getUid this)))
             IReset (-reset! [this v] (handle-reset! this v))
             ISwap
             (-swap! [this f] (handle-swap! this #(f %)))
             (-swap! [this f a] (handle-swap! this #(f % a)))
             (-swap! [this f a b] (handle-swap! this #(f % a b)))
             (-swap! [this f a b xs] (handle-swap! this #(apply f % a b xs)))
             IFn (-invoke [this v] (handle-claim! this v))
             IWatchable
             (-add-watch [this k f] (handle-watch! this k f) this)
             (-remove-watch [this k] (handle-unwatch! this k) this)
             (-notify-watches [_ _ _] nil)]))
;; §3.1: `new-handle` is the only constructor; the factory is not kept
#?(:clj (ns-unmap 'org.replikativ.spindel.impl.engine '->Handle))

(defn ^:no-doc anchor-world
  "The world of handle `h`, or nil once it was released (T21)."
  [^Handle h]
  (aget ^objects (.-anchor h) 0))

(defn- handle-family [^Handle h] (aget ^objects (.-anchor h) 1))

(defn- admit-family!
  "§4.4, every operation on a handle, before its mutable cell is read: the
   family of `h` (fixed data, read without the gate) against that of the
   world `w` the operation acts on, by default the running body's (outside
   a body an operation acts on the handle's own world). A handle of another
   family is refused with :org.replikativ.spindel.core/invalid :lineage,
   whatever its cell holds; within its family the cell decides (released:
   :org.replikativ.spindel.core/released)."
  ([op h] (admit-family! op (when (processing-run*) (processing-world*)) h))
  ([op w h]
   (when (and w (not (identical? (handle-family h) (g w rw/W-FAMILY))))
     (throw (invalid-ex :lineage (str (if op (name op) "handle") ": the handle belongs to an unrelated family")
                        {:op op})))))

(defn- handle-world
  "The world a host operation through `h` acts on: refused with :org.replikativ.spindel.core/released
   once the world was released."
  [h]
  (or (anchor-world h) (throw (released-ex))))

#?(:clj (def ^:private world-array-class (class (object-array 0))))

(defn ^:no-doc world?
  "Whether x is a world, including a released world."
  [x]
  (and #?(:clj (identical? world-array-class (class x)) :cljs (array? x))
       (== (alength ^objects x) (+ rw/W-SIZE 3))
       (let [t (g x rw/TYPE)]
         #?(:clj (and (instance? Long t) (== rw/T-WORLD (.longValue ^Long t)))
            :cljs (= rw/T-WORLD t)))))

(defn- input-kind [x]
  (cond (nil? x) :nil
        (instance? Handle x) :handle
        (world? x) :world
        :else (type x)))

(defn- wrong-kind
  ([op expected actual] (wrong-kind op expected actual nil))
  ([op expected actual data]
   (invalid-ex op (str (name op) " expects " expected ", got " actual)
               (assoc data :expected expected :actual actual))))

(defn- world-context
  "Diagnostics of a refusal (spec §5.0, effective world): `:world`, the id
   of the target world `w` (else of the bound `*world*`), and `:processing`,
   the id of the world whose gate this thread holds, when that differs."
  [w]
  (let [pw (processing-world*)
        dw @default-world*
        w (cond (world? w) w
                (world? *world*) *world*
                ;; the default only where current-world would have chosen it
                (and (nil? w) (nil? *world*) (nil? pw) (world? dw)) dw)]
    (cond-> {}
      w (assoc :world (g w rw/ID))
      (and pw (not (identical? pw w))) (assoc :processing (g pw rw/ID)))))

(defn- require-world [op w]
  (prohibit-initializer-reentry!)
  (when-not (world? w) (throw (wrong-kind op :world (input-kind w) (world-context w))))
  w)

(declare check-unreleased!)

(defn- require-handle
  "`h` is a handle of the family of the world `w` the operation acts on
   (`admit-family!`), not released (A3: an operation through a released
   handle object fails :org.replikativ.spindel.core/released)."
  ([op h] (require-handle op (when (processing-run*) (processing-world*)) h))
  ([op w h]
   (when-not (instance? Handle h) (throw (wrong-kind op :handle (input-kind h))))
   (admit-family! op w h)
   (check-unreleased! h)))

(defn- require-creation-world [op w]
  (require-world op w)
  (when (g w rw/W-RELEASED)
    (throw (released-ex "world released" {:op op} nil)))
  w)

(declare host! handoff!)

(defn- watchable-source?
  #?(:clj {:inline (fn [row] `(let [r# ~row] (and r# (== rw/T-SOURCE (gl r# rw/TYPE)) (<= (gl r# rw/X-KIND) rw/SRC-CELL))))})
  [row]
  (and row (== rw/T-SOURCE (gl row rw/TYPE)) (<= (gl row rw/X-KIND) rw/SRC-CELL)))

;; ---------------------------------------------------------------------------
;; Generations (fork = snapshot, addendum B3). An own row's allowance in its
;; creating world is a sequence of generations: [row-weak world-weak created
;; released state carrier row-id watchable? last-alias-weak]. `HREF` holds the
;; current one (a fork's copy of an inherited row holds its last readoption
;; alias there, weakly). Nothing
;; reachable from a collection action reaches a row (a row's value may hold
;; a handle, whose slot holds the carrier). Its carrier is held
;; strongly only by the alias cells that joined it (cell slot 3); the
;; carrier's collection action holds the generation, never the carrier. A
;; production non-watchable row's generation is its own carrier, with no
;; collection action (G1). state: 0 live, 1 ended, 2 applied (T19 done).
;; Every transition takes the generation's monitor; applying it also needs
;; the creating world's gate, so it happens exactly once.

(deftype ^:no-doc Carrier [gen])
#?(:clj (doseq [v [#'->Carrier]] (alter-meta! v assoc :no-doc true)))

(defn- gput! [^objects gen ^long i ^long v]
  (aset gen i #?(:clj (Long/valueOf v) :cljs v)))

;; identity sentinels (a CLJS keyword is not guaranteed identical? to itself)
(def ^:private unbound-slot (object-array 0))  ; an own alias that has not acquired
(def ^:private released-slot (object-array 0)) ; `release!` invalidated the object

(defn- gen-carrier [^objects gen]
  (let [c (aget gen 5)] (if (identical? c gen) gen (hs/deref-weak c))))

(defn- carrier-gen [c] (if (instance? Carrier c) (.-gen ^Carrier c) c))

(defn- gen-collectable?
  "Collection ends a generation where the engine keeps rows that have no
   engine reason (the verification registry) and for signals and cells,
   whose capsules have watches (G1)."
  [w row]
  (or (some? (g w rw/W-REG)) (watchable-source? row) (== rw/T-ROUTER (gl row rw/TYPE))))

(defn- gen-join!
  "Joins `gen` if it is live and its carrier is reachable: the carrier, held
   by the caller from here on (it pins the generation), else nil."
  [^objects gen]
  (rw/locking-row gen
                  (when (== 0 (long (aget gen 4)))
                    (when-let [c (gen-carrier gen)]
                      (gput! gen 2 (inc (long (aget gen 2))))
                      c))))

(defn- gen-spend!
  "An alias of `gen` was released: true when this ends the generation."
  [^objects gen]
  (rw/locking-row gen
                  (let [n (inc (long (aget gen 3)))]
                    (gput! gen 3 n)
                    (when (and (== 0 (long (aget gen 4))) (>= n (long (aget gen 2))))
                      (gput! gen 4 1)
                      true))))

(defn- gen-end!
  "Ends `gen` (its carrier was collected): true when this ended it."
  [^objects gen]
  (rw/locking-row gen (when (== 0 (long (aget gen 4))) (gput! gen 4 1) true)))

(defn- gen-apply!
  "Under the creating world's gate: claims the T19 of an ended generation,
   once. A live one whose carrier is gone is ended first (its collection
   action may still be pending: it then finds it applied)."
  [^objects gen]
  (rw/locking-row gen
                  (when (and (== 0 (long (aget gen 4))) (nil? (gen-carrier gen)))
                    (gput! gen 4 1))
                  (when (== 1 (long (aget gen 4))) (gput! gen 4 2) true)))

(declare host!)
#?(:cljs (declare admit-host-domain! admit-world! ingress handoff!))

(defn- gen-drop!
  "T19 of `gen` in its world `w`, inside an item: the count goes, Rule R
   applies (§3.4); refused when the world was released meanwhile (T21
   revoked the count; an E4 discard keeps it, and a host item of a released
   world is refused, `host-item-refused`). A no-op unless this claims the
   generation's end."
  [w ^objects gen]
  (when (gen-apply! gen)
    (let [x (hs/deref-weak (aget gen 0))]
      (if (and x (not (g w rw/W-RELEASED)) (pos? (gl x rw/HANDLES)) (not (g x rw/REMOVED)))
        (let [x (rv w x)]
          (s! x rw/HANDLES (dec (gl x rw/HANDLES)))
          (when (zero? (gl x rw/REFS)) (aadd! (g w rw/W-RQ) x))
          (commit! w [:handle-drop (id-of x)]))
        ;; released meanwhile: a refused item
        (refuse! w [:handle-drop (aget gen 6)])))))

(defn- gen-meta-drop!
  "T19 of a signal's or cell's collected generation, without an engine turn:
   a source with no refs and no handles can only leave the registry (no
   edges, slices or callbacks to retire). Under the gate, as a metadata
   job; it hands off after releasing it (H2). Only an own row has a
   generation, made by an item of its world, so that world has had its
   first entry (T28, Z#77) already."
  [w ^objects gen]
  (let [lk (g w rw/W-LOCK)]
    (if-not (hs/try-lock! lk)
      (hs/metadata-later! #(gen-meta-drop! w gen) 1)
      (do
        (try
          (when (and (gen-apply! gen) (not (g w rw/W-META-CLOSED)))
            (let [x (hs/deref-weak (aget gen 0))]
              (when (and x (pos? (gl x rw/HANDLES)) (not (g x rw/REMOVED)))
                (let [x (rv w x)]
                  (s! x rw/HANDLES (dec (gl x rw/HANDLES)))
                  (when (and (zero? (gl x rw/HANDLES)) (zero? (gl x rw/REFS)))
                    (unregister! w x))
                  ;; Keep the verify ledger, but never call its embedder hook
                  ;; (or commit!/Rule R, which can execute unrelated graph work).
                  (when-let [log (g w rw/W-LOG)]
                    (aadd! log {:item [:handle-drop (id-of x)] :accepted true}))))))
          (finally (unlock-gate! w lk)))))))

(defn- gen-collected*
  "A collected generation: ends it, and applies its T19 in its world (a late
   action finds it applied and does nothing). A source's T19 is a metadata
   job; any other's an item, as an explicit release (refused once the world
   was released: T21 revoked the count). JVM: on spindel's executor, an
   ordinary host item (`gen-collected`); JS: in the collection callback, an
   explicit enqueue handed to the drainer, never an inline turn (H2)."
  [^objects gen]
  (when (gen-end! gen)
    (when-let [w (hs/deref-weak (aget gen 1))]
      (if (aget gen 7)
        (hs/metadata-later! #(gen-meta-drop! w gen))
        #?(:clj (host! w #(gen-drop! w gen))
           :cljs (do (require-world :host w)
                     (admit-host-domain! w false)
                     (admit-world! w)
                     (hs/mpsc-add! (ingress w) #(gen-drop! w gen))
                     (handoff! w)))))))

(defn- gen-collected
  "The collection action of a generation's carrier (H2: collection actions
   never drain a world). JVM: it only submits `gen-collected*` to spindel's
   executor, before the generation's claim (a monitor); JS: it runs it."
  [^objects gen]
  (fn [] #?(:clj (hs/off-collector! #(gen-collected* gen))
            :cljs (gen-collected* gen))))

(defn- new-gen!
  "Starts a generation of own row `row` in `w` with `n` joined aliases;
   returns its carrier. The caller counts it (`HANDLES`) and logs it."
  [w row n]
  (let [gen (object-array 9)]
    (aset gen 0 (hs/weak row))
    (aset gen 6 (g row rw/ID))
    (aset gen 7 (watchable-source? row))
    (aset gen 1 (hs/weak w))
    (aset gen 2 #?(:clj (Long/valueOf (long n)) :cljs n))
    (aset gen 3 #?(:clj (Long/valueOf 0) :cljs 0))
    (aset gen 4 #?(:clj (Long/valueOf 0) :cljs 0))
    (s! row rw/HREF gen)
    (if (gen-collectable? w row)
      (let [c (Carrier. gen)]
        (aset gen 5 (hs/weak c))
        (hs/on-collect! c (gen-collected gen))
        c)
      (do (aset gen 5 gen) gen))))

(defn- own-row?
  "Whether `w` created row `x` (an inherited row is a fork's copy or view of
   an ancestor's row: its creator is another world)."
  [w x]
  (same-id? (rw/creator x) (g w rw/ID)))

(defn- commit-admitted?
  "§3.1: whether a handle of `w` may be made, or anything inserted into its
   watch index: not once its metadata is closed, nor once it is released,
   except in its own cleanup slice (Z#40). Both fields are written under
   `w`'s gate and under the lifetime monitor (`mark-released!`,
   `finish-metadata!`), so the decision holds for one `lt/locked` hold, and
   for an item of `w`. Called under `lt/locked`."
  [w]
  (not (or (g w rw/W-META-CLOSED) (host-released? w))))

(defn- require-commit-admission!
  "`commit-admitted?`, else :org.replikativ.spindel.core/released. Called
   under `lt/locked`."
  [w]
  (when-not (commit-admitted? w) (throw (released-ex))))

(defn- attach-watch-token!
  "Signal and cell aliases share their world's capsule for watch callbacks.
   It carries no allowance (the generation's carrier does). Called under
   `lt/locked`, in a hold that admitted `w` (`commit-admitted?`)."
  [w cell row]
  (when (watchable-source? row)
    (lt/source-token! (g w rw/W-WATCHES) (g row rw/ID) cell)))

(defn- new-handle
  "§3.1: the only constructor of a handle, of every row kind. In one
   `lt/locked` hold it admits `w` (`commit-admitted?`), makes the handle of
   `row` (nil: bound later), attaches its source capsule and runs
   `(commit h)`, the caller's step that must hold with the decision (a
   generation join, a registration and bind); `commit` runs no user code.
   Refused, it returns `(refused)`, else fails
   :org.replikativ.spindel.core/released. The handle's slot is set by the
   caller: a carrier, unbound, or nil (an inherited row).

   A capsule-free construction (no watchable row, and `commit` attaches no
   capsule: `capsule-commit?` false) by a thread that holds `w`'s gate
   skips the monitor: both fields the decision reads are written under the
   gate as well, and nothing here runs user code, so the decision holds."
  ([w row] (new-handle w row nil nil false))
  ([w row commit] (new-handle w row commit nil false))
  ([w row commit refused] (new-handle w row commit refused false))
  ([w row commit refused capsule-commit?]
   (let [make #(if-not (commit-admitted? w)
                 (if refused (refused) (throw (released-ex)))
                 (let [cell (object-array 4)
                       h (Handle. (g w rw/W-ANCHOR) cell row)]
                   (aset cell 0 row)
                   (attach-watch-token! w cell row)
                   ;; verify mode: a handle bound at creation records its binding (§4.4)
                   (when row
                     (when-let [st (verify-stamp! (g w rw/W-FAMILY))]
                       (handle-event! (g w rw/W-FAMILY) [:h-bind (intern-handle! (g w rw/W-FAMILY) h) st (rw/creator row) (id-of row)])))
                   (when commit (commit h))
                   h))]
     (if (and (not capsule-commit?) (not (watchable-source? row)) (hs/held? (g w rw/W-LOCK)))
       (make)
       (lt/locked make)))))

(defn- start-gen!
  "Inside an item of `w`: the generation of own row `x` that a new alias
   joins. A live one is joined; else a dead predecessor's T19 is applied
   first, and a new one starts (+1 handle, `[:handle-new]` when `log?`).
   Returns the carrier."
  [w x log?]
  (let [g0 (g x rw/HREF)]
    (or (when g0 (gen-join! g0))
        (do (when g0 (gen-drop! w g0))
            (let [x (rv w x)]
              (s! x rw/HANDLES (inc (gl x rw/HANDLES)))
              (let [c (new-gen! w x 1)]
                (when log? (commit! w [:handle-new (id-of x)]))
                c))))))

(defn- live-alias
  "The alias a creation or readoption returned last, while it is reachable,
   not released and (own rows) still in a live generation."
  [r]
  (when-let [h (some-> r hs/deref-weak)]
    (let [slot (aget ^objects (.-cell ^Handle h) 3)]
      (when-not (or (identical? released-slot slot) (identical? unbound-slot slot)) h))))

(defn- handle!
  "The alias of row `row` a creation or readoption in `w` returns (Z#29):
   the one it returned last while that is live, else a new one. An own row's
   joins its live generation or starts one (`[:handle-new]` when the row had
   one before); an inherited row's carries nothing (a fork never takes over
   an inherited count) and is remembered weakly in the fork's copy."
  [w row]
  (if (own-row? w row)
    (let [^objects g0 (g row rw/HREF)]
      (or (when (and g0 (== 0 (long (aget g0 4))) (gen-carrier g0)) (live-alias (aget g0 8)))
          (let [h (new-handle w row)
                c (start-gen! w row (some? g0))]
            (aset ^objects (.-cell ^Handle h) 3 c)
            (aset ^objects (carrier-gen c) 8 (hs/weak h))
            h)))
    (or (live-alias (g row rw/HREF))
        (let [h (new-handle w (rw/origin row))]
          (s! row rw/HREF (hs/weak h))
          h))))

(defn- alias!
  "An alias of row `x` in `w` (`in-world`, `resolve-ref`, a delivered
   position): joins a live generation of an own row without the gate, else
   is unbound until its first operation (A4); an inherited row's alias
   carries nothing. Made by `new-handle`, the join in its hold; `refused`
   as there."
  ([w x] (alias! w x nil))
  ([w x refused]
   (new-handle w x
               (fn [h]
                 (when (own-row? w x)
                   (aset ^objects (.-cell ^Handle h) 3
                         (or (when-let [g0 (g x rw/HREF)] (gen-join! g0)) unbound-slot))))
               refused)))

(defn- acquire-alias!
  "A4, under `w`'s gate: the first operation of unbound alias `h` of own row
   `x`. It joins a live generation, or starts one iff the row has an engine
   reason and was not removed; else it fails :org.replikativ.spindel.core/released."
  [w h x]
  (let [^objects cell (.-cell ^Handle h)
        c (or (when-let [g0 (g x rw/HREF)] (gen-join! g0))
              (do (when-let [g0 (g x rw/HREF)] (gen-drop! w g0))
                  (when (and (pos? (gl x rw/REFS)) (not (g x rw/REMOVED)))
                    (start-gen! w x true))))]
    (when-not c (throw (released-ex)))
    (when-not (rw/locking-row cell
                              (when (identical? unbound-slot (aget cell 3))
                                (aset cell 3 c)
                                true))
      ;; released meanwhile: the join is spent at once
      (when (gen-spend! (carrier-gen c)) (gen-drop! w (carrier-gen c)))
      (throw (released-ex)))))

(defn- released-handle? [^Handle h]
  (identical? released-slot (aget ^objects (.-cell h) 3)))

(defn- check-unreleased!
  "A3: an operation through a released handle object fails :org.replikativ.spindel.core/released."
  [h]
  (when (released-handle? h) (throw (released-ex)))
  h)

(defn- href
  "What a bound row's `HREF` holds: its current generation."
  [_w h]
  (some-> (aget ^objects (.-cell ^Handle h) 3) carrier-gen))

(defn- verify-stamp!
  "Verify mode: the next stamp of family `fam`'s handle-event counter, taken
   inside the cell monitor of the event it orders; nil otherwise."
  [fam]
  (when-let [n (:stamps fam)]
    #?(:clj (.incrementAndGet ^java.util.concurrent.atomic.AtomicLong n) :cljs (vswap! n inc))))

(defn- pending-registry
  "S5: what was derived from one creation while its item is queued, flat:
   the refs taken (`handle-ref`; their cells receive the row) and the
   aliases resolved (`pending-alias`; held weakly, each bound), from the
   creation's handle or from any alias of it, at any depth. [state row
   ref-cells aliases], a state machine under its own monitor: :pending
   registers entries; the creating item moves it once, to :published
   (`publish-pending!`: the row, the generation installed before it) or to
   :refused (`refuse-pending!`), and drops the entries. An entry registered
   before is published, or refused; one after sees the row, or the refusal.
   It references no handle cell (a ref must not retain the creation's
   handle, whose carrier ends the generation). Slot 4 holds the creating
   world's ID, fixed: a creation's lineage never depends on its world
   being reachable (S5)."
  [creator]
  (doto (object-array 5) (aset 0 :pending) (aset 4 creator)))

(defn- register-pending!
  "Registers `entry` in slot `i` of registry `reg` (2: a ref cell, 3: a
   weak alias) while it is pending. Published: the row, whose generation
   the caller joins. Refused: fails as the creation was refused (T21,
   :org.replikativ.spindel.core/released)."
  [^objects reg i entry]
  (rw/locking-row reg
                  (case (aget reg 0)
                    :pending (do (aset reg i (conj (or (aget reg i) []) entry)) nil)
                    :published (aget reg 1)
                    :refused (throw (released-ex)))))

(defn- publish-pending!
  "The creating item commits `row`, whose generation is installed (its
   `HREF`): in one step under registry `reg`'s monitor, the row goes to the
   creation's handle cell (under its monitor, with the verify-mode stamp of
   family `fam`), to the registry and to every registered ref. Returns
   [stamp aliases]: the registered aliases (weak), which the caller binds."
  [^objects reg ^objects cell row fam]
  (rw/locking-row reg
                  (let [st (rw/locking-row cell (aset cell 0 row) (verify-stamp! fam))]
                    (aset reg 0 :published)
                    (aset reg 1 row)
                    (doseq [^objects ref-cell (aget reg 2)] (aset ref-cell 0 row))
                    (let [aliases (aget reg 3)]
                      (aset reg 2 nil)
                      (aset reg 3 nil)
                      [st aliases]))))

(defn- refuse-pending!
  "The creating item was refused: registry `reg` is :refused for good and
   drops its entries. The refs and aliases taken before stay unbound; later
   derivations fail (`register-pending!`)."
  [^objects reg]
  (rw/locking-row reg
                  (aset reg 0 :refused)
                  (aset reg 2 nil)
                  (aset reg 3 nil)))

(defn- ref-row
  "The row ref cell `cell` names; nil while its creation is pending. A
   pending ref's slot is set by the publication, so it is read under the
   registry's monitor: the row's generation is installed before."
  [^objects cell]
  (if (== 1 (alength cell))
    (aget cell 0)
    (rw/locking-row (aget cell 1) (aget cell 0))))

(defn- creation-state
  "§5.0 (A): a handle's binding state from its own cell, never from the
   registry alone: nil when bound (or not a handle), :pending while its
   creating item has not bound this cell (queued, being processed, or
   published but this alias not filled yet: the creating item is still
   binding it), :refused when that creation was refused (T21, for
   good). Read under the registry's monitor."
  [h]
  (when (instance? Handle h)
    (let [^objects cell (.-cell ^Handle h)]
      (when (nil? (aget cell 0))
        (let [m (aget cell 2)]
          (when (map? m)
            (when-let [reg (:pending m)]
              (if (rw/locking-row reg (= :refused (aget ^objects reg 0))) :refused :pending))))))))

(defn- pending-unbound?
  "§5.0: `h` is a handle whose creating item has not bound it yet
   (`creation-state` :pending). Under the home gate it cannot change, since
   only the creating item, run under that gate, moves it."
  [h]
  (= :pending (creation-state h)))

(defn- unbound-ex [op]
  (invalid-ex :unbound (str (name op) ": the handle's creating item has not run yet") {:op op}))

(declare holding-gate?)

(defn- b7-ex [op]
  (invalid-ex :host-call (str (name op) ": the handle's creating item has not run yet; "
                              "a thread processing a world may not wait for it (B7)")
              {:op op}))

(defn ^:no-doc admit-sync!
  "§5.0, the synchronous class (a value decided now): on a refused creation
   :org.replikativ.spindel.core/released; on a pending handle, a body is refused :unbound and a thread
   holding any gate B7 (the answer needs the creating item, which it may not
   wait for). A free caller proceeds: its host item queues behind the
   creation (H1). Before any probe, updater, journal entry or allocation."
  [op h]
  (case (creation-state h)
    nil nil
    :refused (throw (released-ex))
    :pending (cond (processing-run*) (throw (unbound-ex op))
                   (holding-gate?) (throw (b7-ex op)))))

(defn ^:no-doc admit-sync-operand!
  "§5.0 checks 1-5 for a synchronous use of `h` by a caller outside the
   engine (`dom.router/start!`): a handle of the family (:lineage), not let
   go (:org.replikativ.spindel.core/released), then `admit-sync!`."
  [op h]
  (require-handle op h)
  (admit-sync! op h)
  h)

(defn- read-view
  "§5.0: the operand of a synchronous read, inside its item (`admit-sync!`
   ran at the call): a creation refused meanwhile (T21 ran first) is
   :org.replikativ.spindel.core/released."
  [_op w h]
  (when (= :refused (creation-state h)) (throw (released-ex)))
  (row-view-of w h))

(defn- refuse-unbound-in-body!
  "§5.0: a running body or slice does not operate on a handle whose
   creating item has not run (it cannot run before the slice yields):
   refused :unbound at the call, before anything is allocated; a refused
   creation's handle is :org.replikativ.spindel.core/released."
  [op h]
  (when (processing-run*)
    (case (creation-state h)
      nil nil
      :pending (throw (unbound-ex op))
      :refused (throw (released-ex)))))

(defn- refuse-refused!
  "§5.0: an operation other than a command on a handle whose creation was
   refused (T21) is :org.replikativ.spindel.core/released at the call."
  [h]
  (when (= :refused (creation-state h)) (throw (released-ex))))

(defn- top-handle
  "A handle returned before its creating item commits (H1). `kind`, when
   known, is the kind of the row the item creates (`handle-kind` reports it
   while the item is queued). `reg`: the creation's `pending-registry`, a
   fresh one for the creation's own handle, the creation's for an alias."
  ([w] (top-handle w nil))
  ([w kind] (top-handle w kind (pending-registry (g w rw/ID))))
  ([w kind reg] (top-handle w kind reg nil))
  ([w kind reg commit]
   ;; a caller's commit binds a published row with its capsule
   (new-handle w nil
               (fn [h]
                 (let [^objects cell (.-cell ^Handle h)]
                   (aset cell 3 unbound-slot)
                   (aset cell 2 (cond-> {:pending reg} kind (assoc :kind kind)))
                   ;; verify mode: a creation's handle, which an :unbound refusal names (§4.4)
                   (when-let [es (:handle-events (g w rw/W-FAMILY))]
                     (swap! es conj [:h-create (intern-handle! (g w rw/W-FAMILY) h)]))
                   (when commit (commit h))))
               nil (some? commit))))

(defn- handle-event!
  "Verify mode: appends `event` to family `fam`'s handle events."
  [fam event]
  (swap! (:handle-events fam) conj event))

(deftype ^:no-doc Creation [^long hid])
#?(:clj (doseq [v [#'->Creation]] (alter-meta! v assoc :no-doc true)))

(defn- creation!
  "Verify mode: the identity of top handle `h`'s creation, the command
   probe's :unbound evidence (§4.4). It is kept apart from the handle: a
   pending ref or alias that links it must not retain the handle's cell,
   whose carrier ends the generation. Interned through the handle's family,
   never its world (which a ref may outlive)."
  [h]
  (let [^objects cell (.-cell ^Handle h)
        hid (intern-handle! (handle-family h) h)]
    (lt/locked #(or (:creation (aget cell 2))
                    (let [c (Creation. hid)]
                      (aset cell 2 (assoc (aget cell 2) :creation c))
                      c)))))

(defn- top-refused!
  "The creating item of top handle `h` was refused (admitted before T21,
   processed after it): `h` stays unbound for good (verify mode: its
   creation is marked refused, `[:h-refused hid stamp]`). Its registry is
   refused: the refs and aliases derived from it fail from then on."
  [w h]
  (refuse-pending! (:pending (aget ^objects (.-cell ^Handle h) 2)))
  (when (logging? w)
    (let [^Creation c (creation! h)]
      (when-let [st (verify-stamp! (g w rw/W-FAMILY))]
        (handle-event! (g w rw/W-FAMILY) [:h-refused (.-hid c) st])))))

(defn- bind-alias!
  "An alias handle resolved from a pending ref (`resolve-ref`) receives the
   row when its creating item commits: the row, its source token in its
   world, and the creation's generation (S5: the counting boundary is the
   binding; an alias released before it is not counted). Called under
   `lt/locked`: `w` is the alias's world when that hold admitted it (its
   source capsule is attached), else nil."
  [h row gen w]
  (let [^objects cell (.-cell ^Handle h)
        st (rw/locking-row cell (aset cell 0 row) (verify-stamp! (handle-family h)))]
    ;; recorded through the family: the world may complete meanwhile and
    ;; let go of the anchor, but the stamp was taken (§4.4)
    (when st
      (handle-event! (handle-family h) [:h-bind (intern-handle! (handle-family h) h) st (rw/creator row) (id-of row)]))
    (when w (attach-watch-token! w cell row))
    (when gen
      (rw/locking-row cell
                      (when (identical? unbound-slot (aget cell 3))
                        (if-let [c (gen-join! gen)] (aset cell 3 c) nil))))))

(defn- bind-handle!
  "The creating item commits, inside it: the top handle `h` and the aliases
   resolved meanwhile (S5, `pending-registry`) share the creation's
   generation. Cold pending world-refs receive only the row. When every one
   was released before (A2), the generation ends at birth: its T19 is queued
   behind the creation, so it follows the creation commit in the log."
  [h row]
  (let [w (anchor-world h)
        ^objects cell (.-cell ^Handle h)
        ;; the generation before the row: whoever finds the row joins it
        c (new-gen! w row 1)
        gen (carrier-gen c)
        ;; verify mode: the binding's stamp (§4.4), ordered against command
        ;; probes by the cell monitor
        [st aliases] (publish-pending! (:pending (aget cell 2)) cell row (handle-family h))]
    (when st
      (handle-event! (handle-family h) [:h-bind (intern-handle! (handle-family h) h) st (rw/creator row) (id-of row)]))
    ;; one decision for the creation's capsule and every alias bound with
    ;; it (§3.1); they are all of `w` (S5)
    (lt/locked #(let [aw (when (commit-admitted? w) w)]
                  (when aw (attach-watch-token! w cell row))
                  (doseq [a aliases]
                    (when-let [alias (hs/deref-weak a)] (bind-alias! alias row gen aw)))))
    (when-not (rw/locking-row cell
                              (when (identical? unbound-slot (aget cell 3))
                                (aset cell 3 c)
                                true))
      (when (gen-spend! gen)
        (hs/mpsc-add! (g w rw/W-INGRESS) (fn [] (gen-drop! w gen)))))))

(defn- inherited-id?
  "Whether an entity was created here or in an ancestor before the fork cut.
   The walk stops at the first cut older than the entity."
  [w creator id]
  (or (= creator (g w rw/ID))
      (loop [l (g w rw/W-LINEAGE)]
        (when-let [[ancestor cut] (first l)]
          (when (< (long id) (long cut))
            (or (= creator ancestor) (recur (rest l))))))))

(defn- inherited? [w x]
  (inherited-id? w (rw/creator x) (id-of x)))

;; --- World boundary (§8.1 handle lineage, Z#74) -----------------------------
;; World and row IDs are unique only within a family. Every operation that
;; takes a handle, a reference or a second world checks the family by
;; identity first; numeric IDs are compared only within one family.

(defn- lineage-ex [x]
  (invalid-ex :lineage "the row belongs to a world outside this world's lineage" {:row (when x (g x rw/ID))}))

(defn- same-family? [a b]
  (identical? (g a rw/W-FAMILY) (g b rw/W-FAMILY)))

(defn- require-family!
  "`b` belongs to `a`'s family, else :org.replikativ.spindel.core/invalid :lineage (for `op`)."
  [op a b]
  (when-not (same-family? a b)
    (throw (invalid-ex :lineage (str (name op) ": the world belongs to an unrelated family") {:op op}))))

(defn ^:no-doc require-lineage!
  "`w` is a world of `root`'s family, else :org.replikativ.spindel.core/invalid
   (the wrong kind, or :lineage), checked before any family-local id of `w`
   is used (`savepoint/next-seed!`)."
  [op root w]
  (require-world op w)
  (require-family! op root w)
  w)

(defn- require-inherited!
  "Row `x`, reached through a handle or reference of family `family`, is
   one `w` inherited: its family, created by `w` or by an ancestor below the
   cut of the fork that leads to `w`. Else :org.replikativ.spindel.core/invalid :lineage."
  [w family x]
  (when-not (identical? (g w rw/W-FAMILY) family)
    (throw (lineage-ex x)))
  (when (and x (not (inherited? w x)))
    (throw (lineage-ex x)))
  x)

(defn- lineage-parent?
  "Whether `parent` is the world the mergeable `child` was forked from: the
   same family and the recorded parent ID (L12/C2)."
  [parent child]
  (and (same-family? parent child)
       (some? (g child rw/W-MPARENT))
       (== (long (g parent rw/ID)) (long (g child rw/W-MPARENT)))))

;; ---------------------------------------------------------------------------
;; Interpreter adapter ABI (design rev 3 §2, internal ABI): an embedded
;; interpreter (org.replikativ.spindel.sci) recognizes the slice it runs, the
;; worlds a hard abort applies to and the scope and path tokens its code may
;; reopen through these opaque values. Rows and lineage stay here.

(deftype ^:no-doc Activation [world run])
#?(:clj (doseq [v [#'->Activation]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc capture-activation
  "The world and run this thread processes now, as an opaque activation."
  [] (Activation. (processing-world*) (processing-run*)))

(defn ^:no-doc same-activation?
  "Whether this thread processes exactly the world and run `a` captured (the
   same objects: a fork's copy of the run is another run)."
  [^Activation a]
  (and (identical? (.-world a) (processing-world*))
       (identical? (.-run a) (processing-run*))))

(defn ^:no-doc activation-world [^Activation a] (.-world a))

(defn ^:no-doc activation-run-id
  "The id of `a`'s run, or nil outside a run."
  [^Activation a]
  (some-> (.-run a) id-of))

(defn ^:no-doc abort-mark
  "A mark of `a`'s world now: `abort-mark-applies?` holds in that world and
   in worlds forked from it after this call, not in forks made before."
  [^Activation a]
  (let [w (.-world a)]
    [(id-of w) (hs/weak (g w rw/W-FAMILY)) (peek-id w)]))

(defn ^:no-doc abort-mark-applies?
  "Whether the world processed now is the world of `mark` or was forked from
   it after the mark (its fork cut is not below the id counter then)."
  [[wid fam next-id]]
  (let [w (processing-world*)]
    (boolean
     (and w (identical? (hs/deref-weak fam) (g w rw/W-FAMILY))
          (or (= wid (id-of w))
              (some (fn [[a cut]] (and (= a wid) (>= (long cut) (long next-id))))
                    (g w rw/W-LINEAGE)))))))

(deftype ^:no-doc Owned [x row activation])
#?(:clj (doseq [v [#'->Owned]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc seal-owned
  "`x` (a scope or a saved path) sealed to the run processed now. `row` is
   the row whose inheritance a fork must show to reopen it (nil: the run)."
  [x row]
  (Owned. x row (capture-activation)))

(defn ^:no-doc open-owned
  "The value `o` seals when the run processed now sealed it: the same run
   (by id) in the world that sealed it, or in a world of the same family
   that inherited the sealed row (or run) at its fork cut; else nil."
  [o]
  (when (instance? Owned o)
    (let [^Owned o o
          ^Activation a (.-activation o)
          r (processing-run*) w (processing-world*) r0 (.-run a) w0 (.-world a)]
      (when (and r w r0 w0
                 (same-family? w w0)
                 (= (id-of r) (id-of r0))
                 (or (identical? w w0) (inherited? w (or (.-row o) r0))))
        (.-x o)))))

(defn- row-in
  "The row a handle of `w` holds for `x`: `x` when `w` owns it (its own
   creation or copy, the fast path), else the creator's own row, which every
   world that inherited it resolves to its own image (S1)."
  [w ^objects x]
  (if (same-id? (rw/epoch-world (rw/stamp x)) (g w rw/ID)) x (rw/origin x)))

(defn- handle-row
  "The row behind handle `h` for world `w` (refused once `h` was released,
   A3): the cell's row in its own world, else the creator's row, which `w`
   resolves to its own image (S1); it must be in `w`'s lineage."
  [w h]
  (if (instance? Handle h)
    (let [_ (admit-family! nil w h)
          home (anchor-world h)
          ^objects cell (.-cell ^Handle h)
          x (aget cell 0)]
      (when (identical? released-slot (aget cell 3)) (throw (released-ex)))
      (if (and w x (not (identical? w home)))
        (do (require-inherited! w (handle-family h) x)
            ;; S1: another world resolves its own image from the creator's row
            (rw/origin x))
        (do (when (and w (nil? x) (not (identical? w home)))
              (throw (lineage-ex x)))
            x)))
    h))

(defn- admit-alias!
  "A4: an unbound alias's first operation in its own world acquires there
   (`acquire-alias!`, under the gate) or fails :org.replikativ.spindel.core/released."
  [w h x]
  (when (and x (instance? Handle h)
             (identical? unbound-slot (aget ^objects (.-cell ^Handle h) 3))
             (identical? w (anchor-world h)))
    (acquire-alias! w h x)))

(defn- unremoved-row
  "Review codex-1203 core #8: a handle operation never reaches a row Rule R
   removed in `w` (its marker, set in every mode), such as a signal whose
   last allowance `release!` dropped while a body still closes over another
   alias: refused with :org.replikativ.spindel.core/released. An inherited row a fork sees removed was
   removed before its cut. A released world keeps T21's own rules for the
   handles it revoked: an item admitted before T21 refuses in its item (a
   refused log entry), and a finalizer's effect reaches nobody (Z#40, Z#68).
   `x` is the world's view of a handle's row (nil: unbound)."
  [w x]
  (if (and x (g x rw/REMOVED) (not (g w rw/W-RELEASED)))
    (throw (released-ex))
    x))

(defn- row-view-of
  "Inspect an operand without materializing a fork copy (SF4)."
  [w h]
  (let [x (handle-row w h)]
    (if (and w x)
      (do (admit-alias! w h x)
          (let [v (peek-row w x)] (if (instance? Handle h) (unremoved-row w v) v)))
      x)))

(defn ^:no-doc row-of
  "The row behind a handle, as the processed world sees it, resolved for
   writing. A handle of another world must name a row this world
   inherited; a row Rule R removed is refused before it is copied
   (`unremoved-row`)."
  ([op h] (let [h (require-handle op h)] (refuse-unbound-in-body! op h) (row-of h)))
  ([h] (let [w (processing-world*)
             x (handle-row w h)]
         (if (and w x)
           (if (instance? Handle h)
             (do (admit-alias! w h x)
                 (when-not (identical? (rw/stamp x) (g w rw/W-EPOCH))
                   (unremoved-row w (peek-row w x)))
                 (unremoved-row w (rv w x)))
             (rv w x))
           x))))

(defn- public-position
  "B4: the public position for `w` of engine link handle `eh` (a stream's
   tail, a realized link's next pointer): a fresh alias each time, so
   releasing one invalidates only that object; the engine keeps `eh`.
   `refused` as for `new-handle`."
  ([w eh] (public-position w eh nil))
  ([w eh refused]
   (if (instance? Handle eh) (alias! w (rw/origin (handle-row w eh)) refused) eh)))

;; ---------------------------------------------------------------------------
;; The command decision (§4.4). `write!`, `post!`, `deliver!`, `append!`,
;; `close!`, `rerun!`, `release-permit!`, `detach!` and `activate!` are
;; commands: one host item each, admitted at the call and decided under the
;; gate. A handle operand is decided by one side-effect-free probe; the
;; status is what the call observed: true committed, false refused (no state
;; change, a refused entry with its reason), nil queued and not decided
;; during the call.

(defn- command-evidence
  "Verify mode: the buffer [hid stamp detail row-id] the probe fills (the
   row ID it sampled, for the refusal's journal entry); nil otherwise,
   where the probe costs one uncontended monitor enter."
  [w]
  (when (logging? w) (object-array 4)))

(defn- unbound-evidence
  "The creation that binds `h`, refused: its handle's identity. A probe
   meets an unbound handle only after T21 refused its creation, since a
   command on a pending handle runs behind the creating item (§5.0); the
   oracle checks that the refusal is stamped before the probe."
  [^Handle h]
  (let [^Creation c (or (:creation (aget ^objects (.-cell h) 2)) (creation! h))]
    [(.-hid c) :refused]))

(defn- lineage-evidence
  "Why row `x` of family `fam` is outside `w`'s lineage: the families'
   identities, the row's creator and ID, and `w`'s fork cuts."
  [w fam x]
  [(intern-handle! (g w rw/W-FAMILY) fam) (intern-handle! (g w rw/W-FAMILY) (g w rw/W-FAMILY))
   (rw/creator x) (id-of x)
   (mapv (fn [l] [(nth l 0) (nth l 1)]) (g w rw/W-LINEAGE))])

(defn- probe
  "§4.4: the decision on handle `h` for command `op` in `w`, under its gate:
   a refusal reason, or the validated operand (the row `w` resolves `h` to).
   It reads the row pointer and the released slot together under the
   cell's monitor, the one `release!` flips the slot under (the command's
   linearization point against it), then checks lineage, removal (Rule R)
   and kind against `w`'s read-only view. It acquires no alias, copies
   nothing and throws nothing. `ev` (verify mode) receives the handle's
   identity, the snapshot's stamp and what decided an unbound or lineage
   refusal, or an accepted operand's binding [creator row-id]."
  [w h op ev]
  (let [^objects cell (.-cell ^Handle h)
        fam (handle-family h)
        x (rw/locking-row cell
                          (when ev (aset ^objects ev 1 (verify-stamp! fam)))
                          (if (identical? released-slot (aget cell 3)) released-slot (aget cell 0)))]
    (when ev
      (aset ^objects ev 0 (intern-handle! (g w rw/W-FAMILY) h))
      (when (and x (not (identical? released-slot x))) (aset ^objects ev 3 (g x rw/ID)))
      ;; every probe is answered by one journal entry (commit or refusal)
      (handle-event! fam [:h-probe (aget ^objects ev 0) (aget ^objects ev 1)]))
    (cond
      (identical? released-slot x) :released-handle
      (nil? x) (do (when ev (aset ^objects ev 2 (unbound-evidence h))) :unbound)
      :else
      (let [home? (identical? w (anchor-world h))]
        (if-not (or home? (and (identical? fam (g w rw/W-FAMILY)) (inherited? w x)))
          (do (when ev (aset ^objects ev 2 (lineage-evidence w fam x))) :lineage)
          (let [o (if home? x (rw/origin x))
                v (peek-row w o)]
            (cond (and (g v rw/REMOVED) (not (g w rw/W-RELEASED))) :removed
                  (not (kind-ok? v op)) :kind
                  :else (do (when ev (aset ^objects ev 2 [(rw/creator (rw/origin o)) (id-of o)]))
                            o))))))))

(defn- operand-id
  "Verify mode, a refusal's journal: the ID of the row `operand` (a handle
   or a row) names; 0 when unbound or released."
  [operand]
  (cond
    (nil? operand) 0
    (instance? Handle operand)
    (let [^objects cell (.-cell ^Handle operand)
          x (aget cell 0)]
      (if (and x (not (identical? released-slot (aget cell 3)))) (id-of (rw/origin x)) 0))
    :else (id-of operand)))

(defn- shut-operand-id
  "T21/C2, H2: a command refused because its world is shut decides before it
   resolves its handle (world shut first, as the API cut's probe orders it),
   so a handle whose creation T21 refused, or one released meanwhile, gets
   the same refused journal entry. The operand's row ID without resolving
   it; nil for a handle that never bound."
  [h]
  (if (instance? Handle h)
    (when-let [^objects x (aget ^objects (.-cell ^Handle h) 0)] (g x rw/ID))
    (g h rw/ID)))

(defn- refuse-command!
  "A refused command (§4.4): no state change; a refused entry with its
   reason, `(item id)` naming `operand`'s row. A handle-local reason
   (released handle, unbound, lineage) is a stamped diagnostic
   `[:refused-local item reason hid stamp evidence]`, which replay skips
   without re-syncing (the evidence pass checks it). Returns false."
  [w reason ev item operand]
  (when-let [log (g w rw/W-LOG)]
    (let [probed? (and ev (some? (aget ^objects ev 1)))
          ;; the row ID the probe sampled: a release after it must not lose it
          it (item (cond
                     (and probed? (instance? Handle operand)) (or (aget ^objects ev 3) (operand-id operand))
                     ;; world shut, decided before the probe: the row ID read
                     ;; without resolving (nil: never bound)
                     (and (not probed?) (instance? Handle operand) (#{:released :sealed} reason))
                     (shut-operand-id operand)
                     :else (operand-id operand)))
          local? (case reason (:released-handle :unbound :lineage) true false)]
      (aadd! log (cond-> {:item (opaque-item w (if local?
                                                 [:refused-local it reason (aget ^objects ev 0) (aget ^objects ev 1) (aget ^objects ev 2)]
                                                 it))
                          :accepted false
                          :reason reason}
                   ;; a row or own-state refusal after the probe carries its fields
                   (and probed? (not local?)) (assoc :probe [(aget ^objects ev 0) (aget ^objects ev 1) (aget ^objects ev 2)])))))
  false)

(defn- probed!
  "Verify mode: the probe's fields [hid stamp binding] on the commit entry
   `i` of an accepted command."
  [w i ev]
  (when ev
    (if i
      (let [log (g w rw/W-LOG)
            e (assoc (anth log i) :probe [(aget ^objects ev 0) (aget ^objects ev 1) (aget ^objects ev 2)])]
        #?(:clj (.set ^java.util.ArrayList log (int i) e) :cljs (aset log i e)))
      ;; a commit that is no item of the log (Z#40: a finalizer's command
      ;; on a row Rule R removed) still answers its probe
      (handle-event! (g w rw/W-FAMILY) [:h-unlogged (aget ^objects ev 0) (aget ^objects ev 1)])))
  nil)

(defn- public-link-result
  "A realized link's [value err?] as delivered in the processed world: its
   next position is a public alias (B4). Where the constructor refuses it
   (§3.1), the error is the engine's release condition, as T21 delivers it."
  [v]
  (if (and (vector? v) (== 2 (count v)) (instance? Handle (nth v 1)))
    (if-let [w (processing-world*)]
      (if-let [p (public-position w (nth v 1) (constantly nil))]
        [(assoc v 1 p) false]
        [(released-ex) true])
      [v false])
    [v false]))

(defn- debtor-row [w id type size owner key at handles]
  (let [x (rw/new-row (g w rw/W-EPOCH) (g w rw/ID) size)]
    (s! x rw/TYPE type)
    (s! x rw/ID id)
    (s! x rw/OUTS (alist))
    (s! x rw/REFS 0)
    (s! x rw/HOT 0)
    (s! x rw/HANDLES handles)
    (s! x rw/OWNER owner)
    (s! x rw/VERSION 0)
    (s! x rw/KEY key)
    (s! x rw/AT at)
    x))

(defn- new-comp! [w owner key at inputs body handles cursor]
  (let [c (debtor-row w (alloc-id! w) rw/T-COMP rw/C-SIZE owner key at handles)]
    (s! c rw/C-INPUTS inputs)
    (s! c rw/C-FOLD cursor)
    (s! c rw/C-BODY body)
    (s! c rw/C-EPOCH 1)
    (s! c rw/C-PENDING 0)
    (s! c rw/C-RANK 0)
    (s! c rw/C-IDLE false)
    (s! c rw/C-INS (alist))
    (s! c rw/C-QUEUED false)
    (s! c rw/C-RESTART false)
    (s! c rw/C-RUNS 0)
    (register! w c)))

(defn- find-created
  "The index of the row with the positional creation `key` in list `l`;
   keyed rows (vector keys, Z#82) never match."
  [w l key]
  (when l
    (loop [i 0]
      (when (< i (acount l))
        (let [k (g (rv w (anth l i)) rw/KEY)]
          (if (and (number? k) (== (long key) (long k))) i (recur (inc i))))))))

(defn- effect-key!
  "§8.2: a registered effect's occurrence key, the site and a per-run
   ordinal of that site; never keyed. Shares R-ORD with positional
   creations by site. An ordinal below 2^20 is packed with its site into a
   long (site < 2^30: exact in JS doubles); a larger one, which would spill
   into the next site's range, is the pair [site ordinal], so keys stay
   distinct however long a run's effect loop is."
  [r site]
  (let [ords (or (gm r rw/R-ORD) (let [m (hs/vmap)] (s! r rw/R-ORD m) m))
        ord (long (or (hs/mget ords site) 0))]
    (hs/mput! ords site (inc ord))
    (if (< ord 1048576)
      (+ (* (long site) 1048576) ord)
      [site ord])))

(defn- creation-key!
  "§5.2 (Z#82): the creation key of a creation at `site` in run `r`.
   Inside `with-key` it is [site K n], `n` counting the run's earlier
   creations with the same site and keys K; otherwise the positional
   (site, n) packed into a long, `n` below 2^20."
  [r site]
  (if-let [ks (g r rw/R-KEY)]
    (let [kord (or (g r rw/R-KORD) {})
          sk [site ks]
          n (long (get kord sk 0))]
      (s! r rw/R-KORD (assoc kord sk (inc n)))
      [site ks n])
    (do (when-let [ords (g r rw/R-ORD)]
          (when (<= 1048576 (long (or (hs/mget ords site) 0)))
            (throw (invalid-ex :too-many-creations "too many creations at one site in one run (2^20); create them under with-key"
                               {:site site}))))
        (effect-key! r site))))   ; below 2^20: the packed long, decoded by restore-ordinals!

(defn ^:no-doc with-key*
  "§5.2 (Z#82), the thunk form of `with-key`: calls `f` with `k` appended to
   the running run's keys, restored however `f` exits. Outside a body it
   calls `f` unkeyed."
  [k f]
  (if-let [r (processing-run*)]
    (let [prev (g r rw/R-KEY)]
      (s! r rw/R-KEY (conj (or prev []) k))
      (try (f) (finally (s! r rw/R-KEY prev))))
    (f)))

(defn ^:no-doc active-keys
  "The keys of the active `with-key` forms of the running run, outermost
   first, or nil (also outside a body)."
  []
  (when-let [r (processing-run*)] (g r rw/R-KEY)))

(defn ^:no-doc run-id
  "The id of the run this thread is processing, or nil."
  []
  (when-let [r (processing-run*)] (g r rw/ID)))

(defn- frame-of
  "§8.2 addresses: the creation keys of the entities that created `x`, and
   of `x` itself; [] for an entity the host created."
  [x]
  (or (g x (if (comp? x) rw/C-FRAME rw/K-FRAME)) []))

(defn- set-origin!
  "Records how `x` was created: its `frame` and the creating run `r`'s path."
  [x frame r]
  (if (comp? x)
    (do (s! x rw/C-FRAME frame) (s! x rw/C-PATH (g r rw/R-PATH)) (s! x rw/C-BIND (thread-frame)))
    (do (s! x rw/K-FRAME frame) (s! x rw/K-PATH (g r rw/R-PATH))))
  x)

(defn ^:no-doc push-path!
  "§8.2 P1, entering `with-path`: appends `p` to the running run's path.
   Returns the path to restore at exit; nil outside a body."
  [p]
  (require-body!)
  (when-let [r (processing-run*)]
    (let [prev (g r rw/R-PATH)]
      (s! r rw/R-PATH (not-empty (into (or prev []) p)))
      [prev])))

(defn ^:no-doc pop-path!
  "§8.2 P2, leaving `with-path`: restores the path `push-path!` returned."
  [saved]
  (when saved
    (when-let [r (processing-run*)]
      (s! r rw/R-PATH (nth saved 0)))))

(defn- reject!
  "Z#83: run `r`'s creation rejected `x`, a predecessor in the basis (the kept
   prefix of a restart from the body, T11): `x` joins the adoption basis, so
   T12 releases it and the next cut drops it, as a rejected predecessor of the
   adoption basis."
  [w r x]
  (commit! w [:reject (g r rw/ID) (g x rw/ID)])
  nil)

(defn- adopt!
  "The creation of `c` with `key` in run `r`, from its basis or its adoption
   basis, when `ok?` accepts it (kind, captures, path, initial state). A
   rejected candidate stays in the adoption basis: the model's fresh creation
   leaves its predecessor there (T1, T4, create-link), for T12 or the next
   cut; one from the basis moves there first (Z#83)."
  [w r c key ok?]
  (let [basis (or (gm c rw/C-BASIS) (let [l (alist)] (s! c rw/C-BASIS l) l))
        abk (when (vector? key) (g c rw/C-ADOPT-K))]
    (if (vector? key)
      ;; keyed (Z#82): the counts make the key new in the basis, except for
      ;; the prefix a restart from the body re-creates (C-KEPT-K)
      (if-let [x (some->> (get abk key) (rv w))]
        (when (ok? x)
          (s! c rw/C-ADOPT-K (not-empty (dissoc abk key)))
          (aadd! basis x)   ; the adoption reference moves to the basis
          x)
        (when-let [x (some->> (get (g c rw/C-KEPT-K) key) (rv w))]
          (s! c rw/C-KEPT-K (not-empty (dissoc (g c rw/C-KEPT-K) key)))
          (if (ok? x)
            x   ; it stays in the basis
            ;; it leaves the basis at T12 or the next cut (take-rejected!)
            (do (s! c rw/C-REJ (conj (or (g c rw/C-REJ) []) x))
                (reject! w r x)))))
      (let [bi (find-created w basis key)
            ab (gm c rw/C-ADOPT)
            ai (when-not bi (find-created w ab key))]
        (cond bi (let [x (rv w (anth basis bi))]
                   (when-let [kept (g c rw/C-KEPT-K)]
                     (s! c rw/C-KEPT-K (not-empty (dissoc kept key))))
                   (if (ok? x)
                     x
                     (do (aput! basis bi (rv w (anth basis (dec (acount basis)))))
                         (apop! basis)
                         (aadd! (or ab (let [l (alist)] (s! c rw/C-ADOPT l) l)) x)   ; its reference moves along
                         (reject! w r x))))
              ai (let [x (rv w (anth ab ai))]
                   (when (ok? x)
                     (aput! ab ai (rv w (anth ab (dec (acount ab))))) (apop! ab)
                     (aadd! basis x)   ; the adoption reference moves to the basis
                     x)))))))

(declare admit-change! admitting host-sealed? host-released?)

(defn- body-released!
  "C1 Q5/Q8 (user decision 2026-11-18, model root-shut on body paths): a
   released world takes no new work, also from a run still in its slice (a
   body that released its own world): a creation throws :org.replikativ.spindel.core/released before
   any item or state change."
  []
  (when (g (processing-world*) rw/W-RELEASED) (throw (released-ex))))

(defn ^:no-doc in-computation?
  "Only a computation can readopt a previously created input link."
  []
  (when-let [r (processing-run*)]
    (comp? (rv (processing-world*) (g r rw/R-OF)))))

(defn ^:no-doc fold-key
  "Identity for T3 readoption without retaining a position or its suffix."
  [^Handle p]
  (let [^objects cell (.-cell p)]
    (lt/locked #(or (:fold-key (aget cell 2))
                    (let [key (object-array 0)]
                      (aset cell 2 (assoc (aget cell 2) :fold-key key))
                      key)))))

(defn ^:no-doc fold-state []
  (g (rv (processing-world*) (g (valid-run) rw/R-OF)) rw/C-FOLD))

(defn ^:no-doc advance-fold!
  "Only immutable link reads and pure steps precede this checkpoint.
   A cancelled run can restart here. Never advance a replacement's cursor."
  [state]
  (let [r (valid-run)
        c (rv (processing-world*) (g r rw/R-OF))]
    (when (current? c r) (s! c rw/C-FOLD state)))
  state)

(defn ^:no-doc create-comp-with-state!
  "T3. `site` is a macro-time int, `inputs` the captured values."
  [site inputs body cursor]
  (require-body!)
  (if-let [r (processing-run*)]
    (when (valid-run)
      (body-released!)
      (let [w (processing-world*)
            c (rv w (g r rw/R-OF))
            ;; §5.2: first, so a rejected creation (the ordinal limit)
            ;; changes nothing: no effect index, id or registration
            key (creation-key! r site)]
        (if-not (comp? c)
          ;; Created by a task run: owned by the run scope, retained by demand.
          (let [at (next-at! r)
                child (set-origin! (new-comp! w (run-scope! w r) 0 at inputs body 0 cursor)
                                   (conj (frame-of c) key) r)]
            (aadd! (g w rw/W-RQ) child)
            (let [h (handle! w child)]
              (commit! w [:create-comp (g r rw/ID) (g child rw/ID) [:identity-seq inputs] [:opaque body]])
              h))
          (let [child (adopt! w r c key comp?)
                at (next-at! r)]   ; after a [:reject] item (Z#83), which ticks nothing
            (if child
              (let [same? (and (same-inputs? inputs (g child rw/C-INPUTS))
                               (= (g r rw/R-PATH) (g child rw/C-PATH)))]
                (s! child rw/AT at)   ; adoption reuses the live handle, or makes one (Z#29)
                ;; bindings are not inputs: the latest creation's frame, no rerun
                (s! child rw/C-BIND (thread-frame))
                (when-not same?
                  ;; W#5: like a write to the rerun source; §8.2 P4 a new path
                  (s! child rw/C-INPUTS inputs)
                  (s! child rw/C-FOLD cursor)
                  (s! child rw/C-PATH (g r rw/R-PATH))
                  (s! child rw/C-BODY body)
                  (if (g child rw/C-IDLE)
                    (do (s! child rw/C-IDLE false) (s! child rw/C-VALIDITY nil)
                        (s! child rw/C-EPOCH (inc (gl child rw/C-EPOCH))))
                    (do (s! child rw/C-EPOCH (inc (gl child rw/C-EPOCH)))
                        (s! child rw/C-RESTART true)
                        (mark-from! w child)
                        (maybe-schedule! w child))))
                ;; §11.4: the outcome of the capture comparison is the evidence
                (commit! w [:create-comp (g r rw/ID) (g child rw/ID) [:identity-seq inputs] [:opaque body]
                            (if same? :equal :changed)])
                ;; the item first: its projection is the readoption itself; a new
                ;; handle (a dead one replaced) follows as its own [:handle-new]
                (handle! w child))
              ;; A body creation gets the body's weak handle (Z#13): +1 in handle!
              ;; The creator's identity is model data, not a retention edge.
              (let [child (set-origin! (new-comp! w (g c rw/ID) key at inputs body 0 cursor) (conj (frame-of c) key) r)]
                (aadd! (gm c rw/C-BASIS) child)
                (ref-inc! child)
                (set-creator! child c)
                (let [h (handle! w child)]
                  (commit! w [:create-comp (g r rw/ID) (g child rw/ID) [:identity-seq inputs] [:opaque body]])
                  h)))))))
    (let [w (require-creation-world :spin (current-world))
          h (top-handle w :computation)
          fr (host-frame)]               ; the caller's, before the item may move threads
      ;; C2: no new host work in a sealed world
      (admitting w
                 #(gated w
                         ;; admitted before T21, processed after it: refused, the handle
                         ;; stays unbound (its operations fail with :org.replikativ.spindel.core/released)
                         (if (host-released? w)
                           (do (top-refused! w h)
                               (refuse! w [:create-comp-top (g (rv w (g w rw/W-ROOT)) rw/ID) 0 [:identity-seq inputs] [:opaque body]]))
                           (let [c (new-comp! w (rv w (g w rw/W-ROOT)) 0 0 inputs body 1 cursor)]
                             (s! c rw/C-BIND fr)
                             (bind-handle! h c)
                             (aadd! (g w rw/W-RQ) c)   ; outside live: Rule R makes it idle (§3.4)
                             (commit! w [:create-comp-top (g (rv w (g w rw/W-ROOT)) rw/ID) (g c rw/ID) [:identity-seq inputs] [:opaque body]])))))
      h)))

(defn ^:no-doc create-comp! [site inputs body]
  (create-comp-with-state! site inputs body nil))

(defn- new-task! [w owner key at inputs body handles]
  (let [k (debtor-row w (alloc-ids! w 3) rw/T-TASK rw/K-SIZE owner key at handles)]
    (s! k rw/K-BODY body)
    ;; the captures are compared only to adopt a computation's task (§5.2);
    ;; elsewhere they are not kept (a running task would retain them, e.g. a
    ;; sequence head), except in verify mode for the projection
    (s! k rw/K-INPUTS (when (or (comp? owner) (logging? w)) inputs))
    (s! k rw/K-DONE false)
    (register! w k)))

(defn- start-task!
  "A task's run, starting from `frame` (its creator's bindings)."
  [w k frame]
  (let [r (new-run! w (inc (id-of k)) k 0)]
    (s! r rw/R-BIND frame)
    (aadd! (g w rw/W-START) r)
    r))

(defn- fork-local-opt
  "Validate `task-with` options before allocating anything for T4."
  [opts]
  (when-let [opts (options :task-with #{:fork-local? :limits} opts)]
    (when-some [limits (:limits opts)]
      (if (and (map? limits)
               (seq limits)
               (every? (fn [[k n]]
                         (and (#{:work-units :retained-units :timeout-ms} k)
                              (integer? n)
                              (<= 0 n 9007199254740991)))
                       limits))
        (throw (invalid-ex :task-with "task-with: limits are reserved" {:limits :unavailable}))
        (throw (invalid-ex :task-with "task-with: invalid limits" {:limits :invalid}))))
    (boolean (:fork-local? opts))))

(defn ^:no-doc start-task-at!
  "T4. Inside a computation run the task is a creation in its basis,
   adopted by later runs (§5.2); inside a task run it is a structured child
   of the run scope (Q10); at top level it is owned by the root scope.
   `opts` (`task-with`): `{:fork-local? true}` makes the task fork-local
   (Z#77), as is every task created under a fork-local scope; never inside
   a computation."
  ([site inputs body] (start-task-at! site inputs body nil))
  ([site inputs body opts]
   (require-body!)
   (if-let [r (processing-run*)]
     (when (valid-run)
       (body-released!)
       (let [w (processing-world*)
             local (fork-local-opt opts)
             owner (g r rw/R-OF)
             _ (when (and local (comp? owner))
                 (throw (invalid-ex :fork-local "a computation's tasks are never fork-local (Z#77)")))
             x (rv w owner)
             key (creation-key! r site)]   ; §5.2: first, a rejected creation changes nothing
         (if (comp? x)
           (let [old (adopt! w r x key #(and (task? %) (same-inputs? inputs (g % rw/K-INPUTS))
                                             (= (g r rw/R-PATH) (g % rw/K-PATH))))   ; §8.2 P4
                 at (next-at! r)]
             (if old
               (do (s! old rw/AT at)
                   ;; §11.4: the capture comparison accepted `old`; the item
                   ;; states that outcome as its evidence
                   (commit! w [:spawn (g r rw/ID) [:opaque body] (g old rw/ID) [:identity-seq inputs] :equal])
                   ;; the item first: its projection is the readoption itself; a new
                   ;; handle (a dead one replaced) follows as its own [:handle-new]
                   (handle! w old))
               ;; changed captures or path: a fresh task; the predecessor stays
               ;; in the adoption basis and runs until T12 or the next cut (T4)
               (let [k (set-origin! (new-task! w x key at inputs body 0) (conj (frame-of x) key) r)]
                 (aadd! (gm x rw/C-BASIS) k)
                 (ref-inc! k)
                 (set-creator! k x)
                 (start-task! w k (thread-frame))
                 (let [h (handle! w k)]
                   (commit! w [:spawn (g r rw/ID) [:opaque body] (g k rw/ID) [:identity-seq inputs]])
                   h))))
           (let [at (next-at! r)
                 s (current-scope! w r)
                 local (or local (boolean (g s rw/S-LOCAL)))   ; Z#77: K2 inheritance
                 k (set-origin! (new-task! w s 0 at inputs body 0) (conj (frame-of x) key) r)]
             (when local (s! k rw/K-LOCAL true))
             (hs/oset-add! (gm s rw/S-TASKS) (id-of k) k)
             (ref-inc! k)
             (start-task! w k (thread-frame))
             (let [h (handle! w k)]
               (commit! w (cond-> [:spawn (g r rw/ID) [:opaque body] (g k rw/ID) [:identity-seq inputs]]
                            local (conj true)))
               h)))))
     (let [w (require-creation-world :task (current-world))
           local (fork-local-opt opts)
           h (top-handle w :task)
           fr (host-frame)]               ; the caller's, before the item may move threads
      ;; C2: no new host work in a sealed world
       (admitting w
                  #(gated w
                          (let [s (rv w (g w rw/W-ROOT))]
                           ;; admitted before T21, processed after it: refused, the handle
                           ;; stays unbound (its operations fail with :org.replikativ.spindel.core/released)
                            (if (host-released? w)
                              (do (top-refused! w h)
                                  (refuse! w (cond-> [:spawn-top (g s rw/ID) [:opaque body] 0 [:identity-seq inputs]]
                                               local (conj true))))
                              (let [k (new-task! w s 0 0 inputs body 1)]
                                (when local (s! k rw/K-LOCAL true))
                                (bind-handle! h k)
                                (hs/oset-add! (gm s rw/S-TASKS) (id-of k) k)
                                (ref-inc! k)
                                (start-task! w k fr)
                                (commit! w (cond-> [:spawn-top (g s rw/ID) [:opaque body] (g k rw/ID) [:identity-seq inputs]]
                                             local (conj true))))))))
       h))))

;; ---------------------------------------------------------------------------
;; Idle validation (§3.4, R#3)

(defn- validity-entry
  "§3.4: an idle computation's validity records its debtor (held: a fork's
   cut keeps every debtor of every certificate it can see, B1), the
   recorded version, site and baseline, and the debtor's ID."
  [d ver at base]
  [d ver at base (g d rw/ID)])

(defn- validity-removed?
  "Validation of an open world's idle cache (§3.4): Rule R removed debtor
   `d` (its view in `w`). Its marker is set in every mode exactly at
   removal, after `rv` (so a fork's image from before stays unmarked); an
   inherited row a fork sees removed was removed before its cut."
  [_w d]
  (boolean (g d rw/REMOVED)))

(defn- validity-debtor
  "The debtor a validity entry names, as `w` sees it (read-only: a fork does
   not copy a debtor to find that it is gone), or nil once removed."
  [w [x]]
  (let [d (peek-row w x)]
    (when-not (validity-removed? w d) d)))

(defn- idle-certificate [c]
  ;; A fresh computation has no result to reuse, even when it has no reads.
  (if (some? (g c rw/C-DONE-EPOCH)) (g c rw/C-VALIDITY) :invalid))

(defn- finish-validation! [w c edges vs]
  (s! c rw/C-IDLE false)
  (s! c rw/C-VALIDITY nil)
  (if (= :invalid vs)
    ;; B2: a stale result needs a new epoch. A fresh row can start as is.
    (when (some? (g c rw/C-DONE-EPOCH))
      (s! c rw/C-EPOCH (inc (gl c rw/C-EPOCH))))
    (let [ins (gm c rw/C-INS)]
      (dotimes [i (count vs)]
        (let [[x ver at base] (nth vs i)]
          ;; A final debtor needs no edge (Z#51) or copy (SF4). A restored
          ;; computation edge raises its creditor as in T6 (I12).
          (when-not (final? (peek-row w x))
            (let [d (rv w x)]
              (when-not (and (comp? d) (not (raise-rank! w c d)))
                (let [e (item-edge! w edges rw/EK-DEP c d at)]
                  (s! e rw/E-SEEN ver)
                  (s! e rw/E-BASE base)
                  (aadd! ins e)))))))
      (order-deps! ins)
      (s! c rw/C-DONE-EPOCH (g c rw/C-EPOCH))))
  ;; A task can consume the value without an edge. Rule R demotes the
  ;; unreferenced computation again after the demanding item (§3.3).
  (when (zero? (gl c rw/REFS)) (aadd! (g w rw/W-RQ) c)))

(defn- validate!
  "Validate an idle computation's certificate in read order (§3.4).
   A suspended caller resumes at the same entry after its debtor wakes.
   Debtors restored before a later mismatch have already taken their IDs."
  [w root edges]
  (loop [c root, vs (idle-certificate root), i 0, parents nil]
    (if (and (not= :invalid vs) (< i (count vs)))
      (let [[x ver] (nth vs i)
            d (when x (peek-row w x))]
        (cond
          (or (nil? d) (validity-removed? w d))
          (recur c :invalid 0 parents)

          (and (comp? d) (g d rw/C-IDLE))
          (let [child (rv w x)]
            (recur child (idle-certificate child) 0 (cons [c vs i] parents)))

          (and (== (long ver) (gl d rw/VERSION)) (or (source? d) (live? d)))
          (recur c vs (inc i) parents)

          :else (recur c :invalid 0 parents)))
      (do
        (finish-validation! w c edges vs)
        (when-let [[parent entries index] (first parents)]
          (recur parent entries (long index) (next parents)))))))

(defn- link-host-demand! [w kind cb d]
  (if (and (comp? d) (g d rw/C-IDLE))
    (let [edges (alist)
          e (item-edge! w edges kind host-cred d 0)]
      (validate! w d edges)
      (finish-edge-block! w edges 0)
      (publish-host-edge! w e cb))
    (link! w kind cb d 0)))

;; ---------------------------------------------------------------------------
;; Demand

(declare start-realizer! empty-inputs)

(defn- demand!
  "Runs a demanded debtor that needs a run and is eligible (T6 demand). An
   unrealized pull link starts its realizer (C0)."
  [w d]
  (cond
    (comp? d)
    (do (when (g d rw/C-IDLE)
          (let [edges (alist)]
            (validate! w d edges)
            (when (pos? (acount edges)) (finish-edge-block! w edges 0))))
        (when (and (needs-run? w d) (eligible? w d))
          (if (or (let [r (processing-run*)] (and r (identical? (processing-world*) w) (g (rv w r) rw/R-SLICE)))
                  ;; a host callback or nested world entry interrupted that slice
                  (interrupted-slice? w))
            ;; D0: a host operation of this world inside a slice (observe!,
            ;; value-async, pin!), also from a watch callback the slice's
            ;; write runs, leaves the world's one slice to the running run;
            ;; the demanded run is dispatched at the next drain step. An
            ;; await parks its run first (its slice is free), so it still runs
            ;; the debtor on the host stack (I10).
            (when-not (g d rw/C-QUEUED)
              (s! d rw/C-QUEUED true)
              (aadd! (g w rw/W-READY) d))
            (dispatch! w d))))
    (task? d) nil
    ;; a released world's root scope is closed: no realizer starts there
    (link? d) (when (and (zero? (gl d rw/VERSION)) (g d rw/X-OPEN) (nil? (g d rw/X-RTASK))
                         (some? (nth (g d rw/X-REALIZE) 0))
                         (g (rv w (g w rw/W-ROOT)) rw/S-OPEN))
                (start-realizer! w d))))

;; ---------------------------------------------------------------------------
;; Rule R (§3.3) by retention counts

(declare pk)

(defn- demote!
  "§3.3 step 1.3: a computation outside `live`. Inside Rule R the round has
   cancelled every run outside `live` before (step 1.2, `act-dead!`); the
   tasks of C's basis that a root still holds are cancelled here, before
   its edges are removed (the model's `demote`)."
  [w c]
  (let [r (rv w (g c rw/C-RUN))
        ;; Z#42: C.run is current as the demotion starts (the model's
        ;; demote-cur); a run that retired in step 1.2 left nothing to make
        ;; stale, one that survives in cleanup must not count as current (I10)
        cur? (current? c r)]
    ;; the model's demote-cancels, before the edges go: C's run, then the
    ;; runs of the tasks in its basis and adoption lists, newest first. A
    ;; task cancelled here still reaches C through its edge (an
    ;; invalidation: C's run is cancelled already)
    (when r (cancel! w r :org.replikativ.spindel.core/cancelled))
    (let [tasks (fn [acc x]
                  (let [x (pk w x)]
                    (if-let [kr (when (task? x) (pk w (g x rw/K-RUN)))] (assoc acc (g kr rw/ID) kr) acc)))
          krs (as-> (sorted-map-by >) acc
                (reduce tasks acc (some-> (g c rw/C-BASIS) seq))
                (reduce tasks acc (some-> (g c rw/C-ADOPT) seq))
                (reduce tasks acc (vals (g c rw/C-ADOPT-K))))]
      (doseq [kr (vals krs)] (cancel! w (rv w kr) :org.replikativ.spindel.core/cancelled)))
    (when cur? (s! c rw/C-EPOCH (inc (gl c rw/C-EPOCH)))))
  (let [ins (gm c rw/C-INS)
        _ (when (map? (g c rw/C-UNREAD)) (order-deps! ins))
        validity (loop [acc []]
                   (if (pos? (acount ins))
                     (let [e (rv w (apop! ins))
                           d (rv w (g e rw/E-DEBTOR))
                           acc (conj acc (validity-entry d (g e rw/E-SEEN) (g e rw/E-AT) (g e rw/E-BASE)))]
                       (unlink! w e)
                       (recur acc))
                     acc))]
    (let [rej (take-rejected! w c)]   ; Z#83: adoption rows, released as such
      (when-let [b (g c rw/C-BASIS)]
        (s! c rw/C-BASIS nil)
        (dotimes [i (acount b)]
          (let [x (rv w (anth b i))]
            (when (stream? x) (close-source! w x))   ; C0: like its tasks, inside this item
            (basis-release! w x))))
      (release-adoption! w c)
      (doseq [x rej] (release-adopted! w (rv w x))))
    (s! c rw/C-PENDING 0)
    (if (or (some? (g c rw/C-DONE-EPOCH)) (handle-held? w c))
      (do (s! c rw/C-IDLE true)
          ;; §3.4: an idle computation keeps no run; each of its runs still
          ;; in cleanup keeps it as a tombstone (§3.2, C-RUNS) until it retires
          (s! c rw/C-RUN nil)
          ;; Z#64: a dirty computation (its result is not for its current
          ;; epoch: invalidated, or re-demoted right after a failed
          ;; validation) is :invalid, never valid by an empty edge list
          ;; A fresh one (no result) takes it from the removed edges too
          ;; (§3.3); an edge that never consumed a version makes it fail (Z#24).
          (s! c rw/C-VALIDITY (if (and (or (nil? (g c rw/C-DONE-EPOCH))
                                           (== (gl c rw/C-DONE-EPOCH) (gl c rw/C-EPOCH)))
                                       (every? (comp some? second) validity))
                                validity
                                :invalid)))
      ;; a run in cleanup keeps it as a tombstone (§3.2); it goes at retirement.
      ;; Demoted by the backward search, other garbage may still count it:
      ;; it goes when the last reference does (§10.10)
      (when (zero? (gl c rw/C-RUNS))
        ;; marked either way: a round may meet it queued again
        (s! c rw/C-DOOMED true)
        (when (zero? (gl c rw/REFS)) (remove-comp! w c))))))

(declare savepoint-held?)

(defn- rq-step!
  "Rule R for a row whose retention count reached 0. Read-only first (SF4):
   a fork copies an inherited row only to change it, and a held one (an
   inherited source, done task or idle computation) is left as it is."
  [w x0]
  (let [row (pk w x0)]
    (when (and row (zero? (gl row rw/REFS)))
      (cond
        (comp? row)
        (cond
          (g row rw/C-DOOMED)
          (if (handle-held? w row)
            ;; doomed before a fork's cut: the fork holds it (fork = snapshot),
            ;; as a fresh idle computation
            (let [row (rv w x0)] (s! row rw/C-DOOMED false) (s! row rw/C-IDLE true))
            (remove-comp! w (rv w x0)))
          (not (g row rw/C-IDLE))
          (let [row (rv w x0)]
            (demote! w row)
            ;; a run in cleanup keeps its computation as a tombstone (§3.2)
            (when (and (g row rw/C-IDLE) (not (handle-held? w row)) (zero? (gl row rw/C-RUNS)))
              (remove-comp! w row)))
          (and (not (handle-held? w row)) (zero? (gl row rw/C-RUNS)))
          (remove-comp! w (rv w x0)))
        (task? row)
        (do
          ;; §3.3 step 1.2: a computation's running task outside live
          ;; (no creation list, edge or host wait retains it) is
          ;; cancelled; a handle admits only a completed task (§3.4). Roots 5
          ;; and 6 are not counted: a task parked on a pending savepoint stays
          (when-not (g row rw/K-DONE)
            (when-let [kr (rv w (g row rw/K-RUN))]
              (let [o (rv w (g row rw/OWNER))]
                (when (and o (comp? o) (not (savepoint-held? w row))) (cancel! w kr :org.replikativ.spindel.core/cancelled)))))
          ;; a run in cleanup keeps its task as a tombstone; it goes at retirement
          (let [row (pk w x0)]
            (when (and (g row rw/K-DONE) (not (held? w row)) (nil? (pk w (g row rw/K-RUN))))
              (unregister! w (rv w x0)))))
        (source? row)
        (when-not (held? w row)
          (let [x (rv w x0)]
            ;; A bounded link points back to its stream. Once the producer
            ;; retires, keep the tail row for scope close, but drop its handle
            ;; so the registry cannot keep the tail generation alive via x.
            (when (and (stream? x) (g x rw/X-MAX))
              (s! x rw/X-VALUE (handle-row w (g x rw/X-VALUE)))
              (let [state (g x rw/X-READ)]
                (when (map? state)
                  (s! x rw/X-READ
                      (update state :members
                              #(update-vals % (fn [m] (update m :tail (partial handle-row w)))))))))
            (unregister! w x)))
        (== rw/T-ROUTER (gl row rw/TYPE))
        (when-not (held? w row) (remove-router! w (rv w x0)))))))

;; ---------------------------------------------------------------------------
;; Rule R (§3.3) for retention cycles: backward search (§10.10)
;;
;; Reference counts miss a cycle of references nothing reaches. A row that
;; lost a §3.2 retainer (W-PURPLE) is searched backward over its retainers
;; until a root: a search that finds none explored a set closed under
;; retainers and holding no root, which is outside `live` as a whole. Reads
;; go through `peek-row` (no copy in a fork); the only writes are the
;; demotions and cancellations of that set.

(def ^:private root :org.replikativ.spindel.core/root)

#?(:clj (def ^:private objects-class (Class/forName "[Ljava.lang.Object;")))

(defn- pk
  "Read-only view of a row reference, nil for anything else (a host
   callback, nil)."
  [w x]
  (when #?(:clj (instance? objects-class x) :cljs (array? x)) (peek-row w x)))

(defn- run-alive? [r] (and r (not (== rw/ACT-DONE (gl r rw/R-ACT)))))

(defn- root-edge? [e]
  (let [k (gl e rw/E-KIND)]
    (or (== k rw/EK-OBSERVE) (and (== k rw/EK-WAIT) (host-cred? (g e rw/E-CRED))))))

(defn- pinned? [w x] (some? (hs/mget (g w rw/W-PINS) (g x rw/ID))))

(defn- savepoint-held?
  "§3.1 roots 5 and 6 on the parked run's entity (the savepoint edge's
   debtor, §2): its alive run owns an armed savepoint resource of this
   world's own (W-ARMED), or the pending activation."
  [w k]
  (when-let [r (pk w (g k rw/K-RUN))]
    (when (run-alive? r)
      (let [armed (g w rw/W-ARMED)
            pend (g w rw/W-PENDING-ACT)]
        (when-let [zs (g r rw/R-RES)]
          (loop [i 0]
            (when (< i (acount zs))
              (let [z (pk w (anth zs i))
                    id (g z rw/ID)]
                (if (and (= :savepoint (g z rw/Z-KIND)) (== rw/Z-ARMED (gl z rw/Z-PHASE))
                         (or (and armed (some? (hs/oset-get armed id)))
                             (and pend (== (long pend) (long id)))))
                  true
                  (recur (inc i)))))))))))

(defn- add-edge-retainers!
  "An edge's own retainers, added to `out`: the search steps over edges."
  [w e out]
  (cond
    (root-edge? e) (aadd! out root)
    (== rw/EK-DEP (gl e rw/E-KIND))
    (do (let [c (pk w (g e rw/E-CRED))] (when (and c (not (g c rw/C-IDLE))) (aadd! out c)))
        (when-let [a (pk w (g e rw/E-ACT))] (aadd! out a)))
    :else (when-let [a (pk w (g e rw/E-CRED))] (aadd! out a))))

(defn- add-retainers!
  "Adds the §3.2 retainers of row `x` to `out` (rows, or :org.replikativ.spindel.core/root for a §3.1
   root), cheap ones first, through reverse pointers; with `inline?` an
   edge is replaced by its own retainers. A scope's scan of its tasks is
   `add-scan!`, done last and only when needed."
  [w x out inline?]
  (let [t (gl x rw/TYPE)]
    (cond
      (or (== t rw/T-COMP) (== t rw/T-TASK))
      (let [comp (== t rw/T-COMP)
            cr (pk w (g x (if comp rw/C-CREATOR rw/K-CREATOR)))
            bs (g x (if comp rw/C-BASES rw/K-BASES))
            r (pk w (g x (if comp rw/C-RUN rw/K-RUN)))
            outs (g x rw/OUTS)]
        (when (or (pinned? w x) (and (not comp) (savepoint-held? w x))) (aadd! out root))
        (when cr (aadd! out cr))
        (dotimes [i (acount outs)]
          (let [e (pk w (anth outs i))] (if inline? (add-edge-retainers! w e out) (aadd! out e))))
        (cond (nil? bs) nil
              (map? bs) (doseq [[h] (vals bs)] (aadd! out (pk w h)))
              :else (aadd! out (pk w bs)))
        (when (run-alive? r) (aadd! out r)))

      (== t rw/T-RUN)
      (let [e (pk w (g x rw/R-OF)) id (g x rw/ID)]
        (when (and (task? e) (= id (some-> (pk w (g e rw/K-RUN)) (g rw/ID)))) (aadd! out e))
        (when (and (comp? e) (not (g e rw/C-IDLE)) (= id (some-> (pk w (g e rw/C-RUN)) (g rw/ID)))
                   (or (run-alive? x) (== (gl x rw/R-EPOCH) (gl e rw/C-EPOCH))))
          (aadd! out e))
        (when (task? e)
          (let [o (pk w (g e rw/OWNER))]
            (when (and o (== rw/T-SCOPE (gl o rw/TYPE)) (some? (hs/oset-get (g o rw/S-TASKS) (g e rw/ID))))
              (aadd! out o)))))

      (== t rw/T-SCOPE)
      (let [cs (g x rw/S-CHILDREN)
            r (pk w (g x rw/S-RUN))]
        (when (or (= (g x rw/ID) (g (g w rw/W-ROOT) rw/ID))
                  (and (= :explicit (g x rw/S-KIND)) (g x rw/S-OPEN)))
          (aadd! out root))
        (dotimes [i (acount cs)] (aadd! out (pk w (anth cs i))))
        (when (run-alive? r) (aadd! out r)))

      (== t rw/T-ACT)
      (let [r (pk w (g x rw/A-RUN))]
        (when (and (run-alive? r) (= (g x rw/ID) (some-> (pk w (g r rw/R-ACTV)) (g rw/ID)))) (aadd! out r)))

      (== t rw/T-EDGE) (add-edge-retainers! w x out)

      :else nil)))

(defn- add-scan!
  "A scope's last retainers: the alive task runs whose run scope was never
   materialized hold it through that scope (the parent rule, Z#26)."
  [w x out]
  (when (== rw/T-SCOPE (gl x rw/TYPE))
    (let [ts (g x rw/S-TASKS)]
      (when (pos? (hs/oset-count ts))
        (let [it #?(:clj (.iterator (.values ^java.util.LinkedHashMap ts)) :cljs (.values ts))]
          (loop []
            (let [k #?(:clj (when (.hasNext ^java.util.Iterator it) (.next ^java.util.Iterator it))
                       :cljs (let [n (.next it)] (when-not (.-done n) (.-value n))))]
              (when k
                (let [k (pk w k) r (pk w (g k rw/K-RUN))]
                  (when (and (run-alive? r) (nil? (g r rw/R-SROW))) (aadd! out r)))
                (recur)))))))))

(defn ^:no-doc retainers
  "The §3.2 retainers of row `x` (rows, or :org.replikativ.spindel.core/root for a §3.1 root): the
   reverse of the retention edges, read through reverse pointers. Lemma R
   of §10.10: exactly the rows that have `x` as a successor; verify mode
   checks it against `verify/retention-graph`."
  [w x]
  (let [out (alist)]
    (add-retainers! w x out false)
    (add-scan! w x out)
    (vec out)))

;; The search memo of a `rule-r!` call: ID -> :org.replikativ.spindel.core/dead in one map, kept for
;; the call; ID -> :org.replikativ.spindel.core/live | :org.replikativ.spindel.core/busy in another, replaced after each round.
(defn- memo-new [] (doto (object-array 2) (aset 0 (hs/vmap)) (aset 1 (hs/vmap))))
(defn- memo-get [^objects m id] (or (hs/mget (aget m 0) id) (hs/mget (aget m 1) id)))
(defn- memo-put! [^objects m id v] (hs/mput! (aget m (if (= v :org.replikativ.spindel.core/dead) 0 1)) id v))
(defn- memo-del! [^objects m id] (hs/mdel! (aget m 1) id))

;; The search's reusable scratch, one per world (W-RR-SCRATCH), taken by a
;; `rule-r!` call and given back emptied: [memo frames rets visited ^longs lo
;; ^longs nxt busy?]. A frame is a row in `frames` with its retainers at
;; rets[lo, end): end is the next frame's lo, or the size of `rets` for the
;; top frame; `nxt` is the next retainer to try, negative once the scope
;; scan (`add-scan!`) was added.
(defn- scratch-new ^objects []
  (doto (object-array 7)
    (aset 0 (memo-new)) (aset 1 (alist)) (aset 2 (alist)) (aset 3 (alist))
    (aset 4 (long-array 16)) (aset 5 (long-array 16))))

(defn- scratch-take!
  "The world's scratch, or a fresh one when it is in use (a nested
   `rule-r!`). A finished world (SF2) keeps none."
  ^objects [w]
  (let [^objects sc (g w rw/W-RR-SCRATCH)]
    (if (and sc (not (aget sc 6)))
      (do (aset sc 6 true) sc)
      (let [^objects sc (scratch-new)]
        (when (and (nil? (g w rw/W-RR-SCRATCH)) (not (g w rw/W-FINISHED)))
          (s! w rw/W-RR-SCRATCH sc))
        (aset sc 6 true)
        sc))))

(defn- scratch-give!
  "Empties the scratch (it keeps no row and no ID between calls)."
  [^objects sc]
  (let [^objects m (aget sc 0)]
    (hs/mclear! (aget m 0)) (hs/mclear! (aget m 1)))
  (aclear! (aget sc 1)) (aclear! (aget sc 2)) (aclear! (aget sc 3))
  (aset sc 6 false))

(defn- grow-longs!
  "The scratch's long array at slot `k`, grown to hold index `d`."
  ^longs [^objects sc k d]
  (let [^longs a (aget sc k)]
    (if (< (long d) (alength a))
      a
      (let [b #?(:clj (java.util.Arrays/copyOf a (* 2 (alength a)))
                 :cljs (let [b (long-array (* 2 (alength a)))] (dotimes [i (alength a)] (aset b i (aget a i))) b))]
        (aset sc k b)
        b))))

(defn- push-frame!
  "Enters `y`: marks it busy, records it visited and pushes its frame."
  [w ^objects sc y]
  (let [memo (aget sc 0) frames (aget sc 1) rets (aget sc 2)
        d (acount frames)
        ^longs lo (grow-longs! sc 4 d)
        ^longs nx (grow-longs! sc 5 d)]
    (aset lo d (long (acount rets)))
    (aset nx d (long (acount rets)))
    (add-retainers! w y rets true)
    (memo-put! memo (g y rw/ID) :org.replikativ.spindel.core/busy)
    (aadd! (aget sc 3) y)
    (aadd! frames y)))

(defn- stack-live!
  "The rows on the stack are a root path's."
  [^objects sc]
  (let [memo (aget sc 0) frames (aget sc 1)]
    (dotimes [i (acount frames)] (memo-put! memo (g (anth frames i) rw/ID) :org.replikativ.spindel.core/live))))

(defn- search!
  "Backward search from `x`: true once a root path is found (its rows are
   live); false when the explored rows, all in the scratch's `visited`, have
   none (they are dead). Iterative (chains are deep), stepping over edges,
   without allocating: the frames, their retainers and the memo live in the
   world's scratch (`scratch-take!`). The memo: ID -> :org.replikativ.spindel.core/live | :org.replikativ.spindel.core/dead |
   :org.replikativ.spindel.core/busy."
  [w ^objects sc x]
  (let [memo (aget sc 0) frames (aget sc 1) rets (aget sc 2)]
    (aclear! frames) (aclear! rets)
    (push-frame! w sc x)
    (loop []
      (let [d (dec (acount frames))]
        (if (neg? d)
          false
          (let [^longs lo (aget sc 4) ^longs nx (aget sc 5)
                i (aget nx d)
                scanned? (neg? i)
                i (if scanned? (- (- i) 1) i)
                end (acount rets)]
            (cond
              (< i end)
              (let [r (anth rets i)]
                (aset nx d (if scanned? (- (- (inc i)) 1) (inc i)))
                (if (identical? r root)
                  (do (stack-live! sc) true)
                  (let [m (memo-get memo (g r rw/ID))]
                    (cond
                      (= m :org.replikativ.spindel.core/live) (do (stack-live! sc) true)
                      (some? m) (recur)
                      :else (do (push-frame! w sc r) (recur))))))
              (not scanned?)
              (do (aset nx d (- (- i) 1)) (add-scan! w (anth frames d) rets) (recur))
              :else
              (do (apop! frames)
                  (let [l (aget lo d)]
                    (loop [] (when (> (acount rets) l) (apop! rets) (recur))))
                  (recur)))))))))

(defn- live-row?
  "Whether a root reaches `x`, decided with the scratch's memo (shared by a
   `rule-r!` call); the rows of a search that found no root are dead: added
   to `dead` (a volatile holding a sorted map, made on first use) and to
   `todo` (optional)."
  [w ^objects sc dead todo x]
  (let [memo (aget sc 0)
        m (memo-get memo (g x rw/ID))]
    (cond
      (= m :org.replikativ.spindel.core/live) true
      (some? m) false
      :else
      (let [visited (aget sc 3)]
        (aclear! visited)
        (if (search! w sc x)
          (do ;; rows that failed only on a row of the stack are unknown again
            (dotimes [j (acount visited)]
              (let [id (g (anth visited j) rw/ID)]
                (when (= :org.replikativ.spindel.core/busy (memo-get memo id)) (memo-del! memo id))))
            true)
          (do (dotimes [j (acount visited)]
                (let [y (anth visited j)]
                  (memo-put! memo (g y rw/ID) :org.replikativ.spindel.core/dead)
                  (vswap! dead (fnil assoc (sorted-map)) (g y rw/ID) y)
                  (when todo (aadd! todo y))))
              false))))))

(defn- add-successors!
  "Adds the §3.2 successors of row `x` that Rule R may have to act on, or
   that lead to such rows, to `out` (the forward direction of
   `add-retainers!`; sources and resources are leaves)."
  [w x out]
  (let [t (gl x rw/TYPE)
        add! (fn [y] (when-let [y (pk w y)] (aadd! out y)))
        add-all! (fn [l] (when l (dotimes [i (acount l)] (add! (anth l i)))))]
    (cond
      (== t rw/T-COMP)
      (when-not (g x rw/C-IDLE)
        (when-let [r (pk w (g x rw/C-RUN))]
          (when (or (run-alive? r) (== (gl r rw/R-EPOCH) (gl x rw/C-EPOCH))) (aadd! out r)))
        (add-all! (g x rw/C-INS))
        (add-all! (g x rw/C-BASIS))
        (add-all! (g x rw/C-ADOPT))
        (doseq [y (vals (g x rw/C-ADOPT-K))] (add! y))
        (when-let [l (g x rw/C-ADOPT-BASE)]
          (dotimes [i (acount l)] (when-let [e (pk w (anth l i))] (add! (g e rw/E-DEBTOR))))))

      (== t rw/T-RUN)
      (when (run-alive? x)
        (add! (g x rw/R-OF))
        (add! (g x rw/R-ACTV))
        (if-let [sc (g x rw/R-SROW)]
          (add! sc)
          (let [k (pk w (g x rw/R-OF))]
            (when (task? k)
              (let [o (pk w (g k rw/OWNER))]
                (when (and o (== rw/T-SCOPE (gl o rw/TYPE))) (aadd! out o)))))))

      (== t rw/T-ACT)
      (when-let [^objects ms (g x rw/A-MEMBERS)]
        (dotimes [i (alength ms)]
          (let [e (pk w (aget ms i))]
            (when (and e (== rw/EK-WAIT (gl e rw/E-KIND))) (aadd! out e)))))

      (== t rw/T-SCOPE)
      (do (add! (g x rw/S-PARENT))
          (when (pos? (hs/oset-count (g x rw/S-TASKS)))
            (doseq [k (hs/oset-vals (g x rw/S-TASKS))]
              (when-let [k (pk w k)] (add! (g k rw/K-RUN))))))

      (== t rw/T-TASK) (add! (g x rw/K-RUN))
      (== t rw/T-EDGE) (add! (g x rw/E-DEBTOR))
      :else nil)))

(defn- searchable? [x]
  (let [t (gl x rw/TYPE)]
    (or (== t rw/T-COMP) (== t rw/T-TASK) (== t rw/T-RUN) (== t rw/T-SCOPE) (== t rw/T-ACT) (== t rw/T-EDGE))))

(defn- dead-closure!
  "§3.3: everything outside `live` that the dead rows of `dead` lead to: the
   forward successors no root reaches (a backward search with the scratch
   `sc`), transitively, added to `dead`."
  [w ^objects sc dead]
  (let [todo (alist)
        out (alist)]
    (doseq [y (vals @dead)] (aadd! todo y))
    (loop []
      (when (pos? (acount todo))
        (aclear! out)
        (add-successors! w (apop! todo) out)
        (dotimes [i (acount out)]
          (let [y (anth out i)]
            (when (and (searchable? y) (nil? (memo-get (aget sc 0) (g y rw/ID))))
              (live-row? w sc dead todo y))))
        (recur)))))

(defn- act-dead!
  "One §3.3 round on the rows outside `live` (`dead`, by ID): every alive run
   cancelled (step 1.2), then every non-idle computation demoted (step 1.3),
   each newest first, the model's table order. A task cancelled while its
   awaiting computation's run is still parked delivers to it (the edge is
   consumed); one whose awaiting run is cancelled already invalidates it. A
   dead scope no longer holds its parent; it stays dead (nothing live reaches
   it again), so its parent is queued once."
  [w dead]
  (let [ys (vals (rseq dead))]
    (doseq [y ys]
      (when (and (== rw/T-RUN (gl y rw/TYPE)) (run-alive? (pk w y)))
        (let [r (rv w y)]
          (cancel! w r :org.replikativ.spindel.core/cancelled)
          (let [x (pk w (g r rw/R-OF))]
            (when (and (comp? x) (== (gl r rw/R-EPOCH) (gl x rw/C-EPOCH)))
              (comp-run-cancelled! w (rv w x)))))))
    (doseq [y ys]
      (when (comp? y)
        (let [c (pk w y)]
          (when (and c (not (g c rw/C-IDLE)) (not (g c rw/C-DOOMED)))
            (demote! w (rv w y))))))
    (doseq [y ys]
      (when (and (== rw/T-SCOPE (gl y rw/TYPE)) (not (g (pk w y) rw/S-DEAD)))
        (let [sc (rv w y)]
          (s! sc rw/S-DEAD true)
          (purple! w (g sc rw/S-PARENT)))))))

(defn- swap-queue!
  "The queue at `qi`, replaced by its empty spare at `si` (or a new list):
   a round processes the returned list while new entries queue up."
  [w qi si]
  (let [l (g w qi)]
    (s! w qi (or (g w si) (alist)))
    (s! w si nil)
    l))

(defn- spare-queue!
  "`l`, processed, becomes the spare at `si` again (not in a finished world,
   SF2)."
  [w si l]
  (when-not (g w rw/W-FINISHED)
    (aclear! l)
    (s! w si l)))

(defn- root-scope?
  "A scope that is a §3.1 root in `add-retainers!`: the world's root scope,
   or an open explicit scope."
  [w s]
  (or (= (g s rw/ID) (g (g w rw/W-ROOT) rw/ID))
      (and (= :explicit (g s rw/S-KIND)) (g s rw/S-OPEN))))

(defn- task-held-by-root?
  "A sufficient (not necessary) condition for task `k` to reach a §3.1 root
   along retainers `add-retainers!` lists: it is pinned, a savepoint holds
   it, or its alive run is listed by its owner scope (task -> run -> owner
   scope) while that scope is a root."
  [w k]
  (or (pinned? w k)
      (savepoint-held? w k)
      (let [r (pk w (g k rw/K-RUN))]
        (and (run-alive? r)
             (let [o (pk w (g k rw/OWNER))]
               (and o (== rw/T-SCOPE (gl o rw/TYPE))
                    (some? (hs/oset-get (g o rw/S-TASKS) (g k rw/ID)))
                    (root-scope? w o)))))))

(defn- held-by-root?
  "A sufficient (not necessary) condition for a candidate to be live: a
   short path of retainers `add-retainers!` lists reaches a §3.1 root, so its
   backward search would answer live and is skipped. A root scope; a pinned
   computation; a task held by a root (`task-held-by-root?`); a run scope
   whose alive run is its task's current run, the task held by a root."
  [w x]
  (let [t (gl x rw/TYPE)]
    (cond
      (== t rw/T-SCOPE)
      (or (root-scope? w x)
          (let [r (pk w (g x rw/S-RUN))]
            (and (run-alive? r)
                 (let [k (pk w (g r rw/R-OF))]
                   (and (task? k)
                        (= (g r rw/ID) (some-> (pk w (g k rw/K-RUN)) (g rw/ID)))
                        (task-held-by-root? w k))))))
      (== t rw/T-COMP) (pinned? w x)
      (== t rw/T-TASK) (task-held-by-root? w x)
      :else false)))

(defn- cycle-pass!
  "§3.3 for retention cycles (§10.10): searches every candidate of
   W-PURPLE; the sets found dead, and what they lead to outside `live`, are
   one round (`act-dead!`). A candidate a root holds directly
   (`held-by-root?`) is live without a search, and a pass with nothing to
   search allocates nothing: W-PURPLE is swapped with its spare list, the
   memo is made on first use (`memo!`)."
  [w memo!]
  (let [cands (swap-queue! w rw/W-PURPLE rw/W-PURPLE-SPARE)
        dead (volatile! nil)]
    (when (some? (g w rw/W-REG)) (when-let [f (:pass @verify-checks)] (f w)))
    (dotimes [i (acount cands)]
      (let [x (pk w (anth cands i))]
        (when (and x
                   (cond (comp? x) (and (pos? (gl x rw/REFS)) (not (g x rw/C-IDLE)) (not (g x rw/C-DOOMED)))
                         ;; a task at count 0 that a savepoint held is searched too
                         (task? x) (run-alive? (pk w (g x rw/K-RUN)))
                         :else (== rw/T-SCOPE (gl x rw/TYPE)))
                   (not (held-by-root? w x)))
          (let [^objects sc (memo!)]
            (when (nil? (memo-get (aget sc 0) (g x rw/ID)))
              (live-row? w sc (or @dead (vreset! dead (volatile! nil))) nil x))))))
    (spare-queue! w rw/W-PURPLE-SPARE cands)
    (when-let [d @dead]
      (when (seq @d)
        (dead-closure! w (memo!) d)
        (act-dead! w @d)))))

(defn- forget-live!
  "After a round: its demotions cancelled tasks that roots held (step 1.3),
   so `live` may have shrunk; the rows found dead stay dead. The round's
   entries live in their own map, cleared."
  [^objects memo]
  (when memo (hs/mclear! (aget memo 1))))

(defn- rq-seed?
  "A row at retention count 0 that Rule R acts on (§3.3): a non-idle
   computation, or a running task of a computation's."
  [w x]
  (and (zero? (gl x rw/REFS))
       (cond (comp? x) (and (not (g x rw/C-IDLE)) (not (g x rw/C-DOOMED)))
             (task? x) (and (not (g x rw/K-DONE))
                            (run-alive? (pk w (g x rw/K-RUN)))
                            (some-> (pk w (g x rw/OWNER)) comp?)
                            ;; roots 5 and 6 are not counted in REFS
                            (not (savepoint-held? w x)))
             :else false)))

(defn- rule-r-rounds!
  "The rounds of `rule-r!` (see there). The search scratch is taken on first
   use and given back at the end."
  [w]
  (let [scv (volatile! nil)
        memo! #(or @scv (vreset! scv (scratch-take! w)))]
    (try
      (loop []
        (cond
          (pos? (acount (g w rw/W-RQ)))
          (let [xs (swap-queue! w rw/W-RQ rw/W-RQ-SPARE)
                dead (volatile! nil)]
            (dotimes [i (acount xs)]
              (let [x (pk w (anth xs i))]
                (when (and x (rq-seed? w x))
                  (let [^objects sc (memo!)]
                    (memo-put! (aget sc 0) (g x rw/ID) :org.replikativ.spindel.core/dead)
                    (vswap! dead (fnil assoc (sorted-map)) (g x rw/ID) x)))))
            (when @dead
              (dead-closure! w (memo!) dead)
              (act-dead! w @dead)
              (when-let [^objects sc @scv] (forget-live! (aget sc 0))))
            ;; what counts alone decide: unregistering, tombstones (rows queued
            ;; again by the round come next)
            (loop [i (dec (acount xs))]
              (when-not (neg? i)
                (rq-step! w (anth xs i))
                (recur (dec i))))
            (spare-queue! w rw/W-RQ-SPARE xs)
            (recur))
          (pos? (acount (g w rw/W-PURPLE)))
          (do (cycle-pass! w memo!)
              (when-let [^objects sc @scv] (forget-live! (aget sc 0)))
              (recur))
          :else nil))
      (finally (when-let [sc @scv] (scratch-give! sc))))))

(defn- rule-r!
  "§3.3: rows whose retention count reached 0 (W-RQ), then the rows that may
   have lost their last root path (W-PURPLE), to a fixpoint. Each queued
   batch is one round: the rows to act on, with what they lead to outside
   `live`, all runs cancelled before any computation is demoted. One search
   memo serves the call: a row found dead stays dead, while a row found
   live is searched again after each round, whose demotions may cancel
   tasks that roots held (step 1.3)."
  [w]
  ;; most commits queue nothing: no allocation then
  (when (or (pos? (acount (g w rw/W-RQ))) (pos? (acount (g w rw/W-PURPLE))))
    (rule-r-rounds! w)))

;; ---------------------------------------------------------------------------
;; Drain

(defn- resume-act! [w a]
  (let [r (rv w (g a rw/A-RUN))
        k (g a rw/A-R) ek (g a rw/A-E)]
    (cond
      ;; the resumed run gets its slice: a scheduling choice (D0)
      (and (== rw/ACT-ACTIVE (gl r rw/R-ACT)) (run-current? w r))
      (do (s! r rw/R-SLICE true)
          (commit! w [:schedule (g r rw/ID)])
          (slice! r #(continue! (g a rw/A-RESULT) k ek)))
      ;; cancelled between its resumption and its slice, with open finally
      ;; regions: it unwinds through the error continuation (T14)
      (and (== rw/ACT-DONE (gl r rw/R-ACT)) (pos? (fins r)) (not (g r rw/R-SLICE)))
      (do (s! r rw/R-SLICE true)
          (commit! w [:finalize (g r rw/ID)])
          (slice! r #(ek (cancelled-ex :org.replikativ.spindel.core/cancelled))))
      :else (retire-check! w r))))

(defn- start! [w r]
  (when (== rw/ACT-ACTIVE (gl r rw/R-ACT))
    (let [k (rv w (g r rw/R-OF))]
      (s! r rw/R-SLICE true)
      (commit! w [:schedule (g r rw/ID)])
      ;; a task's body runs once: the row lets go of it (and its captures,
      ;; e.g. a sequence head the body walks past)
      (let [body (g k rw/K-BODY)]
        (s! k rw/K-BODY nil)
        (slice! r #(body ok-k err-k))))))

(defn- pop-first! [w l]
  (let [x (rv w (anth l 0))]
    (hs/remove-first! l)
    x))

(declare drain-inherited-wait!)

(defn- queued-slice? [w]
  (or (pos? (acount (g w rw/W-START)))
      (pos? (acount (g w rw/W-RESUME)))
      (pos? (acount (g w rw/W-READY)))
      (pos? (acount (g w rw/W-CLEANUP)))))

(defn- internal-pending? [w]
  (or (g w rw/W-INHERITED-WAITS) (queued-slice? w)))

(defn- next-lane
  "H2: rotate nonempty internal queues. An inherited wait is part of a
   finite prefix fixed at the cut. It precedes ordinary slices."
  [w]
  (if (g w rw/W-INHERITED-WAITS)
    :inherited
    (loop [lane (or (g w rw/W-NEXT-LANE) :cleanup) left 4]
      (when (pos? left)
        (case lane
          :cleanup (if (pos? (acount (g w rw/W-CLEANUP))) lane (recur :start (dec left)))
          :start (if (pos? (acount (g w rw/W-START))) lane (recur :resume (dec left)))
          :resume (if (pos? (acount (g w rw/W-RESUME))) lane (recur :ready (dec left)))
          :ready (if (pos? (acount (g w rw/W-READY))) lane (recur :cleanup (dec left))))))))

(defn- start-next! [w]
  (s! w rw/W-NEXT-LANE :resume)
  (start! w (pop-first! w (g w rw/W-START))))

(defn- drain-step! [w lane]
  (case lane
    :inherited (drain-inherited-wait! w)
    :cleanup
    (let [[r0 ek ex] (pop-first! w (g w rw/W-CLEANUP))
          r (rv w r0)]                     ; an entry a fork inherited names a basis row
      (s! w rw/W-NEXT-LANE :start)
      (if (nil? ek)
        ;; T15 for a resource that joined at its cancel (Z#55): [z]
        (resource-ack! w r)
        (do (s! r rw/R-SLICE true)
            (commit! w [:finalize (g r rw/ID)])
            (slice! r #(ek ex)))))
    :start (start-next! w)
    :resume (do (s! w rw/W-NEXT-LANE :ready)
                (resume-act! w (pop-first! w (g w rw/W-RESUME))))
    :ready
    (let [c (pop-first! w (g w rw/W-READY))]
      (s! w rw/W-NEXT-LANE :cleanup)
      (s! c rw/C-QUEUED false)
      (when (and (hot? c) (needs-run? w c) (eligible? w c))
        (dispatch! w c))))
  (rule-r! w))

(defn- isolated!
  "Runs `(f)` for another caller on the processing thread: a throw is that
   caller's, reported here, never raised into the thread that drives the
   turn (an unrelated host operation, or the drainer)."
  [what f]
  (try (f)
       (catch #?(:clj Throwable :cljs :default) t (report! what t))))

(defn- run-callbacks!
  "Host callbacks run between items, on the processing thread (H3), each
   isolated. H2: each callback is a unit of the turn, so at most the
   remaining budget `n` of the queued ones run, oldest first, and the time
   slice (`slice` ticks from `t0`, none when 0) is checked between them as
   between other units. The rest stay queued ahead of later ones: a batch
   is split at a callback boundary, and the next turn's items and slices
   may run before its rest. Returns how many ran, nil for none."
  [w ^long n ^long slice ^long t0]
  (let [cbs (g w rw/W-CALLBACKS)
        k (min n (acount cbs))]
    (cond
      (== k 1)
      ;; one unit: the oldest callback, without copying a batch
      (let [[cb result observe-id] (hs/remove-first! cbs)
            [v err?] (if observe-id
                       (let [pending (g w rw/W-OBS-DELIVERIES)]
                         (s! w rw/W-OBS-DELIVERIES (dissoc pending observe-id))
                         (get pending observe-id))
                       result)]
        (isolated! "host callback" #(cb v err?))
        1)
      (pos? k)
      (let [batch (hs/take-first! cbs k)]
        (loop [i 0]
          (if (and (< i k)
                   (or (zero? i) (not (and (pos? slice) (>= (- (hs/now) t0) slice)))))
            (let [[cb result observe-id] (anth batch i)
                  [v err?] (if observe-id
                             (let [pending (g w rw/W-OBS-DELIVERIES)]
                               ;; Clear before invoking user code: a reentrant write queues again.
                               (s! w rw/W-OBS-DELIVERIES (dissoc pending observe-id))
                               (get pending observe-id))
                             result)]
              (isolated! "host callback" #(cb v err?))
              (recur (inc i)))
            (do (when (< i k) (hs/put-first! cbs batch i))
                i))))
      :else nil)))

(defn- ingress #?(:clj {:inline (fn [w] `(g ~w rw/W-INGRESS))}) [w] (g w rw/W-INGRESS))

(declare activate-dormant! normalize! retire-local!)

(defn- inherited-rule-r!
  "§8.1 F6: a derived world's first gate entry collects what it inherited
   outside `live` (the parent's savepoints are not its roots, §10.10 T-c)
   before its first item, normalization or dormant activation: the model
   normalizes the world at derivation. After T28, whose commit runs Rule R
   itself."
  [w]
  (when (g w rw/W-RETIRE) (retire-local! w))
  (when-let [pq (g w rw/W-PURPLE)] (when (pos? (acount pq)) (rule-r! w))))

(defn- first-entry!
  "Z#77: before anything else at a fork's first gate entry, the fork-local
   runs it inherited are retired (T28, F6), and what it inherited outside
   `live` is collected (`inherited-rule-r!`). Between items both queues
   are empty. Also in an unborn instance (E4): a router obligation they
   raise there is owed (`router-transition!`)."
  #?(:clj {:inline (fn [w] `(let [w# ~w]
                              (when (or (g w# rw/W-RETIRE) (some-> (g w# rw/W-PURPLE) acount pos?))
                                (inherited-rule-r! w#))))})
  [w]
  (when (or (g w rw/W-RETIRE) (some-> (g w rw/W-PURPLE) acount pos?))
    (inherited-rule-r! w)))

;; One queue position per world, never a claim on a row or continuation.
(defonce ^:private service-marker #?(:clj (Object.) :cljs (js-obj)))

(defn- run-turn-from!
  "H2: processes ingress items and internal work up to the budget, or until
   the time slice has passed (checked between units, after the first).
   Returns true when work remains. A turn that continues after units its
   caller already paid (`turn-after-item!`) starts with `n0` units left,
   `delivered0` (a callback ran) and the turn's start `t00`; nil for a fresh
   turn."
  [w n0 delivered0 t00]
  (s! w rw/W-DRAINING true)
  (first-entry! w)
  (let [unborn? (g w rw/W-UNBORN)
        budget (gl w rw/W-BUDGET)
        slice #?(:clj (gl w rw/W-SLICE) :cljs (g w rw/W-SLICE))
        t0 (cond t00 t00 (pos? slice) (hs/now) :else 0)]
    ;; E4: an unborn instance commits host items only: its inherited work and
    ;; dormant resources wait for activate!
    (when (and (not unborn?) (or (g w rw/W-DORMANT) (g w rw/W-DISCHARGE))) (activate-dormant! w))
    (when (and (not unborn?) (g w rw/W-NORMALIZE)) (normalize! w))
    (try
      (loop [n (if n0 (long n0) budget) unborn? unborn? delivered? delivered0]
        (if (or (zero? n)
                (and (pos? slice) (< n budget) (>= (- (hs/now) t0) slice)))
          (do (s! w rw/W-CALLBACK-DUE
                  (and (not delivered?) (pos? (acount (g w rw/W-CALLBACKS)))))
              true)
          (if (and (or (g w rw/W-CALLBACK-DUE) (and (= n 1) (< n budget)))
                   (pos? (acount (g w rw/W-CALLBACKS))))
            ;; Reserve the final unit for delivery. If the clock or a one-unit
            ;; budget cut the last turn short, pay that unit on entry instead.
            (do (s! w rw/W-CALLBACK-DUE false)
                (run-callbacks! w 1 slice t0)
                (recur (dec n) unborn? true))
            (let [q (ingress w)
                  item (hs/mpsc-poll! q)
                  reserved? (identical? service-marker item)]
              (if (and item (not reserved?))
                (do
                  ;; Reserve behind the finite prefix *before* the item can
                  ;; post a successor. A racing arrival either joins that
                  ;; prefix or queues behind the reservation.
                  (when (and (not unborn?) (not (g w rw/W-SERVICE)) (internal-pending? w))
                    (hs/mpsc-add! q service-marker)
                    (s! w rw/W-SERVICE true))
                  (isolated! "host item" item)
                  (recur (dec n) (and unborn? (g w rw/W-UNBORN)) delivered?))
                (let [lane (when-not unborn? (next-lane w))]
                  (when reserved? (s! w rw/W-SERVICE false))
                  (if (or lane reserved?)
                    (do (when lane (drain-step! w lane))
                        (recur (dec n) unborn? delivered?))
                    (if-let [k (run-callbacks! w n slice t0)]
                      (recur (- n (long k)) unborn? true)
                      false))))))))
      (finally (finish-metadata! w) (maybe-finish-token! w) (s! w rw/W-DRAINING false)))))

(defn- run-turn! [w] (run-turn-from! w nil false nil))

(defn- quiet-after-item?
  "H2, at an item boundary: the next unit of a turn could only be a host
   callback. No ingress is queued, no internal work (cleanup, start, resume,
   dispatch, inherited wait) is pending, no first-turn activation (T28,
   dormant resources, normalization) is due, and no callback delivery is owed
   by a turn that was cut short (W-CALLBACK-DUE)."
  [w]
  (and (not (g w rw/W-CALLBACK-DUE))
       (not (g w rw/W-UNBORN))
       (not (queued-slice? w))
       (nil? (g w rw/W-INHERITED-WAITS))
       (nil? (g w rw/W-DORMANT))
       (nil? (g w rw/W-DISCHARGE))
       (nil? (g w rw/W-NORMALIZE))
       (nil? (g w rw/W-RETIRE))
       (hs/mpsc-empty? (ingress w))))

(defn- start-next?
  "H2 at an item boundary: the next unit of a turn is the first slice of the
   run at the head of W-START. Use the same rotation as run-turn-from!."
  [w]
  (and (pos? (acount (g w rw/W-START)))
       (not (g w rw/W-CALLBACK-DUE))
       (= :start (next-lane w))
       (not (g w rw/W-UNBORN))
       (nil? (g w rw/W-DORMANT))
       (nil? (g w rw/W-DISCHARGE))
       (nil? (g w rw/W-NORMALIZE))
       (nil? (g w rw/W-RETIRE))
       (hs/mpsc-empty? (ingress w))))

(declare turn-after-item!)

(defn- end-turn!
  "run-turn!'s exits outside its loop: the turn ends (its finally), with a
   callback delivery owed when the time slice cut it short (`due?`)."
  [w due?]
  (when due? (s! w rw/W-CALLBACK-DUE (pos? (acount (g w rw/W-CALLBACKS)))))
  (finish-metadata! w)
  (maybe-finish-token! w)
  (boolean due?))

(defn- turn-after-item!
  "H2 after an item this thread processed inline (the ingress fast path): the
   turn run-turn! would run, without its unit loop for the common small
   turns. While the next unit is the start of the run at the head of W-START
   (T1, `start-next?`), it runs as drain-step! would run it. When nothing but
   callbacks is left, the next unit is the delivery of the queued callbacks
   (one batch under the gate, as run-turn!'s iteration delivers it), and the
   turn ends unless they queued more work. Anything else continues in the
   ordinary loop with the units left. `n` units are left, `delivered?` once a
   callback ran, `t0` the turn's start when it has a time slice."
  ([w]
   ;; as run-turn!'s prologue: a fork's first entry retires its fork-local
   ;; runs (T28); ingress-body's fast path did so before the item already
   (first-entry! w)
   (let [slice #?(:clj (gl w rw/W-SLICE) :cljs (g w rw/W-SLICE))]
     (turn-after-item! w (gl w rw/W-BUDGET) false (if (pos? slice) (hs/now) 0))))
  ([w n delivered? t0]
   (let [n (long n)
         budget (gl w rw/W-BUDGET)
         slice #?(:clj (gl w rw/W-SLICE) :cljs (g w rw/W-SLICE))]
     (cond
       ;; the last unit is reserved for delivery, and the clock ends a turn
       ;; between units: both are run-turn!'s
       (<= n 1) (run-turn-from! w n delivered? t0)
       (and (pos? slice) (< n budget) (>= (- (hs/now) #?(:clj (long t0) :cljs t0)) slice)) (end-turn! w (not delivered?))
       (start-next? w)
       (do (s! w rw/W-DRAINING true)
           (try (start-next! w)
                (rule-r! w)
                (catch #?(:clj Throwable :cljs :default) t
                  ;; the turn ends here, as run-turn-from!'s finally ends it
                  (finish-metadata! w) (maybe-finish-token! w)
                  (throw t))
                (finally (s! w rw/W-DRAINING false)))
           (recur w (dec n) delivered? t0))
       (quiet-after-item? w)
       (if (zero? (acount (g w rw/W-CALLBACKS)))
         (end-turn! w false)
         (let [_ (s! w rw/W-DRAINING true)
               ran (try (run-callbacks! w n slice t0)
                        (catch #?(:clj Throwable :cljs :default) t
                          ;; callbacks are isolated; an engine failure ends the
                          ;; turn as run-turn-from!'s finally ends it
                          (finish-metadata! w) (maybe-finish-token! w)
                          (throw t))
                        (finally (s! w rw/W-DRAINING false)))]
           (if (and (zero? (acount (g w rw/W-CALLBACKS))) (quiet-after-item? w))
             (end-turn! w false)
             (run-turn-from! w (- n (long ran)) true t0))))
       ;; run-turn-from! re-runs run-turn!'s prologue mid-turn: first-entry!
       ;; finds W-RETIRE nil (above), and the dormant/normalize activations
       ;; find nothing to do unless they were due, in which case the turn
       ;; had not started a unit yet (start-next? and quiet-after-item? both
       ;; refuse a world with dormant resources, discharges or normalization
       ;; due, so no unit ran before this call)
       :else (run-turn-from! w n delivered? t0)))))

(declare handoff! activate-dormant!)

(defn- take-after!
  "Under the gate: the child worlds released during this turn (E3)."
  [w]
  (let [l (g w rw/W-AFTER)]
    (when (pos? (acount l))
      (let [cs (acopy l)] (aclear! l) cs))))

(declare holding-gate?)

(defn- run-after!
  "After the gate is released, two lanes. First the engine's work, in order:
   the handoffs of worlds (released children, cross-world sends, deferred
   finish retries) and the `EngineAfter` entries (two-world items queued
   again after a nested entry, a closed world's terminal publication and
   owner acknowledgement, deliveries to engine host waits). Then the
   after-gate actions, in order: user callbacks (completion and join
   callbacks, close observers) and operation starts that run user code
   (offload and await-op starts, cancel hooks, cleanup registration). An
   action may block this thread (park, or wait for something engine work
   delivers), so no engine work waits behind one; engine work never runs
   a turn or user code on this thread. Each entry is isolated."
  [cs]
  (when cs
    (if (holding-gate?)
      ;; still under an enclosing world's gate (a nested entry): everything,
      ;; also the handoff of a world (which can run its turn on this
      ;; thread), waits for that gate to be left too, lanes in order
      (let [l (g (processing-world*) rw/W-AFTER)]
        (dotimes [i (acount cs)] (aadd! l (anth cs i))))
      (do (dotimes [i (acount cs)]
            (let [x (anth cs i)]
              (cond (fn? x) nil
                    (instance? EngineAfter x) (isolated! "after-gate requeue" (.-f ^EngineAfter x))
                    ;; a failed handoff skips none of the others
                    :else (isolated! "handoff" #(handoff! x)))))
          (dotimes [i (acount cs)]
            (let [x (anth cs i)]
              (when (fn? x)
                (try (dispatching x)
                     (catch #?(:clj Throwable :cljs :default) t (report! "after-gate action" t))))))))))

(defn- unlock-gate!
  "Every release of `w`'s gate `lk` goes through here (E3, H2), except the
   second gate of a two-world item (`release-second-gate!`, the same batch
   rule). Under the gate the after-gate batch is taken; the gate is released
   and, with `prev`, the entry left (`leave-world!`). Then `w` is handed off
   and the batch runs (`run-after!`), also when the handoff throws: on this
   thread, or passed on to the innermost gate this thread still holds."
  ([w lk] (unlock-gate! w lk false nil))
  ([w lk prev] (unlock-gate! w lk true prev))
  ([w lk entered? prev]
   (let [cs (take-after! w)]
     (hs/unlock! lk)
     (when entered? (leave-world! prev))
     (try (handoff! w) (finally (run-after! cs))))))

;; §2.4: private sentinel tags. A result is [ok-tag v] or [threw-tag t], so a
;; nil or false value, and a thrown nil or false, survive every result path;
;; `call-open` marks a call still waiting for its own item (identity, never
;; a keyword: a CLJS keyword need not be identical? to itself).
(def ^:private ok-tag (object-array 0))
(def ^:private threw-tag (object-array 0))
(def ^:private call-open (object-array 0))

(defn- tagged-result
  "The value of tagged result `r`, its throw rethrown."
  [r]
  (if (identical? threw-tag (nth r 0)) (throw (nth r 1)) (nth r 1)))

(defn- own-item
  "H2 (Z#78): the caller's queued item `f`. Run on the calling thread while
   that call is open (`st` is `call-open`), its value or throw is recorded
   for `own-result!`; run by another thread, or after the call returned, it
   throws as any queued item (reported by the processing thread)."
  [f st]
  (let [#?@(:clj [caller (Thread/currentThread)])]
    (fn []
      (if (and (identical? call-open @st) #?(:clj (identical? caller (Thread/currentThread)) :cljs true))
        (try (let [v (f)] (vreset! st [ok-tag v]) v)
             (catch #?(:clj Throwable :cljs :default) t (vreset! st [threw-tag t]) nil))
        (f)))))

(defn- own-result!
  "Closes the call's record: the value of the caller's own item when it ran
   within the call, its throw rethrown; nil otherwise."
  [st]
  (let [o @st]
    (vreset! st nil)
    (when (vector? o) (tagged-result o))))

(defn- process-held!
  "H2 for the holder of `w`'s gate `lk`: a bounded turn, then the gate is
   released and the world handed off."
  [w lk]
  (let [prev (enter-world! w)]
    ;; also on a throw: a drainer that lost the gate relies on the handoff,
    ;; scheduled before after-gate work, which may block this thread (an
    ;; offload or op start on a direct executor)
    (try (run-turn! w)
         (finally (unlock-gate! w lk prev)))))

(defn- process!
  "H2: try the gate; the winner runs a bounded turn, then hands off. The
   loser returns at once: the holder hands off after releasing the gate, and
   sees the loser's item (both are sequentially consistent accesses)."
  [w]
  (let [lk (g w rw/W-LOCK)]
    (when (hs/try-lock! lk)
      (process-held! w lk))))

(defn- work-pending? [w]
  (or (not (hs/mpsc-empty? (ingress w)))
      (pos? (acount (g w rw/W-CALLBACKS)))
      (and (not (g w rw/W-UNBORN))          ; E4: an unborn instance's work waits
           (internal-pending? w))))

(defn- inline-in-turn? [w]
  ;; Give queued host commands and pending close requests a publication boundary.
  (and (hs/mpsc-empty? (ingress w))
       (not (with-close-lock w #(g w rw/W-CLOSE)))))

(defn- drain-due?
  "Work for a drainer: queued work, or a deferred T21 finish whose
   reservations all left. Read after the gate's state: the gate-owned work
   lists (plain) as of the last release of the gate; a holder that releases
   it later reads the drainer slot after its release and hands off itself."
  [w]
  (hs/sync-gate! (g w rw/W-LOCK))
  (or (work-pending? w) (hs/submit-retry-due? (g w rw/W-SUBMITTING))))

(defn- complete-acq?
  "W-COMPLETE read with acquire semantics, for the drainer decisions
   (`complete-host-joins!` stores it with release)."
  [w]
  (hs/get-acquire w rw/W-COMPLETE))

(defn- take-drainer!
  "Claims drainer `d`, an atomic reference holding world `w` until it is
   claimed, once: by its start or by a retraction. Either clears the
   reference, so a runnable an executor never runs no longer reaches `w`."
  [d w]
  (hs/aref-cas! d w nil))

(declare handoff!)

(defn- retract-drainer!
  "H2: a completed world with nothing due takes back a drainer scheduled for
   it that has not started, so an executor that no longer runs it (manual,
   stopped) does not keep the world, and frees the slot. With the slot empty
   it is written all the same (nil to nil): a producer that installs a
   drainer after this reads the completion after its own write of the slot
   (`handoff!`). After a retraction, whatever became due meanwhile (queued
   work, a deferred finish whose last reservation left) is handed off again."
  [w]
  (let [sched (g w rw/W-SCHEDULED)]
    (when-not (hs/aref-cas! sched nil nil)
      (when-let [d (hs/aref-get sched)]
        (when (take-drainer! d w)
          (hs/aref-cas! sched d nil)
          (when (drain-due? w) (handoff! w)))))))

(defn- drainer
  "The drain of drainer `d` in slot `sched`, built in its own function: it
   reaches the world only through `d` (a JS closure shares its enclosing
   function's context)."
  [sched d]
  (fn [] (when-let [w (hs/aref-get d)]
           (when (take-drainer! d w)
             (hs/aref-cas! sched d nil)
             (process! w)))))

#?(:clj
   (defn- off-submitter
     "`drain`, unless started on the submitting thread inside `execute`:
      `on` is that thread until `execute` returns, then nil, or :org.replikativ.spindel.core/inline once
      the drainer started on its stack."
     [^java.util.concurrent.atomic.AtomicReference on drain]
     (fn []
       (let [t (Thread/currentThread)]
         (when-not (and (identical? t (.get on)) (.compareAndSet on t :org.replikativ.spindel.core/inline))
           (drain))))))

(defn- handoff!
  "H2: after releasing the gate, queued work is never stranded: schedule the
   world's drainer when work remains and none is scheduled. The scheduling
   claim belongs to this submission until its runnable starts, once: an
   executor that refuses the runnable (or runs it and then throws) makes it
   run on a fresh thread (hs/execute-surely!), and a second start finds the
   claim taken, so it never clears a later submission's claim. A completed
   world with nothing due takes back a drainer that has not started
   (`retract-drainer!`), also one installed by a producer that saw work the
   world's completing turn then drained: that producer reads the completion
   after installing and takes its own drainer back before submitting it.

   The world's executor runs every submission asynchronously, never on the
   submitting thread's stack (H2). JVM: a drainer started on the submitting
   thread inside `execute` does not drain there (the caller may still owe
   after-gate work its drain would wait behind); it runs on a fresh thread,
   and this submission throws `:org.replikativ.spindel.core/invalid :executor`."
  [w]
  (let [sched (g w rw/W-SCHEDULED)]
    (if (drain-due? w)
      (when (nil? (hs/aref-get sched))
        (let [d (hs/aref w)]
          (when (hs/aref-cas! sched nil d)
            (if (and (complete-acq? w) (not (drain-due? w)))
              (retract-drainer! w)
              (let [drain (drainer sched d)
                    #?@(:clj [on (java.util.concurrent.atomic.AtomicReference. (Thread/currentThread))])
                    run #?(:clj (off-submitter on drain) :cljs drain)]
                (try
                  (hs/execute-surely! (g w rw/W-EXEC) run)
                  (catch #?(:clj Throwable :cljs :default) t
                    ;; no thread could be started: give back a claim still ours
                    (when (take-drainer! d w) (hs/aref-cas! sched d nil))
                    (throw t)))
                #?(:clj (when-not (.compareAndSet on (Thread/currentThread) nil)
                          (hs/fresh-thread! drain)
                          (throw (invalid-ex :executor "the world's executor ran a drainer on the submitting thread: a world executor must run its submissions asynchronously (H2)")))))))))
      (when (complete-acq? w) (retract-drainer! w)))))

(defn- shut-ex
  "The refusal of a host admission to `w`, whose admission is shut
   (`W-SHUT`): a savepoint basis is frozen (S1), an unpublished fork-effect
   child is released (§8.1 F7)."
  [w]
  (if (= :frozen (g w rw/W-SHUT)) (frozen-ex) (released-ex)))

(defn- refuse-frozen!
  "S1: a savepoint basis is never changed or released, only forked (S3, S8);
   S9 ends it by dropping the publication's reference. Public operations on a
   world that are not ingress admissions (its handler table, its release)
   check this first, also from inside another world's gate."
  [w]
  (when (= :frozen (g w rw/W-SHUT)) (throw (shut-ex w))))

(defn- host-sealed?
  "C2 (§9, model F1): `w` is sealed and the operation is the host's, not an
   effect of a run of `w` (bodies and propagation continue after a seal)."
  [w]
  (and (hs/flag? (g w rw/W-SEALED)) (not (and (identical? w (processing-world*)) (processing-run*)))))

(def ^:private expected-kind
  {:write #{:signal :cell} :swap #{:signal :cell} :swap-deltas #{:signal :cell} :swap-changed! #{:signal :cell}
   :swap-await #{:signal :cell}
   :deliver :deferred :post :mailbox :offer #{:mailbox :stream} :release :semaphore
   :take #{:mailbox :semaphore} :pin #{:computation :task :source}
   :cancel-task :task :fork-local? :task :join :task :detach :task :rerun :computation
   :permits :semaphore :position :stream :append :stream :close #{:stream :mailbox} :close-stream :stream
   :ready? :link :position-id :link :unsubscribe :link :subscribe :stream})

(defn- reply-ex []
  (invalid-ex :reply "deliver!: a router's reply is settled only by its router" {:op :deliver}))

(defn- require-row-kind [op x]
  (when (and x (= :deliver op) (source? x) (g x rw/X-REPLY)) (throw (reply-ex)))
  (when-not (and x (kind-ok? x op))
    (throw (wrong-kind (if (= :close-stream op) :close op) (expected-kind op)
                       (cond (nil? x) :unbound (task? x) :task (comp? x) :computation
                             (source? x) (rw/kind-names (gl x rw/X-KIND))
                             :else (g x rw/TYPE)))))
  x)

(defn- admit-kind!
  "API misuse is refused to the caller at once when the handle's row is
   known (it is bound; kinds never change). An unbound handle (its creating
   item still queued) is checked in the item."
  [h op]
  (let [public-op (if (= :close-stream op) :close op)]
    (when-not (instance? Handle h) (throw (wrong-kind public-op (expected-kind op) (input-kind h))))
    (admit-family! public-op h)
    (check-unreleased! h)
    (when-let [x (aget ^objects (.-cell ^Handle h) 0)] (require-row-kind op x))))

(defn- host-released?
  "C1 Q5/Q8 (model root-shut/host-shut): `w` was released and the operation
   is the host's. Host items are refused at admission after T21; one
   admitted before it but processed after it is refused in its item, except
   a run's own slice (Z#40: a finalizer may still write, deliver, post,
   release and close)."
  [w]
  (and (g w rw/W-RELEASED) (not (and (identical? w (processing-world*)) (processing-run*)))))

(defn- host-shut?
  "A host source change refused in its item: sealed (C2) or released."
  [w]
  (or (host-sealed? w) (host-released? w)))

(defn- shut-reason
  "§4.4 check 1, world shut: :released after T21, :sealed after C2 (a
   host change; bodies continue after a seal). With `cleanup?` a run's own
   slice keeps the cleanup exception after T21 (Z#40)."
  [w cleanup?]
  (cond (if cleanup? (host-released? w) (g w rw/W-RELEASED)) :released
        (host-sealed? w) :sealed))

(defn- admit-change!
  "C2: a host source change or admission is refused at once in a sealed
   world. An item admitted before the seal but processed after it is
   refused in the item (no state change; a refused log entry)."
  [w]
  (when (host-sealed? w) (throw (sealed-ex))))

(defn- admitting
  "C2 (model: the seal check atomic with the enqueue): `(f)` enqueues (or
   runs) a host start of `w` after its seal check. The start counts as in
   flight from before the check until after the enqueue, and §9 quiescence
   waits for none in flight: a start that passed the check before a seal
   is visible to `merge!` (counted, queued, or running), and one after it
   sees the seal (both sides sequentially consistent)."
  [w f]
  (let [k (g w rw/W-ADMITTING)]
    (hs/kids-add! k 1)
    (try (admit-change! w) (f)
         (finally (hs/kids-add! k -1)))))

(defn- withdraw!
  "`(f)`, a withdrawal (unobserve, unawait): in a released world there is
   nothing left to withdraw (T21), so its refusal is not an error."
  [f]
  (try (f)
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
         (when-not (hs/condition? e :released) (throw e)))))

#?(:clj
   (defn- inline-turns?
     "D (H2): whether a host operation on this thread may run a turn inline.
      False on a thread inside `without-inline-turns` that holds no gate; a
      thread processing a world ignores the setting (H1, H4, B7)."
     []
     (let [c (ctx)]
       (or (nil? (aget c 3))
           (when-let [w (aget c 0)] (hs/held? (g w rw/W-LOCK)))))))

#?(:clj
   (defn ^:no-doc without-inline-turns
     "D (H2): calls `(f)` with this JVM thread running no inline turns. A host
      operation it issues while holding no gate is enqueued and handed to the
      world's drainer, as on a world created with `:inline? false`, and
      returns what it returns there without waiting for the item (which may
      commit before or after the return): a bare host item nothing (its
      throw is reported by the processing thread), commands their usual
      value, creations unbound handles, `value-async`/`observe!`/
      `release-world!` their fns; `host-call!` clients wait for the reply,
      and an interrupt ends that wait while the item still runs later. An
      item admitted before a release commits is handled by its operation
      when it runs (spec H2). Dispatch isolation needs an executor that runs
      handoffs asynchronously. A thread inside a gate (a slice, an item or a
      callback) ignores the setting. Nests; the setting is the thread's, not a
      dynamic binding, so it never reaches a slice (B10)."
     [f]
     (let [c (ctx) prev (aget c 3)]
       (aset c 3 true)
       (try (f) (finally (aset c 3 prev))))))

#?(:clj
   (defmacro ^:no-doc no-inline
     "D (H2): runs `body` with this JVM thread running no inline turns; see
      `without-inline-turns`."
     [& body]
     `(without-inline-turns (fn [] ~@body))))

(defn- admit-world! [w]
  (when (or (g w rw/W-RELEASED) (g w rw/W-SHUT))
    (when-not (and (identical? w (processing-world*)) (processing-run*))
      (throw (if (g w rw/W-RELEASED) (released-ex) (shut-ex w))))))

#?(:clj
   (defn- poke!
     "A turn of `w` is due although nothing may be queued (a deferred finish
      whose last reservation left; the retry stays due in the word, which
      `handoff!` counts as work): handed off as an admitted item is
      (`dispatch-after!`'s route), after the gate this thread holds, if any;
      never while it holds `w`'s own gate (its holder hands off after it)."
     [w]
     (cond (hs/held? (g w rw/W-LOCK)) nil
           (holding-gate?) (aadd! (g (processing-world*) rw/W-AFTER) w)
           :else (handoff! w))))

#?(:clj
   (defn- unreserve!
     "Ends a submission's finish reservation (`reserve!`), scheduling the
      deferred finish's turn when it was the last."
     [w]
     (when (hs/submit-leave! (g w rw/W-SUBMITTING)) (poke! w))))

#?(:clj
   (defn- reserve!
     "T21 (H2): a host submission of `w` from a thread that does not hold its
      gate is visible to the finisher from before its release check until it
      is queued or holds the gate (`unreserve!`), so an admitted item always
      runs before the world finishes and decides under the ordinary T21 rules
      (refused with its journal entry, its reply delivered). Admission
      refused: nothing stays reserved. A world that finished meanwhile
      refuses as released."
     [w]
     ;; refused without touching the count once T21 was published
     (when-not (hs/submit-enter! (g w rw/W-SUBMITTING)) (throw (released-ex)))
     (try (admit-world! w)
          (catch Throwable t (unreserve! w) (throw t)))))

#?(:clj
   (defmacro ^:no-doc ingress-body
     "The body of host!/internal!: `admit?` is a literal, so the release
      check folds away for internal items. On the JVM a thread inside
      `without-inline-turns` that holds no gate takes the non-inline branch
      (D, H2), and an admitted submission from a thread that does not hold
      the gate holds a finish reservation until it is queued or holds the
      gate (`reserve!`)."
     [w f admit?]
     (let [w' (gensym "w") f' (gensym "f") lk (gensym "lk") prev (gensym "prev")
           v (gensym "v") l (gensym "l") cs (gensym "cs") r (gensym "r")
           cljs? (rw/cljs? &env)
           inline (if cljs?
                    `(g ~w' rw/W-INLINE)
                    `(and (g ~w' rw/W-INLINE) (inline-turns?)))
           ;; JS: a submission runs to its enqueue uninterrupted
           leave (if cljs? nil `(when ~r (unreserve! ~w')))]
       `(let [~w' ~w ~f' ~f ~lk (g ~w' rw/W-LOCK)]
          (if (hs/held? ~lk)
            (do (when ~admit? (admit-world! ~w'))
                (if (identical? ~w' (processing-world*))
                  (~f')
                  (let [~prev (enter-world! ~w')]
                    (try (first-entry! ~w') (~f') (finally (leave-world! ~prev))))))
            (let [~r ~(if cljs?
                        `(when ~admit? (admit-world! ~w') false)
                        `(when ~admit? (reserve! ~w') true))]
              (cond
                ;; Fast path: the gate is free and, checked under it, nothing is
                ;; queued, so running the item now keeps FIFO order without an
                ;; ingress node. Queued items precede it (H1): it is enqueued
                ;; behind them and this thread runs the ordinary turn.
                (and ~inline (hs/try-lock! ~lk))
                ~(if cljs?
                   `(ingress-held ~w' ~f' ~lk)
                   ;; the reservation ends once the gate is held; a retry it
                   ;; leaves due is handed off at the gate's exit, before its
                   ;; after-gate work, unless the turn's end consumes it
                   `(do (when ~r (hs/submit-leave! (g ~w' rw/W-SUBMITTING)))
                        (ingress-held ~w' ~f' ~lk)))
                ~inline
                (let [st# (volatile! call-open)]
                  ;; balanced also when the enqueue throws
                  (try (hs/mpsc-add! (ingress ~w') (own-item ~f' st#))
                       (finally ~leave))
                  (process! ~w')
                  (own-result! st#))
                :else
                (do (try (hs/mpsc-add! (ingress ~w') ~f')
                         (finally ~leave))
                    (handoff! ~w')
                    nil))))))))

(defn- run-inline-item! [w f]
  (s! w rw/W-DRAINING true)
  (try (first-entry! w) (f)
       (finally (s! w rw/W-DRAINING false))))

#?(:clj
   (defmacro ^:no-doc ingress-held
     "ingress-body's fast path under the gate `lk` it acquired: the item runs
      now when nothing is queued, else it is queued behind and this thread
      runs the turn. The gate is released (and handed off) on every path,
      also when the enqueue throws."
     [w f lk]
     (let [w' (gensym "w") f' (gensym "f") lk' (gensym "lk") prev (gensym "prev")
           v (gensym "v")]
       `(let [~w' ~w ~f' ~f ~lk' ~lk]
          (if (hs/mpsc-empty? (ingress ~w'))
            (let [~prev (enter-world! ~w')
                  ~v (try (let [~v (run-inline-item! ~w' ~f')]
                            (turn-after-item! ~w')
                            ~v)
                          ;; also when the item throws: a drainer that lost
                          ;; the gate meanwhile relies on the handoff (H2)
                          (finally (unlock-gate! ~w' ~lk' ~prev)))]
              ~v)
            (let [st# (volatile! call-open)]
              ;; the gate is released by the turn, also when the enqueue throws
              (try (hs/mpsc-add! (ingress ~w') (own-item ~f' st#))
                   (finally (process-held! ~w' ~lk')))
              (own-result! st#)))))))

(defn- ingress* [w f admit?]
  (ingress-body w f admit?))

(defn ^:no-doc host!
  "H1: a host operation `f` of world `w`. A thread that already holds the
   world (inside a slice or a callback) runs it at once; any other thread
   enqueues it, then tries the gate (H2) unless the world is not inline. A
   released world refuses host operations (T21), except the effects of a
   run's own slice: a finalizer of a cleanup entry may still deliver, post,
   release and write (Z#40, Z#56)."
  [w f]
  (require-world :host w)
  (admit-host-domain! w false)
  (ingress* w f true))

(defn- handle-op!
  "§5.0: the host item `f` of world `w` for operation `op` on handle `h`.
   Nothing on a handle whose creating item has not run (`pending-unbound?`)
   runs inline: a running body or slice is refused :unbound (`op` nil, a
   withdrawal: never refused), and a holder of `w`'s gate (an item or a
   callback) appends `f` to `w`'s ingress, behind the creation, and gets
   nil, as a caller without inline turns does. Any other caller takes
   `host!`, whose items already queue behind a queued creation."
  [op h w f]
  (if (pending-unbound? h)
    (cond (and op (processing-run*)) (throw (unbound-ex op))
          (hs/held? (g w rw/W-LOCK))
          (do (require-world :host w)
              (admit-host-domain! w false)
              (admit-world! w)
              (hs/mpsc-add! (ingress w) f)
              nil)
          :else (host! w f))
    (host! w f)))

(defn- internal!
  "A completion of an outstanding resource: not an admission, so it is
   accepted after release and joins (T21, L2)."
  [w f]
  (ingress* w f false))

(defn- world-of
  "The world a host operation on `h` acts on. Inside a slice it is the
   slice's world (Z#44: such operations are effects of the running run, and
   a body copied into a fork addresses the fork); outside, the handle's."
  [h]
  (if (and (processing-run*) (processing-world*))
    (processing-world*)
    (if (instance? Handle h) (handle-world h) (processing-world*))))

(defn- command-world
  "The world a command or IAtom operation `op` on handle `h` acts on, after
   handle admission (§4.4, `admit-kind!`: a handle, its family, then its
   cell), refused at the call, nothing submitted. The fork-cut relation
   within one family is decided in the item (the :lineage refusal)."
  [op h]
  (admit-kind! h op)
  (world-of h))

;; ---------------------------------------------------------------------------
;; Host API

(defn- new-source!
  ([w kind v owner key at]
   (let [id (if (== rw/SRC-STREAM (long kind)) (alloc-ids! w 2) (alloc-id! w))]
     (new-source! w kind v owner key at id)))
  ([w kind v owner key at id]
   (let [x (debtor-row w id rw/T-SOURCE rw/X-SIZE owner key at 1)]
     (s! x rw/X-KIND kind)
     (s! x rw/X-VALUE v)
     (s! x rw/X-OPEN true)
     (register! w x))))

(defn- own-source!
  "Records a source owned by scope `sc`, weakly: the scope closes it if it
   still exists (T16), but never keeps it alive (§5.2, G1). Dead entries are
   pruned when the list doubles."
  [w sc x]
  (let [l (or (gm sc rw/S-SOURCES) (let [l (alist)] (s! sc rw/S-SOURCES l) (s! sc rw/S-PRUNE 8) l))]
    (aadd! l (hs/weak x))
    (when (> (acount l) (gl sc rw/S-PRUNE))
      (let [live (alist)]
        (dotimes [i (acount l)]
          (let [r (rv w (anth l i))] (when (hs/deref-weak r) (aadd! live r))))
        (s! sc rw/S-SOURCES live)
        (s! sc rw/S-PRUNE (max 8 (* 2 (acount live))))))))

(declare end-stream!)

(defn- close-mailbox-waits!
  "Close can make multiple arms of one choice ready at once. Walk the two
   live queues in edge-ID order, since a winning arm unlinks its siblings."
  [w x]
  ;; One item may retire multiple nested scopes. Record their source
  ;; order independently of the selected arms and continuation results.
  (when (and (logging? w) (or (seq (g x rw/X-WAITERS)) (seq (g x rw/X-PUTTERS))))
    (s! w rw/W-MAIL-DELIVERIES
        (update (g w rw/W-MAIL-DELIVERIES) :mail-closures (fnil conj []) (id-of x))))
  (loop []
    (let [receiver (first (g x rw/X-WAITERS))
          sender (first (g x rw/X-PUTTERS))]
      (when-let [entry (if (and receiver (or (nil? sender) (< (key receiver) (key sender))))
                         receiver sender)]
        (fire-wait! w (rv w (val entry)))
        (recur)))))

(defn- close-source!
  "A closed source is final and read-only (T16, R#15): its dep edges are
   removed after their current delivery (T10). A stream ends its tail first:
   its readers get the end (C0)."
  [w x]
  (when (g x rw/X-OPEN)
    (when (stream? x) (end-stream! w x nil))
    (s! x rw/X-OPEN false)
    (when (mailbox? x) (close-mailbox-waits! w x))
    (settle! w x)))

(defn- source-item-value
  "A creation item's initial value: opaque (interned in the log), except a
   semaphore's permit count (Z#62) and optional mailbox or stream capacity."
  [kind v]
  (cond (== kind rw/SRC-SEMAPHORE) v
        (or (== kind rw/SRC-MAILBOX) (== kind rw/SRC-STREAM)) (if (nil? v) [:opaque nil] [:capacity v])
        :else [:opaque v]))

(defn- same-source-options? [kind v x]
  (cond
    (== (long kind) rw/SRC-STREAM)
    (and (= (if (vector? v) (first v) v) (g x rw/X-MAX))
         (= (vector? v) (map? (g x rw/X-READ))))
    (== (long kind) rw/SRC-MAILBOX) (= v (g x rw/X-MAX))
    :else true))

(defn- create-source-in-run!
  "T1 inside a run: owned by the computation (in its basis, adopted by later
   runs by creation key, §5.2) or by the task run's current scope, which retains
   it only through edges and handles (§5.2)."
  [r kind v init]
  (body-released!)
  (let [w (processing-world*)
        x (rv w (g r rw/R-OF))
        ;; §5.2: first, a rejected creation changes nothing
        key (when (comp? x) (creation-key! r -1))]
    (if (comp? x)
      ;; Readoption preserves the source's kind and queue capacity.
      (let [old (adopt! w r x key #(and (source? %)
                                        (== (long kind) (gl % rw/X-KIND))
                                        (same-source-options? kind v %)))
            at (next-at! r)]
        (if old
          (do (s! old rw/AT at)
              (do (commit! w [:create-source (g r rw/ID) (rw/kind-names kind)
                              (source-item-value kind v) (g old rw/ID)])
                  ;; the item first: its projection is the readoption itself; a new
                  ;; handle (a dead one replaced) follows as its own [:handle-new]
                  (handle! w old)))
          (let [s (new-source! w kind v x key at)]
            (s! s rw/HANDLES 0)
            (when init (init s))
            (aadd! (gm x rw/C-BASIS) s)
            (ref-inc! s)
            (let [h (handle! w s)]
              (commit! w [:create-source (g r rw/ID) (rw/kind-names kind)
                          (source-item-value kind v) (g s rw/ID)])
              h))))
      (let [at (next-at! r)
            sc (current-scope! w r)
            s (new-source! w kind v sc 0 at)]
        (own-source! w sc s)
        (s! s rw/HANDLES 0)
        (when init (init s))
        (aadd! (g w rw/W-RQ) s)
        (let [h (handle! w s)]
          (commit! w [:create-source (g r rw/ID) (rw/kind-names kind)
                      (source-item-value kind v) (g s rw/ID)])
          h)))))

(defn- create-source-top! [w kind v init]
  (require-body!)
  (require-creation-world (rw/kind-names kind) w)
  (if-let [r (processing-run*)]
    (if (valid-run) (create-source-in-run! r kind v init) (throw (cancelled-ex :org.replikativ.spindel.core/cancelled)))
    (create-source-top-host! w kind v init)))

(defn- create-source-top-host! [w kind v init]
  (let [h (top-handle w (rw/kind-names kind))]
    (gated w
           ;; admitted before T21, processed after it: refused (model root-shut),
           ;; the handle stays unbound
           (if (host-released? w)
             (do (top-refused! w h)
                 (refuse! w [:create-source-top (g (rv w (g w rw/W-ROOT)) rw/ID)
                             (rw/kind-names kind)
                             (source-item-value kind v) 0]))
             (let [x (new-source! w kind v (rv w (g w rw/W-ROOT)) 0 0)]
               (when init (init x))
               (bind-handle! h x)
               (commit! w [:create-source-top (g (rv w (g w rw/W-ROOT)) rw/ID)
                           (rw/kind-names kind)
                           (source-item-value kind v) (g x rw/ID)]))))
    h))

(defn ^:no-doc signal
  "T1 at top level: a signal in `w` (default `current-world`)."
  ([v] (signal (current-world) v))
  ([w v] (create-source-top! w rw/SRC-SIGNAL v nil)))

(defn- deque [x i] (gm x i))   ; every use mutates or polls

;; A JVM deque cannot hold nil. The marker stays internal to the buffer.
(def ^:private mailbox-nil #?(:clj (Object.) :cljs (js-obj)))

(defn- buffer-message! [x v]
  (hs/dq-push! (deque x rw/X-VALUE) (if (nil? v) mailbox-nil v)))

(defn- message-value [v]
  (when-not (identical? v mailbox-nil) v))

(defn- poll-message! [x]
  (message-value (hs/dq-poll! (deque x rw/X-VALUE))))

(defn ^:no-doc mailbox-buffer
  "Immutable snapshot of the buffered messages, with nil payloads decoded."
  [x]
  (mapv message-value (vec (g x rw/X-VALUE))))

(defn- buffer-room? [x]
  (let [capacity (g x rw/X-MAX)]
    (or (nil? capacity) (< (hs/dq-count (g x rw/X-VALUE)) (long capacity)))))

(defn- available? [x]
  (if (mailbox? x)
    (or (not (hs/dq-empty? (g x rw/X-VALUE))) (seq (g x rw/X-PUTTERS)))
    (pos? (gl x rw/X-VALUE))))

(defn- take-one! [w x]
  (if (mailbox? x)
    (let [buffered? (not (hs/dq-empty? (g x rw/X-VALUE)))
          buffered (when buffered? (poll-message! x))
          sender (when-let [entry (first (g x rw/X-PUTTERS))] (rv w (val entry)))
          message (when sender (nth (g sender rw/E-PUT) 0))]
      (when sender
        ;; A buffered take frees one slot. A rendezvous delivers straight
        ;; to this take. Both accept the put before either run resumes.
        (when buffered? (buffer-message! x message))
        (fire-wait! w sender [true false]))
      (if buffered? buffered message))
    (do (s! x rw/X-VALUE (dec (gl x rw/X-VALUE))) :acquired)))

(defn- consume-ready! [w x]
  (let [v (take-one! w x)]
    (s! x rw/VERSION (inc (gl x rw/VERSION)))
    v))

(defn- index-wait! [x slot e]
  (s! x slot (assoc (or (g x slot) (sorted-map)) (id-of e) e)))

(defn- park-queue-wait! [w x r at aid k ek]
  (let [members (object-array 1)
        a (new-activation! w aid r :one k ek members (object-array 1) 1)
        e (link-id! w (inc aid) rw/EK-WAIT a x at)]
    (aset members 0 e)
    (park! r a)
    (s! a rw/A-INLINE false)
    e))

(defn- index-send! [x e v]
  (s! e rw/E-PUT [v])
  (index-wait! x rw/X-PUTTERS e))

(defn- park-send! [w x r v at aid k ek]
  (index-send! x (park-queue-wait! w x r at aid k ek) v))

(defn ^:no-doc consume-effect!
  "`take!` (mailbox) or `acquire!` (semaphore): a consuming operation, always
   a wait edge, never a dependency (§4.3). Waiters are served FIFO."
  [x k ek]
  (if-let [refusal (or (when-not (kind-ok? (row-of x) :take) (invalid-ex :take (kind-msg :take)))
                       (finalizer-refusal))]
    (ek refusal)
    (if-let [r (valid-run)]
      (let [w (processing-world*)
            at (next-at! r)
            aid (alloc-ids! w 2)
            deliver? (run-current? w r)]
        (cond
          (and deliver? (available? x))
          (let [v (consume-ready! w x)]
            (when (and (logging? w) (mailbox? x)) (log-mail-delivery! w r nil false v false))
            (commit! w [:take (g r rw/ID) (g x rw/ID) [:opaque k] aid])
            (k v))

          ;; Z#57: closed and empty, nothing can arrive (Z#53).
          (and deliver? (closed? x))
          (do (when (and (logging? w) (mailbox? x)) (log-mail-delivery! w r nil false nil true))
              (commit! w [:take (g r rw/ID) (g x rw/ID) [:opaque k] aid])
              (ek (closed-ex)))

          :else
          (let [e (park-queue-wait! w x r at aid k ek)]
            (index-wait! x rw/X-WAITERS e)
            (commit! w [:take (g r rw/ID) (g x rw/ID) [:opaque k] aid])
            (notify-blocked! (rv w (g r rw/R-OF)) 0)
            nil)))
      (unwind! ek))))

(defn- waiting-receiver
  "Finds the oldest eligible receiver. Ordinary sends can discard stale
   index entries as they go. A selection probe leaves the index alone."
  [w x prune?]
  (loop [entries (seq (g x rw/X-WAITERS))]
    (when-let [[eid e0] (first entries)]
      (let [e (peek-row w e0)
            a (peek-row w (g e rw/E-CRED))
            r (peek-row w (g a rw/A-RUN))
            owner (peek-row w (g r rw/R-OF))]
        (if (and (== rw/ACT-PARKED (gl r rw/R-ACT))
                 (same-id? (g a rw/ID) (g (g r rw/R-ACTV) rw/ID))
                 (or (not (comp? owner)) (current? owner r)))
          e0
          (do (when prune? (s! x rw/X-WAITERS (dissoc (g x rw/X-WAITERS) eid)))
              (recur (next entries))))))))

(defn- serve-waiter! [w x v]
  (when-let [e (waiting-receiver w x true)]
    (fire-wait! w (rv w e) [v false])
    true))

(defn- source-capacity [op opts minimum default-capacity]
  (let [capacity (get opts :capacity default-capacity)]
    (when-not (= :unbounded capacity)
      (when-not (and (integer? capacity)
                     (<= minimum capacity #?(:clj Long/MAX_VALUE :cljs js/Number.MAX_SAFE_INTEGER)))
        (throw (invalid-ex op (str "capacity must be :unbounded or an integer >= " minimum
                                   " within the host's exact range") {:capacity capacity})))
      (long capacity))))

(defn ^:no-doc mailbox
  "A FIFO mailbox in `w` (default `current-world`). With `:capacity n`, up
   to `n` messages can wait in its buffer. Zero requires a sender and a
   receiver to meet (the default). Use `:capacity :unbounded` for no limit."
  ([] (mailbox (current-world) nil))
  ([w-or-opts] (if (world? w-or-opts) (mailbox w-or-opts nil) (mailbox (current-world) w-or-opts)))
  ([w opts]
   (let [capacity (source-capacity :mailbox (options :mailbox #{:capacity} opts) 0 0)]
     (create-source-top! w rw/SRC-MAILBOX capacity
                         (fn [x]
                           (s! x rw/X-VALUE (hs/deque))
                           (s! x rw/X-MAX capacity))))))

(defn- send-target
  "An eligible receiver, true for a free buffer slot, or nil if full."
  [w x prune?]
  (or (waiting-receiver w x prune?) (when (buffer-room? x) true)))

(defn- accept-message! [w x v target]
  (if (true? target)
    (buffer-message! x v)
    (fire-wait! w (rv w target) [v false]))
  (s! x rw/VERSION (inc (gl x rw/VERSION)))
  true)

(defn- try-send! [w x v]
  (when-let [target (send-target w x true)]
    (accept-message! w x v target)))

(defn ^:no-doc put-effect!
  "Park a task until its message is buffered, handed to a taker, or refused
   by close. Parked puts are wait edges, ordered by admission in the world."
  [x v k ek]
  (if-let [refusal (or (when-not (mailbox? x) (invalid-ex :put "put! is for mailboxes"))
                       (finalizer-refusal))]
    (ek refusal)
    (if-let [r (valid-run)]
      (let [w (processing-world*)
            owner (rv w (g r rw/R-OF))]
        (if-not (task? owner)
          (ek (invalid-ex :put "put! is a task effect"))
          (let [at (next-at! r)
                aid (alloc-ids! w 2)
                status (cond (closed? x) false
                             (try-send! w x v) true
                             :else
                             (do (park-send! w x r v at aid k ek)
                                 nil))]
            (when (and (logging? w) (some? status)) (log-mail-delivery! w r nil true status false))
            (commit! w [:put (id-of r) (id-of x) [:opaque v] [:opaque k] aid])
            (if (nil? status)
              (do (notify-blocked! owner 0) nil)
              (k status)))))
      (unwind! ek))))

(defn- select-operands [w arms]
  (when-not (and (vector? arms) (seq arms))
    (throw (invalid-ex :select "select! requires a nonempty vector of mailbox operations")))
  (mapv (fn [arm]
          (when-not (and (vector? arm)
                         (case (first arm)
                           :take (= 2 (count arm))
                           :put (= 3 (count arm))
                           false))
            (throw (invalid-ex :select "an arm is [:take mailbox] or [:put mailbox value]")))
          (let [[op h v] arm
                h (require-handle :select h)
                _ (refuse-unbound-in-body! :select h)
                x (handle-row w h)
                view (when x (unremoved-row w (peek-row w x)))]
            (when-not (and view (mailbox? view))
              (throw (invalid-ex :select "select! requires mailbox handles")))
            [op x v h]))
        arms))

(defn- try-select-arm! [w [op x v]]
  (let [view (peek-row w x)]
    (case op
      :take (cond (available? view) [(consume-ready! w (rv w x)) false]
                  (closed? view) [(closed-ex) true])
      :put (if (closed? view)
             [false false]
             (when-let [target (send-target w view false)]
               (accept-message! w (rv w x) v target)
               [true false])))))

(defn- park-selection! [w r operands at aid k ek]
  (let [n (count operands)
        members (object-array n)
        a (new-activation! w aid r :select k ek members (object-array n) n)]
    (dotimes [i n]
      (let [[op x v] (nth operands i)
            x (rv w x)
            e (link-id! w (+ aid i 1) rw/EK-WAIT a x at)]
        (aset members i e)
        (s! e rw/E-SLOT i)
        (if (= :put op)
          (index-send! x e v)
          (index-wait! x rw/X-WAITERS e))))
    (park! r a)
    (s! a rw/A-INLINE false)))

(defn ^:no-doc select-effect! [arms k ek]
  (if-let [refusal (finalizer-refusal)]
    (ek refusal)
    (if-let [r (valid-run)]
      (let [w (processing-world*)
            owner (rv w (g r rw/R-OF))]
        (if-not (task? owner)
          (ek (invalid-ex :select "select! is a task effect"))
          (let [operands (select-operands w arms)
                _ (doseq [[_op x _v h] operands] (admit-alias! w h x))
                at (next-at! r)
                aid (alloc-ids! w (inc (count operands)))
                won (reduce-kv (fn [_ i arm]
                                 (when-let [result (try-select-arm! w arm)]
                                   (reduced [i result])))
                               nil operands)]
            ;; No peer in the indexes belongs to this choice until the
            ;; immediate decision fails. Registering arms never transfers.
            (when-not won (park-selection! w r operands at aid k ek))
            (when (and (logging? w) won)
              (let [[i [v err?]] won]
                (log-mail-delivery! w r i (= :put (first (nth operands i))) v err?)))
            (commit! w [:select (id-of r)
                        (mapv (fn [[op x v]] (cond-> [op (id-of x)] (= :put op) (conj [:opaque v]))) operands)
                        [:opaque k] aid (first won)])
            (if-let [[i [v err?]] won]
              (if err? (ek (closed-ex i)) (k [i v]))
              (do (notify-blocked! owner 0) nil)))))
      (unwind! ek))))

(defn- refuse-post! [w reason evidence operand v]
  (refuse-command! w reason evidence #(vector :post % [:opaque v]) operand)
  reason)

(defn- post-status!
  "The mailbox command decision, including its precise refusal reason."
  [w h v]
  (let [ev (command-evidence w)
        o (or (shut-reason w true) (probe w h :post ev))]
    (cond
      (keyword? o) (refuse-post! w o ev h v)
      (closed? (peek-row w o)) (refuse-post! w :closed ev o v)
      :else
      (let [x (rv w o)]
        (if (try-send! w x v)
          (do (probed! w (when-not (gone? w x) (receipt-commit! w [:post (g x rw/ID) [:opaque v]])) ev)
              :accepted)
          (refuse-post! w :full ev o v))))))

(defn- post-item! [w h v]
  (= :accepted (post-status! w h v)))

(defn ^:no-doc post!
  "Offers `v` to a mailbox, handing it to a waiter or buffering it when
   space is available. A command (§4.4): true committed, false refused
   (full, closed or shut), nil queued and not decided during this call."
  [h v]
  (admit-change! (command-world :post h))
  (hgate :post h (world-of h) (post-item! (processing-world*) h v)))

(defn ^:no-doc semaphore
  "T1 at top level: a counting semaphore with `n` permits (§4.3), a
   positive integer the host counts exactly: at most Long/MAX_VALUE on the
   JVM, Number.MAX_SAFE_INTEGER on CLJS. In `w` (default `current-world`)."
  ([n] (semaphore (current-world) n))
  ([w n]
   (when-not (and (integer? n) (pos? n)
                  (<= n #?(:clj Long/MAX_VALUE :cljs js/Number.MAX_SAFE_INTEGER)))
     (throw (invalid-ex :semaphore "a semaphore needs a positive integer permit count within the host's exact range" {:value n})))
   (create-source-top! w rw/SRC-SEMAPHORE (long n)
                       #(s! % rw/X-MAX (long n)))))

(defn ^:no-doc release-permit!
  "Gives the permit to the first armed waiter, or returns it (§4.3). A
   command (§4.4): true committed, false refused (closed, the world shut,
   or a release at the maximum: :over-release, Z#62, Q9), nil queued and
   not decided during this call."
  [h]
  (admit-change! (command-world :release h))
  (hgate :release h (world-of h)
         (let [w (processing-world*)
               ev (command-evidence w)
               o (or (shut-reason w true) (probe w h :release ev))]
           (if (keyword? o)
             (refuse-command! w o ev #(vector :release %) h)
             (let [v (peek-row w o)]
               (cond
                 (closed? v) (refuse-command! w :closed ev #(vector :release %) o)
                 (and (some? (g v rw/X-MAX)) (>= (gl v rw/X-VALUE) (gl v rw/X-MAX)))
                 (refuse-command! w :over-release ev #(vector :release %) o)
                 :else
                 (let [x (rv w o)]
                   (s! x rw/VERSION (inc (gl x rw/VERSION)))
                   (when-not (serve-waiter! w x :acquired)
                     (s! x rw/X-VALUE (inc (gl x rw/X-VALUE))))
                   (probed! w (when-not (gone? w x) (receipt-commit! w [:release (g x rw/ID)])) ev)
                   true)))))))

(defn ^:no-doc permits
  "The available permits of a semaphore (old @semaphore)."
  [h]
  (admit-kind! h :permits)
  (admit-sync! :permits h)
  (let [w (world-of h)]
    (host-call! w #(g (require-row-kind :permits (read-view :permits w h)) rw/X-VALUE))))

(defn ^:no-doc deferred
  "T1 at top level: a deferred, delivered once (§4.3), in `w` (default
   `current-world`)."
  ([] (deferred (current-world)))
  ([w] (create-source-top! w rw/SRC-DEFERRED nil nil)))

(defn- deliver-item!
  "The item of `deliver!` (§4.4): true committed, false refused."
  [w h v]
  (let [ev (command-evidence w)
        o (or (shut-reason w true) (probe w h :deliver ev))]
    (cond
      (keyword? o) (refuse-command! w o ev #(vector :deliver % [:opaque v]) h)
      (final? (peek-row w o)) (refuse-command! w :final ev #(vector :deliver % [:opaque v]) o)
      :else
      (let [x (rv w o)]
        (s! x rw/X-VALUE v)
        (s! x rw/VERSION 1)
        (settle! w x)
        (probed! w (when-not (gone? w x) (receipt-commit! w [:deliver (g x rw/ID) [:opaque v]])) ev)
        true))))

(defn- reply-handle?
  "Whether unbound `h` is a router's reply whose `sub` item is queued (a
   bound one's row is checked with its kind, `require-row-kind`)."
  [h]
  (let [^objects cell (.-cell ^Handle h)]
    (when-not (aget cell 0)
      (let [m (aget cell 2)] (and (map? m) (boolean (:reply m)))))))

(defn ^:no-doc deliver!
  "Delivers a deferred once: fires its edges and finalizes it (§4.3, T10).
   A command (§4.4): true committed, false refused (already final, also the
   losing side of a race, or the world shut), nil queued and not decided
   during this call. A router's reply is a read capability: refused
   :org.replikativ.spindel.core/invalid :reply at the call."
  [h v]
  (let [w (command-world :deliver h)]
    (when (reply-handle? h) (throw (reply-ex)))
    (admit-change! w))
  (hgate :deliver h (world-of h) (deliver-item! (processing-world*) h v)))

;; ---------------------------------------------------------------------------
;; Async sequences (C0, .internal/c-async-seq-design.md): a sequence is a
;; chain of links, once-cells delivered with [v next-position], nil (the end)
;; or a memoized error. A position is a link's handle. Links are owned by the
;; root scope (never closed by a run's retirement); a pull link is realized
;; by a root task started when it is first demanded, at most once per world.

(deftype ^:no-doc StreamId [^long family ^long id]
  ;; §6.1 S3: the automatic id of a stream (or a pull sequence's chain): an
  ;; opaque value of a reserved type, equal by its family's number and the
  ;; head's row id, holding no world or row. An explicit `:id` of this type
  ;; is refused, so automatic and explicit ids never meet.
  #?@(:clj [Object
            (equals [_ o] (and (instance? StreamId o)
                               (== family (.-family ^StreamId o)) (== id (.-id ^StreamId o))))
            (hashCode [_] (unchecked-add-int (unchecked-multiply-int 31 (Long/hashCode family)) (Long/hashCode id)))
            (toString [_] (str "#stream-id[" family " " id "]"))]
      :cljs [IEquiv
             (-equiv [_ o] (and (instance? StreamId o) (== family (.-family o)) (== id (.-id o))))
             IHash
             (-hash [_] (hash-combine (hash family) (hash id)))
             IPrintWithWriter
             (-pr-writer [_ wr _] (-write wr (str "#stream-id[" family " " id "]")))]))
#?(:clj (doseq [v [#'->StreamId]] (alter-meta! v assoc :no-doc true)))

(defn- stream-id
  "The automatic stream id of head row `id` in `w`'s family."
  [w id]
  (StreamId. (long (:rank (g w rw/W-FAMILY))) (long id)))

(defn- explicit-stream-id
  "An explicit stream id `id`, refused when it is of the automatic type."
  [op id]
  (when (instance? StreamId id)
    (throw (invalid-ex :stream-id (str (name op) ": an automatic stream id cannot be given as :id")
                       {:op op})))
  id)

(defn- new-link!
  "A link in `w`'s root scope, returned as its handle (a position): the top
   handle `top` when given, else a new one. `spec` is [f s frame stream-id
   index] with an optional subscription ID for push links (f nil for a push
   link; stream-id nil: an automatic id from the
   link's own ID). It is
   retained by its positions and the chain that reaches it. It makes no
   item: the operation that creates it commits it (C0, one item each)."
  ([w spec top] (new-link! w spec top (alloc-id! w)))
  ([w spec top id]
   (let [x (new-source! w rw/SRC-LINK nil (rv w (g w rw/W-ROOT)) 0 0 id)
         spec (if (nil? (nth spec 3)) (assoc spec 3 (stream-id w id)) spec)]
     (s! x rw/X-REALIZE spec)
     (if top (do (bind-handle! top x) top) (do (s! x rw/HANDLES 0) (handle! w x))))))

(defn- handle-id [h] (g (aget ^objects (.-cell ^Handle h) 0) rw/ID))

(defn- start-realizer!
  "Demand on an unrealized pull link (C0 V1): a task owned by the root scope
   runs `(f s)` with the creation bindings (B10); its completion realizes
   the link (link-done!). A reader's cancellation does not cancel it."
  [w x]
  (let [[f s frame] (g x rw/X-REALIZE)
        root (rv w (g w rw/W-ROOT))
        body (fn [ok err] ((f s) ok err))
        k (new-task! w root 0 0 empty-inputs body 0)]
    (s! k rw/K-LINK x)
    (hs/oset-add! (gm root rw/S-TASKS) (id-of k) k)
    (ref-inc! k)
    (s! x rw/X-RTASK k)
    (start-task! w k frame)
    (commit! w [:link-demand (g x rw/ID) (g k rw/ID)])
    k))

(defn- realize!
  "Delivers link `x` once with `value` ([v next-handle], nil or a Failure)
   and fires its readers, inside the caller's item. Its realizer state goes
   (the next link carries the next state), except for a computation's head,
   kept for adoption (V4)."
  [w x value]
  (let [spec (g x rw/X-REALIZE)]
    (when (and (nth spec 0) (< (count spec) 6))
      (s! x rw/X-REALIZE [nil nil nil (nth spec 3) (nth spec 4)])))
  (s! x rw/X-VALUE value)
  (s! x rw/VERSION 1)
  (settle! w x))

(defn- link-done!
  "After the realizer of `x` completed (its T12 item) with `res`: [v s'] →
   the next link; nil → the end; an error → memoized (also a cancellation
   its body propagated). B3: once per link and world, the forked error this
   world injected into the realizer's own run (`retry?`, decided at T12)
   leaves the link unrealized instead: the retry is marked with `w`'s id
   on `w`'s image of the link, and a demanded link restarts in this item, a
   cold one at its next demand. A second one, as any other forked error, is
   memoized. One item: [:link-realize x tag v next] (tag 1 value, 0 end, 2
   error; next 0 when none); a retry has none. A link nothing reaches any
   more (no position, no reader) is left alone: nobody can read it."
  [w x res err? retry?]
  (s! x rw/X-RTASK nil)
  (when (and (zero? (gl x rw/VERSION)) (g x rw/X-OPEN)
             (or (pos? (gl x rw/REFS)) (held? w x))
             (g (rv w (g w rw/W-ROOT)) rw/S-OPEN))    ; no root-owned link after release
    (let [fail (fn [e] (realize! w x (Failure. e))
                 (commit! w [:link-realize (g x rw/ID) 2 [:opaque e] 0]))]
      (cond
        (and retry? (not (same-id? (g w rw/ID) (g x rw/X-RETRIED))))
        (do (s! x rw/X-RETRIED (g w rw/ID))
            (when (hot? x) (start-realizer! w x)))
        err? (fail res)
        (nil? res) (do (realize! w x nil)
                       (commit! w [:link-realize (g x rw/ID) 0 [:opaque nil] 0]))
        (and (vector? res) (== 2 (count res)))
        (let [[f _ frame sid i] (g x rw/X-REALIZE)
              nh (new-link! w [f (nth res 1) frame sid (inc (long i))] nil)]
          (realize! w x [(nth res 0) nh])
          (commit! w [:link-realize (g x rw/ID) 1 [:opaque (nth res 0)] (handle-id nh)]))
        :else
        (fail (invalid-ex :aseq "an aseq step returns [value next-state] or nil" {:value res}))))))

(defn- link-cancelled!
  "The realizer of `x` was cancelled (world release, T21): nothing is
   realized; no item."
  [x]
  (s! x rw/X-RTASK nil))

(defn ^:no-doc new-aseq
  "A pull sequence from state `init`: `(f s)` returns a body whose value is
   `[v s']` or nil (the end). Returns its head position. Use the `aseq`
   macro. Item: [:create-link run link] in a body, [:create-link-top root
   link] on the host."
  ([f init] (new-aseq f init nil))
  ([f init id]
   (require-body!)
   (explicit-stream-id :aseq id)
   (if-let [r (processing-run*)]
     (when (valid-run)
       (body-released!)
       (next-at! r)
       (let [w (processing-world*) h (new-link! w [f init (thread-frame) id 0] nil)]
         (commit! w [:create-link (g r rw/ID) (handle-id h)])
         h))
     (let [w (require-creation-world :aseq (current-world))
           h (top-handle w :link)
           fr (host-frame)]
       (gated w
              ;; admitted before T21, processed after it: refused (root-shut)
              (if (host-released? w)
                (do (top-refused! w h)
                    (refuse! w [:create-link-top (g (rv w (g w rw/W-ROOT)) rw/ID) 0]))
                (do (new-link! w [f init fr id 0] h)
                    (commit! w [:create-link-top (g (rv w (g w rw/W-ROOT)) rw/ID) (handle-id h)]))))
       h))))

(defn ^:no-doc new-aseq-at
  "`new-aseq` at creation site `site` with the captured `inputs` (the `aseq`
   macro). In a computation run the sequence is a creation in its basis: a
   re-entry with the same captures and initial state adopts it (V4), so its
   readers keep the realized elements; otherwise it is a new sequence. The
   item is [:create-link run link], with the adopted link's id on adoption."
  [site inputs f init]
  (require-body!)
  (let [r (processing-run*)
        x (when r (rv (processing-world*) (g r rw/R-OF)))]
    (if-not (and x (comp? x))
      (new-aseq f init)
      (when (valid-run)
        (body-released!)
        (let [w (processing-world*)
              key (creation-key! r site)   ; §5.2: first, a rejected creation changes nothing
              old (adopt! w r x key #(when (link? %)
                                       (let [spec (g % rw/X-REALIZE)]
                                         (and spec (same-inputs? inputs (nth spec 5))
                                              (same-init? init (nth spec 1))))))
              at (next-at! r)]
          (if old
            (do (s! old rw/AT at)
                (do (commit! w [:create-link (g r rw/ID) (g old rw/ID)])
                    ;; the item first: its projection is the readoption itself; a new
                    ;; handle (a dead one replaced) follows as its own [:handle-new]
                    (handle! w old)))
            ;; other captures or initial state: a new link; the predecessor
            ;; stays in the adoption basis until T12 or the next cut
            (let [h (new-link! w [f init (thread-frame) nil 0 inputs] nil)
                  nx (row-of h)]
              (s! nx rw/KEY key)
              (s! nx rw/AT at)
              (aadd! (gm x rw/C-BASIS) nx)
              (ref-inc! nx)
              (commit! w [:create-link (g r rw/ID) (g nx rw/ID)])
              h)))))))

;; Q7 (§6.1 S2): the position of `nil` is the end, already settled. Each
;; coercion makes a fresh link of the current world, realized as the end in
;; its creation item: [:create-link r L] (or [:create-link-top root L]),
;; then [:link-realize L 0 nil 0]. No realizer ever starts (no T12), so
;; `ready?` is true once the creation committed and `await` returns nil at
;; once. Not shared: each world and each call has its own link. In a
;; computation run it is keyed at a site of its own (END-SITE, never a macro
;; site, which is non-negative, nor the sources' -1), so an input switching
;; between nil and a collection leaves the keys of later creations alone.

(def ^:private ^:const END-SITE -2)

(defn- ended-link? [x]
  (and (link? x) (== 1 (gl x rw/VERSION)) (nil? (g x rw/X-VALUE)) (nil? (nth (g x rw/X-REALIZE) 0))))

(defn- end-link!
  "Realizes the fresh push link `x` (no realizer) as the end, its own item."
  [w x]
  (realize! w x nil)
  (commit! w [:link-realize (g x rw/ID) 0 [:opaque nil] 0]))

(defn ^:no-doc ended-link
  "A fresh position at the end, settled in its creation item (Q7: the
   coercion of nil). In a computation run it is a creation of its basis,
   readopted by the next run at the same place."
  []
  (require-body!)
  (if-let [r (processing-run*)]
    (when (valid-run)
      (body-released!)
      (let [w (processing-world*)
            x (rv w (g r rw/R-OF))]
        (if (comp? x)
          (let [key (creation-key! r END-SITE)   ; §5.2: first, a rejected creation changes nothing
                old (adopt! w r x key ended-link?)
                at (next-at! r)]
            (if old
              (do (s! old rw/AT at)
                  (commit! w [:create-link (g r rw/ID) (g old rw/ID)])
                  (handle! w old))
              (let [h (new-link! w [nil nil nil nil 0] nil)
                    nx (row-of h)]
                (s! nx rw/KEY key)
                (s! nx rw/AT at)
                (aadd! (gm x rw/C-BASIS) nx)
                (ref-inc! nx)
                (commit! w [:create-link (g r rw/ID) (g nx rw/ID)])
                (end-link! w nx)
                h)))
          (do (next-at! r)
              (let [h (new-link! w [nil nil nil nil 0] nil)]
                (commit! w [:create-link (g r rw/ID) (handle-id h)])
                (end-link! w (row-of h))
                h)))))
    (let [w (require-creation-world :aseq (current-world))
          h (top-handle w :link)]
      (gated w
             (if (host-released? w)
               (do (top-refused! w h)
                   (refuse! w [:create-link-top (g (rv w (g w rw/W-ROOT)) rw/ID) 0]))
               (let [x (row-of (new-link! w [nil nil nil nil 0] h))]
                 (commit! w [:create-link-top (g (rv w (g w rw/W-ROOT)) rw/ID) (handle-id h)])
                 (end-link! w x))))
      h)))

(defn ^:no-doc stream
  "A push stream (C0): `append!` adds elements, `close!` ends it, and it ends
   when the scope that created it closes (Z#18: a task's stream at the task's
   retirement) or, created in a computation, when it leaves the
   computation's basis. Readers hold positions: `(position s)` is the
   current tail. `:id` names it for portable positions (C3); default its row
   ID. Its first tail link is part of the creation item (ID = stream ID + 1).
   With `:capacity n` (positive, default 32), appends are bounded by the number of
   elements beyond the furthest successful read in this world. A read
   counts when the engine fills an await slot or queues a host delivery.
   Only the winner of await-any advances. Each filled await-all slot
   counts immediately, even if the group later fails. With `:backpressure :subscribers`,
   the slowest active subscription limits writes. Use `subscribe` to join.
   Ordinary positions can fall behind without blocking the producer.
   With no active subscriptions the default `:any` rule applies. Older positions
   replay their suffix and may retain more history than capacity. Use
   `:capacity :unbounded` to remove the limit.
   In `w` (default `current-world`); the one-argument form takes a world or
   the options."
  ([] (stream (current-world) nil))
  ([w-or-opts] (if (world? w-or-opts) (stream w-or-opts nil) (stream (current-world) w-or-opts)))
  ([w opts]
   (let [opts (options :stream #{:id :capacity :backpressure} opts)
         policy (get opts :backpressure :any)
         id (explicit-stream-id :stream (:id opts))
         capacity (source-capacity :stream opts 1 32)]
     (when-not (and (#{:any :subscribers} policy) (or capacity (= policy :any)))
       (throw (invalid-ex :stream "backpressure must be :any or :subscribers (bounded only)" opts)))
     (create-source-top! w rw/SRC-STREAM (if (= policy :subscribers) [capacity :subscribers] capacity)
                         (fn [x]
                           (let [sid (id-of x)
                                 pw (processing-world*)
                                 head (new-link! pw [nil nil nil (if (nil? id) (stream-id pw sid) id) 0] nil (inc sid))]
                             (s! x rw/X-VALUE head)
                             (when capacity
                               (s! x rw/X-READ (if (= policy :subscribers) {:high 0 :members (sorted-map)} 0))
                               (s! x rw/X-MAX capacity)
                               (s! (row-of head) rw/X-PUSH-ORIGIN x))))))))

(defn- finish-tail! [w tail err]
  (let [t (row-of tail)]
    (when (zero? (gl t rw/VERSION))
      (realize! w t (when (some? err) (Failure. err))))))

(defn- forget-subscription! [w sc id]
  (when sc
    (let [owner (rv w sc)]
      (s! owner rw/S-SUBSCRIPTIONS (not-empty (dissoc (g owner rw/S-SUBSCRIPTIONS) id))))))

(defn- end-stream! [w x err]
  (finish-tail! w (g x rw/X-VALUE) err)
  (let [state (g x rw/X-READ)]
    (when (map? state)
      (doseq [[id {:keys [tail owner]}] (:members state)]
        (finish-tail! w tail err)
        (forget-subscription! w owner id))
      (s! x rw/X-READ (assoc state :members (sorted-map))))))

(defn- credit-prefix [state]
  (if (map? state)
    (reduce-kv (fn [n _ member] (min n (:read member))) (:high state) (:members state))
    state))

(defn- stream-room? [x]
  (or (nil? (g x rw/X-MAX))
      (< (- (gl x rw/VERSION) (long (credit-prefix (g x rw/X-READ)))) (gl x rw/X-MAX))))

(defn- extend-tail! [w tail v link-id]
  (let [t (row-of tail)
        spec (g t rw/X-REALIZE)
        nh (new-link! w (update spec 4 inc) nil link-id)]
    (when-let [origin (g t rw/X-PUSH-ORIGIN)]
      (s! (row-of nh) rw/X-PUSH-ORIGIN origin))
    (realize! w t [v nh])
    nh))

(defn- link-count [x]
  (let [state (g x rw/X-READ)]
    (if (map? state) (inc (count (:members state))) 1)))

(defn- append-link!
  "All tails are realized in the same transition. Only the payload is shared;
   distinct links let ordinary delivery (including selection) name a reader."
  ([w x v] (append-link! w x v (alloc-ids! w (link-count x))))
  ([w x v link-id]
   (let [nh (extend-tail! w (g x rw/X-VALUE) v link-id)
         state (g x rw/X-READ)]
     (s! x rw/X-VALUE nh)
     (s! x rw/VERSION (inc (gl x rw/VERSION)))
     (when (map? state)
       (s! x rw/X-READ
           (update state :members
                   (fn [members]
                     (loop [entries (seq members) m members next-id (inc link-id)]
                       (if-let [[id {:keys [tail]}] (first entries)]
                         (recur (next entries) (assoc-in m [id :tail] (extend-tail! w tail v next-id))
                                (inc next-id))
                         m))))))
     nh)))

(defn- stream-ended? [w x]
  (or (closed? x) (not (g (rv w (g w rw/W-ROOT)) rw/S-OPEN))))

(defn- refuse-append! [w reason evidence operand v]
  (refuse-command! w reason evidence #(vector :append % [:opaque v] 0) operand)
  reason)

(defn- append-item! [w h v on-full k]
  (let [ev (command-evidence w)
        o (or (shut-reason w false) (probe w h :append ev))
        x (when-not (keyword? o) (peek-row w o))]
    (cond
      (keyword? o) (k (refuse-append! w o ev h v))
      (stream-ended? w x) (k (refuse-append! w :closed ev o v))
      (not (stream-room? x)) (if on-full
                               (on-full o ev)
                               (k (refuse-append! w :full ev o v)))
      :else
      (let [x (rv w o)
            nh (append-link! w x v)]
        (probed! w (receipt-commit! w [:append (id-of x) [:opaque v] (handle-id nh)]) ev)
        (k :accepted)))))

(defn ^:no-doc append!
  "Appends `v` to a push stream. In a lexical task body, a bounded stream
   suspends the task until the append commits or the stream closes. An
   ordinary function call returns true if committed, false if refused,
   or nil if queued. Use `offer!` for a same-call admission decision."
  [h v]
  (admit-change! (command-world :append h))
  (hgate :append h (world-of h)
         (append-item! (processing-world*) h v nil #(= :accepted %))))

(defn ^:no-doc append-effect! [h v k ek]
  (let [w (command-world :append h)]
    (admit-change! w)
    (hgate :append h w
           (append-item!
            w h v
            (fn [x ev]
              (if-let [r (valid-run)]
                (let [owner (rv w (g r rw/R-OF))]
                  (if-let [refusal (or (finalizer-refusal)
                                       (when-not (task? owner) (invalid-ex :append "a full stream can only suspend a task")))]
                    (do (refuse-append! w :full ev x v)
                        (ek refusal))
                    (let [x (rv w x)
                          at (next-at! r)
                          aid (alloc-ids! w 2)]
                      (park-send! w x r v at aid k ek)
                      (probed! w (receipt-commit! w [:append-park (id-of r) (id-of x) [:opaque v] [:opaque k] aid]) ev)
                      (notify-blocked! owner 0)
                      nil)))
                (do (refuse-append! w :full ev x v)
                    (unwind! ek))))
            #(k (= :accepted %))))))

(defn- refill-stream! [w x]
  ;; All links of one read belong to a single commit. Reserve
  ;; their ids together so a sibling world cannot interleave allocations.
  (let [room (- (gl x rw/X-MAX) (- (gl x rw/VERSION) (long (credit-prefix (g x rw/X-READ)))))
        n (min room (count (g x rw/X-PUTTERS)))
        width (link-count x)
        start (if (pos? n) (alloc-ids! w (* n width)) 0)]
    (loop [i 0 appends []]
      (if (< i n)
        (let [sender (rv w (val (first (g x rw/X-PUTTERS))))
              v (nth (g sender rw/E-PUT) 0)
              nh (append-link! w x v (+ start (* width i)))]
          (fire-wait! w sender [true false])
          (recur (inc i) (if (logging? w) (conj appends [[:opaque v] (handle-id nh)]) appends)))
        appends))))

(defn- advance-reader [state id index]
  (cond
    (number? state) (when (> index state) index)
    id (when-let [member (get-in state [:members id])]
         (when (> index (:read member))
           (-> state (update :high max index) (assoc-in [:members id :read] index))))
    (> index (:high state)) (assoc state :high index)))

(defn- queue-refill! [w x]
  ;; Scope retirement can be part of cancelling an entire task subtree.
  ;; Its other wait edges must be withdrawn before a writer can win.
  (when (seq (g x rw/X-PUTTERS))
    (s! w rw/W-STREAM-READS (conj (or (g w rw/W-STREAM-READS) []) x))))

(defn ^:no-doc flush-stream-reads!
  "Run after the delivering commit, before scheduling or calling the host.
   Each refill can deliver another pending read, so drain iteratively."
  [w]
  (loop []
    (when-let [reads (g w rw/W-STREAM-READS)]
      (s! w rw/W-STREAM-READS nil)
      (doseq [row reads]
        (let [link (when (link? row) row)
              origin (if link (g link rw/X-PUSH-ORIGIN) row)
              source (peek-row w origin)
              spec (when link (g link rw/X-REALIZE))
              index (when link (inc (long (nth spec 4))))
              advanced (when link (advance-reader (g source rw/X-READ) (nth spec 5 nil) index))]
          (when (and (not (g source rw/REMOVED)) (not (stream-ended? w source))
                     (if link advanced (and (seq (g source rw/X-PUTTERS)) (stream-room? source))))
            (let [x (rv w origin)]
              (when link (s! x rw/X-READ advanced))
              (let [appends (refill-stream! w x)]
                (rule-r! w)
                (cond (logging? w) (log-commit! w (if link
                                                    [:stream-read (id-of x) (id-of link) index appends]
                                                    [:stream-refill (id-of x) appends]))
                      (g w rw/W-REG) (reg-commit! w)))))))
      (recur))))

(defn ^:no-doc close!
  "Closes a stream or mailbox. Stream readers reach the end, or the error
   `err` (any non-nil value, false too). A closed mailbox rejects pending
   and future puts and lets takers drain its buffered messages.
   A command (§4.4): true committed, false refused (already closed or
   shut), nil queued and not decided during this call."
  ([h] (close! h nil))
  ([h err]
   (let [op (if (some? err) :close-stream :close)]
     (admit-change! (command-world op h))
     (hgate :close h (world-of h)
            (let [w (processing-world*)
                  ev (command-evidence w)
                  o (or (shut-reason w true) (probe w h op ev))
                  tag (if (some? err) 2 0)]
              (cond
                (keyword? o) (refuse-command! w o ev #(vector :close % tag [:opaque err]) h)
                (not (g (peek-row w o) rw/X-OPEN)) (refuse-command! w :closed ev #(vector :close % tag [:opaque err]) o)
                :else
                (let [x (rv w o)]
                  (when (stream? x) (end-stream! w x err))
                  (close-source! w x)
                  (probed! w (when-not (gone? w x) (receipt-commit! w [:close (g x rw/ID) tag [:opaque err]])) ev)
                  true)))))))

(defn ^:no-doc position
  "The current tail of stream `h`: a reader there sees what is appended
   after (and, once the stream ends, the end). Acquiring a position never
   registers a subscriber. Use `subscribe` for a reader whose lag should
   limit writes on a stream with `:backpressure :subscribers`."
  [h]
  (admit-kind! h :position)
  (admit-sync! :position h)
  (let [w (world-of h)]
    (host-call! w #(let [x (read-view :position w h)]
                     (when-not (stream? x) (throw (invalid-ex :position "position is for streams")))
                     (public-position w (g x rw/X-VALUE))))))

(defn- retire-subscription! [w origin id]
  (let [source (peek-row w origin)]
    (when-let [{:keys [tail owner]} (get-in (g source rw/X-READ) [:members id])]
      (let [x (rv w origin)]
        (forget-subscription! w owner id)
        (finish-tail! w tail nil)
        (s! x rw/X-READ (update (g x rw/X-READ) :members dissoc id))
        (queue-refill! w x)
        true))))

(defn- own-subscription! [owner x id]
  ;; A subscriber scope may outlive many producers. As with S-SOURCES,
  ;; periodically remove dead weak entries. Visit live entries in id order.
  (let [entries (or (g owner rw/S-SUBSCRIPTIONS) (sorted-map))
        n (count entries)
        entries (if (and (>= n 8) (zero? (bit-and n (dec n))))
                  (into (sorted-map) (filter (fn [[_ ref]] (hs/deref-weak ref))) entries)
                  entries)]
    (s! owner rw/S-SUBSCRIPTIONS (assoc entries id (hs/weak (rw/origin x))))))

(declare host-call-for!)

(defn ^:no-doc subscribe
  "Join a stream with `:backpressure :subscribers` at its current tail.
   The returned position and its successors share a subscription owned by
   the enclosing task scope. Host subscriptions last until unsubscribe!,
   stream close or world exit.
   Joining skips earlier records and can unblock a full, unobserved stream.
   JVM interruption withdraws a queued subscription. Once it starts,
   the caller receives the result with its interrupt status restored."
  [h]
  (require-body!)
  (admit-kind! h :subscribe)
  (admit-sync! :subscribe h)
  (let [w (world-of h)]
    (host-call-for!
     :subscribe w
     (fn []
       (admit-change! w)
       (when (host-released? w) (throw (released-ex)))
       (let [x (require-row-kind :subscribe (row-of h))
             state (g x rw/X-READ)
             r (processing-run*)]
         (when-not (and (map? state) (not (stream-ended? w x)))
           (throw (invalid-ex :subscribe "subscribe requires an open stream with :backpressure :subscribers")))
         (when (and r (or (not (valid-run)) (comp? (peek-row w (g r rw/R-OF)))))
           (throw (invalid-ex :subscribe "subscribe requires a task or host")))
         (let [owner (when r (current-scope! w r))
               index (gl x rw/VERSION)
               id (alloc-id! w)
               spec (g (row-of (g x rw/X-VALUE)) rw/X-REALIZE)
               tail (new-link! w (conj spec id) nil id)
               member {:owner owner :tail tail :read index}
               p (public-position w tail)]
           (s! (row-of tail) rw/X-PUSH-ORIGIN (rw/origin x))
           (when owner (own-subscription! owner x id))
           (s! x rw/X-READ (-> state (assoc :high index) (assoc-in [:members id] member)))
           (queue-refill! w x)
           (commit! w [:subscribe (id-of x) id (when owner (id-of owner))])
           p))))))

(defn ^:no-doc unsubscribe!
  "End the subscription of any of its positions in this world. Previously
   delivered values are replayable. Returns true only on the first removal."
  [p]
  (admit-kind! p :unsubscribe)
  (admit-sync! :unsubscribe p)
  (let [w (world-of p)]
    (host-call!
     w (fn []
         (admit-change! w)
         (when (host-released? w) (throw (released-ex)))
         (let [link (require-row-kind :unsubscribe (read-view :unsubscribe w p))
               origin (g link rw/X-PUSH-ORIGIN)
               id (nth (g link rw/X-REALIZE) 5 nil)]
           (when-not (and origin (number? id))
             (throw (invalid-ex :unsubscribe "expected a subscription position")))
           (boolean (when (retire-subscription! w origin id)
                      (commit! w [:unsubscribe (id-of origin) id])
                      true)))))))

(defn ^:no-doc ready?
  "Whether position `h` is realized, so awaiting it returns at once. Never
   demands it."
  [h]
  (admit-kind! h :ready?)
  (admit-sync! :ready? h)
  (let [w (world-of h)]
    (host-call! w #(let [x (read-view :ready? w h)]
                     (when-not (link? x) (throw (invalid-ex :ready? "ready? is for positions")))
                     (pos? (gl x rw/VERSION))))))

(defn- row-kind [x]
  (when x
    (cond (task? x) :task (comp? x) :computation (source? x) (rw/kind-names (gl x rw/X-KIND)))))

(defn ^:no-doc handle-kind
  "The kind of `h`'s row as the addressed world sees it: :link, :stream,
   :task, :computation or a source kind (:signal, :cell, :deferred,
   :mailbox, :semaphore). While its creating item is still queued, the kind
   that creation records; nil for an alias of a pending reference. The
   addressed world is the current world, else the handle's own (refused
   with :org.replikativ.spindel.core/released once that completed). A row
   of another world must be one the addressed world inherited, by family
   and fork cut (:org.replikativ.spindel.core/invalid :lineage). It reads,
   without the gate, only facts that never change once the row is bound
   (kind, creator, ID): whether the row is still live there is checked by
   the operation that reads it."
  [h]
  (let [w (or (selected-world) (when (instance? Handle h) (anchor-world h)))
        _ (require-handle :handle-kind w h)
        home (anchor-world h)
        x (aget ^objects (.-cell ^Handle h) 0)]
    (cond
      (nil? w) (throw (released-ex))
      ;; queued: the kind its creation recorded (nil for an alias of a pending ref)
      (identical? w home) (if x (row-kind x) (:kind (aget ^objects (.-cell ^Handle h) 2)))
      (nil? x) (throw (lineage-ex nil))
      :else (row-kind (require-inherited! w (handle-family h) x)))))

(defn ^:no-doc position-id
  "The portable name [stream-id index] of position `h` (C3)."
  [h]
  (admit-kind! h :position-id)
  (admit-sync! :position-id h)
  (let [w (world-of h)]
    (host-call! w #(let [[_ _ _ sid i] (g (require-row-kind :position-id (read-view :position-id w h)) rw/X-REALIZE)] [sid i]))))

(defn- notify-watches!
  "Watch callbacks are host code under the world gate. They have no body or
   finalizer capability, including when a slice performed the write. That
   slice still occupies the world (D0): demand a callback issues is queued
   until it yields (ctx slot 6, `demand!`)."
  [w id ref old new]
  (when-let [callbacks (seq (lt/callbacks (g w rw/W-WATCHES) id))]
    (let [run (processing-run*)
          c (ctx)
          occupied (aget c 6)]
      (remember-slice! c w)
      (set-active! nil)
      (try
        (doseq [[k f] callbacks]
          (try (f k ref old new)
               (catch #?(:clj Throwable :cljs :default) t (report! (str "watch " k) t))))
        (finally (aset c 6 occupied) (set-active! run))))))

(defn- write-row!
  "T2 on the open source row `x` of `w`. Returns the old value for watch
   delivery. `ds` are the write's deltas, nil when unknown (§4.4). `ev`:
   the command probe's evidence (verify mode), for the commit entry."
  ([w x v ds] (write-row! w x v ds nil))
  ([w x v ds ev]
   (let [old (g x rw/X-VALUE)
         ver (inc (gl x rw/VERSION))]
     (s! x rw/X-VALUE v)
     (s! x rw/VERSION ver)
     (log-deltas! x ver ds)
     (let [outs (acopy (g x rw/OUTS))]
       (dotimes [i (acount outs)]
         (let [e (rv w (anth outs i)) k (gl e rw/E-KIND)]
           (cond (== k rw/EK-DEP) (fire-dep! w e)
                 (== k rw/EK-OBSERVE) (deliver-observe! w e)))))
     (probed! w (when-not (gone? w x) (receipt-commit! w [:write (g x rw/ID) [:opaque v]])) ev)
     old)))

(deftype ^:no-doc Refusal [op reason data])
#?(:clj (doseq [v [#'->Refusal]] (alter-meta! v assoc :no-doc true)))

(defn- refused
  "`refuse-command!`, keeping the decision for IAtom interop, which cannot
   return a status: a Refusal of `op` with its reason and diagnostic data."
  [w reason ev item operand op]
  (refuse-command! w reason ev item operand)
  (Refusal. op reason (cond-> {:row (operand-id operand)} ev (assoc :evidence (aget ^objects ev 2)))))

(defn- refusal-ex
  "IAtom interop (§4.4): a refusal decided during the call, as the typed
   condition of its reason."
  [^Refusal r]
  (let [reason (.-reason r)]
    (case reason
      :released (released-ex)
      :released-handle (released-ex "handle released" {:reason :released-handle} nil)
      :sealed (sealed-ex)
      :closed (closed-ex)
      (invalid-ex reason (str (name (.-op r)) ": refused (" (name reason) ")") (assoc (.-data r) :op (.-op r))))))

(defn- write-committed!
  "T2 through `h` on the validated open operand `o`, then its watches: true."
  [w h o ev v ds]
  (let [x (rv w o)]
    (notify-watches! w (g x rw/ID) h (write-row! w x v ds ev) v)
    true))

(defn- write-closed
  "A write refused because operand `o` is closed: a Refusal."
  [w o ev v]
  (refused w :closed ev #(vector :write % [:opaque v]) o :write))

(defn- write-decided
  "The decision of a write through `h` once its probe answered `o` (the
   validated operand, or a refusal reason): true committed, or a Refusal."
  [w h o ev v ds]
  (cond
    (keyword? o) (refused w o ev #(vector :write % [:opaque v]) h :write)
    (closed? (peek-row w o)) (write-closed w o ev v)
    :else (write-committed! w h o ev v ds)))

(defn- write-d*
  "T2 with the write's deltas (nil when unknown): true committed, a Refusal
   decided during this call, nil queued."
  [h v ds]
  (admit-change! (command-world :write h))
  (hgate :write h (world-of h)
         (let [w (processing-world*)
               ev (command-evidence w)]
           (write-decided w h (or (shut-reason w true) (probe w h :write ev)) ev v ds))))

(defn- write-d!
  "T2 with the write's deltas: the command's status (§4.4)."
  [h v ds]
  (let [r (write-d* h v ds)] (if (instance? Refusal r) false r)))

(defn- handle-reset!
  "reset! on a signal or cell (IAtom): the value. A refusal decided during
   the call throws its condition (§4.4); a queued write returns the value
   and is decided as `write!` is (a refused journal entry)."
  [h v]
  (let [r (write-d* h v nil)]
    (if (instance? Refusal r) (throw (refusal-ex r)) v)))

(defn ^:no-doc write!
  "T2: `version += 1`, fire dep edges and deliver observe edges (§4.5.1).
   A plain write carries no deltas. A command (§4.4): true committed, false
   refused (closed, or the world shut), nil queued and not decided during
   this call."
  [h v]
  (write-d! h v nil))

(defn ^:no-doc rerun!
  "§4.1: a write to the rerun source of computation `h` (old `rerun!`,
   `mark-dirty!`). Its next run starts from the body. A live computation is
   invalidated at once (an epoch step, marking its creditors) and runs again
   if demanded; an idle one becomes invalid and runs when next demanded.
   Throws for a bound handle that is not a computation. A host source
   change (T27), refused as `write!` is: before its item, :org.replikativ.spindel.core/sealed in a
   sealed world (C2) and :org.replikativ.spindel.core/released in a released one (T21), also when the
   caller holds the world's gate (an item or callback of it), except a
   run's own slice (Z#40). A command (§4.4): true committed (also with an
   invalidation pending: the effects coalesce), false refused, nil queued
   and not decided during this call. Refused in the item when the seal or
   release landed while it was queued, from a cleanup finalizer too (no
   cleanup exception: it could schedule work after completion), or when an
   unbound handle turns out not to be a computation."
  [h]
  (let [w (command-world :rerun h)]
    (admit-change! w)
    (admit-world! w)
    (hgate :rerun h w
           (let [w (processing-world*)
                 ev (command-evidence w)
                 o (or (shut-reason w false) (probe w h :rerun ev))]
             (if (keyword? o)
               (refuse-command! w o ev #(vector :rerun %) h)
               (let [c (rv w o)]
                 (if (g c rw/C-IDLE)
                   (s! c rw/C-VALIDITY :invalid)
                   (do (s! c rw/C-EPOCH (inc (gl c rw/C-EPOCH)))
                       (s! c rw/C-RESTART true)
                       (mark-from! w c)
                       (maybe-schedule! w c)))
                 (probed! w (receipt-commit! w [:rerun (g c rw/ID)]) ev)
                 true))))))

(defn- calling-frame
  "Marks the caller of a host operation while it is in the call, so its item
   can tell whether it runs for a caller still waiting on it, and leave a
   refusal for it (`shut-roots!`)."
  []
  (volatile! #?(:clj (Thread/currentThread) :cljs true)))

(defn- in-calling-frame? [m]
  #?(:clj (identical? @m (Thread/currentThread)) :cljs (true? @m)))

(defn- leave-calling-frame!
  "Ends the call marked `m`; a refusal its item left stays for `refused!`."
  [m]
  (when (in-calling-frame? m) (vreset! m nil))
  nil)

(defn- refused!
  "After `leave-calling-frame!`: throws the refusal the item of the call
   marked `m` left for its caller, if any."
  [m]
  (when-let [e @m] (throw e)))

(defn- shut-roots!
  "T21/Z#40/Z#68: a released world takes no new root. Host items are refused
   at ingress, but a cleanup slice may still run host operations of its own
   world (Z#40: write, deliver, post, release, close); an observe or a pin
   from there would add a root after T21 revoked them, and a computation it
   demands could run after the world completed. The refusal reaches a
   caller still in the operation (`m`, its calling frame): the item leaves
   it in `m` (`:refused`) and the caller throws it once the item returned
   (`refused!`). Thrown in the item, it would be lost when the caller's own
   thread processes the item in a turn, where a throw is isolated. An item
   admitted before T21 but processed after it, after its caller returned or
   in a turn another thread drains, is revoked as T21 revokes roots instead
   (`:revoked`): its observe callback receives :org.replikativ.spindel.core/released, its pin is
   dropped."
  [w m]
  (when (g w rw/W-RELEASED)
    (if (in-calling-frame? m)
      (do (vreset! m (released-ex)) :refused)
      :revoked)))

(defn- item-operand
  "§5.0: a queued registration's operand, resolved once in its item: its
   row, or nil when its creation was refused or its handle object let go
   since the call (the caller routes the release refusal)."
  [h]
  (when (nil? (creation-state h))
    (try (row-of h)
         (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
           (if (hs/condition? e :released) nil (throw e))))))

(defn- item-view
  "§5.0: a queued read's operand, resolved once in its item and read-only
   (SF4): [row view], or nil when its creation was refused or its handle
   object let go since the call, also while its alias acquires (A4) or its
   row is viewed."
  [w h]
  (when (nil? (creation-state h))
    (try (when-let [x (handle-row w h)]
           (admit-alias! w h x)
           [x (unremoved-row w (peek-row w x))])
         (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
           (if (hs/condition? e :released) nil (throw e))))))

(defn- release-refusal!
  "§5.0: a registration's release refusal, decided in its item: thrown to a
   caller still in the call (`refused!`), else delivered to its claimed
   callback once."
  [w m cb]
  (if (in-calling-frame? m)
    (vreset! m (released-ex))
    (aadd! (g w rw/W-CALLBACKS) [cb [(released-ex) true]])))

(defn ^:no-doc observe!
  "T8: `cb` receives (value err?) with its newest pending result. Returns an
   unobserve fn: after it returns no delivery starts; one already claimed
   may still finish (§4.3). A release this call observes on its own thread
   throws :org.replikativ.spindel.core/released; one decided by another
   thread or after the return reaches `cb` as (cb e true). `cb` runs under
   the gate, while the world is processing (H3): it must not block (B7;
   spec §5.0, callback threads)."
  [h cb]
  (require-handle :observe h)
  (refuse-refused! h)
  (let [w (world-of h)
        ev (volatile! nil)
        m (calling-frame)
        live (hs/flag true)
        cb (claimed live cb false)]
    (when-not (g w rw/W-RELEASED) (require-body!))
    ;; T21 first: a released (E4-discarded) instance refuses with :org.replikativ.spindel.core/released
    (when (and (g w rw/W-UNBORN) (not (g w rw/W-RELEASED))) (throw (unborn-ex)))
    (admit-change! w)
    (try
      (hgate :observe h w
             (case (shut-roots! w m)
               :refused nil
               :revoked (aadd! (g w rw/W-CALLBACKS) [cb [(released-ex) true]])
               ;; withdrawn before the edge exists (the withdrawal ran
               ;; first, inline): nothing is installed
               (when (hs/flag? live)
                 ;; §5.0: the operand resolved once
                 (let [d (item-operand h)]
                   (cond
                     ;; refused or let go since the call
                     (nil? d) (release-refusal! w m cb)
                     ;; C2: sealed meanwhile (admitted before the seal)
                     (host-sealed? w)
                     (aadd! (g w rw/W-CALLBACKS) [cb [(sealed-ex) true]])
                     ;; a stream is read through its positions (as value-async, C0)
                     (stream? d)
                     (aadd! (g w rw/W-CALLBACKS) [cb [(stream-ex) true]])
                     :else
                     (let [e (link-host-demand! w rw/EK-OBSERVE cb d)]
                       (vreset! ev e)
                       (deliver-observe! w e)
                       (commit! w [:observe (g d rw/ID) [:opaque cb] (g e rw/ID)])
                       (demand! w d)))))))
      (finally (leave-calling-frame! m)))
    (refused! m)
    (fn []
      (hs/flag-set! live false)
      (withdraw!
       (fn []
         (hgate nil h w
                (when-let [e @ev]
                  (when (linked? w e)
                    (unlink! w e)
                    (commit! w [:unobserve (g e rw/ID)]))))))
      nil)))

(defn ^:no-doc pin!
  "T20: a row is a root while its pin count is positive (Z#16)."
  [h]
  (admit-kind! h :pin)
  (refuse-refused! h)
  (when-not (g (world-of h) rw/W-RELEASED) (require-body!))
  (let [m (calling-frame)]
    (try
      (hgate :pin h (world-of h)
             (when-not (shut-roots! (processing-world*) m)
               ;; §5.0: resolved once; refused or let go since the call: dropped
               (when-let [x (item-operand h)]
                 (let [w (processing-world*)]
                   (if-not (kind-ok? x :pin)
                     (refuse! w [:pin (g x rw/ID)])
                     (let [pins (g w rw/W-PINS)
                           n (long (or (second (hs/mget pins (id-of x))) 0))]
                       (hs/mput! pins (id-of x) [x (inc n)])
                       (ref-inc! x)
                       (commit! w [:pin (g x rw/ID)])))))))
      (finally (leave-calling-frame! m)))
    (refused! m))
  h)

(defn ^:no-doc unpin! [h]
  (require-handle :unpin h)
  (refuse-refused! h)
  (hgate :unpin h (world-of h)
         ;; §5.0: resolved once; a queued unpin whose operand was refused or
         ;; let go meanwhile is a no-op
         (when-let [x (item-operand h)]
           (let [w (processing-world*)
                 pins (g w rw/W-PINS)
                 n (long (or (second (hs/mget pins (id-of x))) 0))]
             (if (zero? n)
               (refuse! w [:unpin (g x rw/ID)])
               (do (if (== n 1) (hs/mdel! pins (id-of x)) (hs/mput! pins (id-of x) [x (dec n)]))
                   (ref-dec! w x)
                   (commit! w [:unpin (g x rw/ID)]))))))
  h)

(defn ^:no-doc release!
  "T19 by hand (A2, A3): invalidates this handle object, in every world
   (later operations through it fail :org.replikativ.spindel.core/released; a second call does
   nothing). For an own row's alias in its creating world it also spends
   the alias's join; when every alias that joined the generation was
   released, the generation ends: T19 in that world, through its ingress
   (never charged to another world's slice). An inherited row's alias
   carries nothing."
  [h]
  (when-not (instance? Handle h) (throw (wrong-kind :release-handle :handle (input-kind h))))
  ;; the family, then the slot (a second release in its family does
  ;; nothing, also once its world completed), then the world
  (admit-family! :release-handle h)
  (when-not (released-handle? h)
    ;; T21: a released world's handles are released (a finalizer of its own
    ;; may still release, Z#40). §5.0: a refused creation's handle (T21, for
    ;; good) is flipped without reaching its world, which may have
    ;; completed: it carries nothing
    (when-not (= :refused (creation-state h))
      (let [w (world-of h)]
        (when (host-released? w) (throw (released-ex)))
        ;; from another world's slice: the row must be in that world's lineage
        (when-not (or (released-handle? h) (identical? w (anchor-world h))) (handle-row w h))))
    (let [^objects cell (.-cell ^Handle h)
          fam (handle-family h)
          ;; verify mode: the flip's stamp (§4.4), from the counter the
          ;; command probe stamps its snapshot from, under the same monitor
          st (when (:stamps fam) (object-array 1))
          prev (rw/locking-row cell
                               (let [slot (aget cell 3)]
                                 (when-not (identical? released-slot slot)
                                   (aset cell 3 released-slot)
                                   (when st (aset st 0 (verify-stamp! fam)))
                                   slot)))]
      ;; recorded through the handle's family, never its world: completion
      ;; may let go of the anchor after the flip, and the flip still happened
      (when-let [stamp (some-> st (aget 0))]
        (handle-event! fam [:h-release (intern-handle! fam h) stamp]))
      ;; a carrier (an inherited alias has none, an unbound one joined none)
      (when (and prev (not (identical? prev unbound-slot)))
        (let [gen (carrier-gen prev)]
          (when (gen-spend! gen)
            (when-let [w (hs/deref-weak (aget ^objects gen 1))]
              ;; T21 revoked the counts of a released world
              (when-not (g w rw/W-RELEASED)
                (if (identical? w (world-of h))
                  ;; T19 by hand: an item of the world (inline in its slice)
                  (try (host! w #(gen-drop! w gen))
                       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
                         (when-not (hs/condition? e :released) (throw e))))
                  ;; from another world's slice (a copied body): accounted in
                  ;; the creating world through its ordered ingress, not as
                  ;; an admission of either world
                  (internal! w #(gen-drop! w gen))))))))))
  nil)

(defn ^:no-doc cancel-task!
  "T14 from the host on a task."
  [h]
  (admit-kind! h :cancel-task)
  (refuse-refused! h)
  (hgate :cancel-task h (world-of h)
         ;; §5.0: resolved once; a queued cancel whose operand was refused or
         ;; let go meanwhile is a no-op
         (when-let [x (item-operand h)]
           (let [k (require-row-kind :cancel-task x) w (processing-world*)]
             (if-let [r (let [r (rv w (g k rw/K-RUN))] (when (and r (not (g r rw/R-SLICE))) r))]
               (do (cancel! w r :org.replikativ.spindel.core/cancelled)
                   (commit! w [:cancel (g r rw/ID)]))
               (refuse! w [:cancel (g k rw/ID)])))))
  nil)

(defn ^:no-doc fork-local?
  "Whether the task of handle `h` is fork-local (Z#77; `task-with`)."
  [h]
  (admit-kind! h :fork-local?)
  (admit-sync! :fork-local? h)
  (let [w (world-of h)] (host-call! w #(boolean (g (require-row-kind :fork-local? (read-view :fork-local? w h)) rw/K-LOCAL)))))

(defn- holding-gate?
  "This thread is processing a world (a slice, a host item or a callback)."
  []
  (when-let [c (processing-world*)] (hs/held? (g c rw/W-LOCK))))

(defn ^:no-doc in-dispatch?
  "Whether this thread is inside engine dispatch (§5.0): it holds a gate,
   or runs user code the engine invoked (an after-gate action, a callback,
   an op start, a cancel hook, a cleanup withdrawal, or code running
   synchronously inside one). Such a thread is not a synchronous caller:
   it must not wait for host progress."
  []
  (boolean (or (holding-gate?) (pos? (long (aget (ctx) ctx-depth))))))

(defn ^:no-doc after-gate!
  "Runs user code `f` (no arguments) outside any gate: on a thread holding
   a gate it is an after-gate action of the innermost enclosing gate (an
   `EngineAfter` stays in the engine lane), never run under that gate;
   otherwise it runs now, synchronously on the calling thread, inside
   engine dispatch (`dispatching`). Spec §5.0: every immediate delivery of
   a registration (a user callback or hook due when it is registered) goes
   through here."
  [f]
  (if (holding-gate?)
    (aadd! (g (processing-world*) rw/W-AFTER) f)
    (dispatching f)))

(def ^:private census-row-kinds
  {rw/T-SCOPE :scope
   rw/T-COMP :computation
   rw/T-TASK :task
   rw/T-RUN :run
   rw/T-SOURCE :source
   rw/T-EDGE :edge
   rw/T-ACT :activation
   rw/T-RES :resource
   rw/T-ROUTER :router})

(defn- token-index
  "The owner-side MVCC index (§8.1 token end): its fork cells, the rows they
   list and the versions those rows hold. `:listed` is at most `:versions`
   plus the entries of ended cells whose prune is still queued."
  [w]
  (let [l (g w rw/W-TOKENS)
        cells (if l (acount l) 0)
        rows (hs/imap)
        listed (loop [i 0 n 0]
                 (if (< i cells)
                   (let [^objects c (anth l i)
                         m (aget c 2)]
                     (when m (doseq [r (hs/mkeys m)] (hs/mput! rows r true)))
                     (recur (inc i) (+ n (long (if m (hs/msize m) 0)))))
                   n))]
    {:cells cells
     :listed listed
     :versions (reduce + 0 (map #(count (rw/versions %)) (hs/mkeys rows)))}))

(defn- census-under-gate [w]
  (let [[counts handles inherited]
        (when-let [reg (g w rw/W-REG)]
          (reduce (fn [[counts handles inherited] row]
                    (let [kind (census-row-kinds (gl row rw/TYPE))
                          debtor? (#{:computation :task :source} kind)
                          inh? (and debtor? (inherited-row? w row))]
                      [(update counts kind (fnil inc 0))
                       ;; an inherited row's count is frozen at the cut, not an allowance here
                       (if (and debtor? (not inh?)) (+ handles (gl row rw/HANDLES)) handles)
                       (if inh? (update inherited kind (fnil inc 0)) inherited)]))
                  [{} 0 {}] (hs/mvals reg)))
        versions (token-index w)
        {:keys [worlds watch-index]} (lt/census (g w rw/W-FAMILY) (g w rw/W-WATCHES) nil)]
    {:worlds worlds
     :runs (gl w rw/W-RUNS)
     :pins (hs/msize (g w rw/W-PINS))
     :watches watch-index
     :token-index versions
     :handles handles
     :rows-by-kind counts
     ;; fork = snapshot storage (§11 of the design note): the inherited rows
     ;; (registry modes), this world's copies and merge bases, the versions
     ;; it saved for its live forks, and its lineage
     :inherited-rows-by-kind inherited
     :copies (count (g w rw/W-FWD))
     :merge-bases (count (g w rw/W-MBASE))
     :saved-versions (:versions versions)
     :lineage-depth (count (g w rw/W-LINEAGE))
     :complete? (announced? w)}))

(defn ^:no-doc census*
  "Gate access for diagnostics/census, including during and after release."
  [w]
  (require-world :census w)
  (let [lk (g w rw/W-LOCK)]
    (cond
      (and (identical? w (processing-world*)) (hs/held? lk)) (census-under-gate w)
      (holding-gate?) (throw (invalid-ex :host-call "census while processing another world (B7)"
                                         (assoc (world-context w) :op :census)))
      :else (do (hs/lock! lk)
                (try (census-under-gate w)
                     (finally (unlock-gate! w lk)))))))

(defn- admit-host-domain! [w deferred?]
  (when (or deferred? (not (identical? w (processing-world*)))) (require-body!)))

#?(:cljs
   (defn- not-synchronous [op]
     (invalid-ex :not-synchronous (str (name op) ": the world cannot answer synchronously; f did not run")
                 {:op op})))

#?(:clj
   (defn- subscription-reply! [w f]
     ;; An ordinary interrupted host call can abandon its reply. Here the
     ;; reply is the only capability for retiring a host subscription.
     (let [pending (hs/flag true)
           reply (java.util.concurrent.CompletableFuture.)]
       (ingress* w #(when (hs/flag-cas! pending true false)
                      (.complete reply (try [ok-tag (f)] (catch Throwable t [threw-tag t])))) true)
       (tagged-result
        (try (.get reply)
             (catch InterruptedException e
               (when (hs/flag-cas! pending true false) (throw e))
               (try (.join reply)
                    (finally (.interrupt (Thread/currentThread))))))))))

(defn- host-call-for!
  [op w f]
  (require-world op w)
  (admit-host-domain! w false)
  (cond
    (and (identical? w (processing-world*)) (hs/held? (g w rw/W-LOCK))) (f)
    (holding-gate?)
    (throw (invalid-ex :host-call "host-call! while processing another world (B7): use send-world!"
                       (world-context w)))
    #?@(:clj [(= op :subscribe) (subscription-reply! w f)])
    :else
    ;; the reply is tagged (§2.4): a nil or false value or throw survives
    #?(:clj (let [p (promise)]
              (ingress* w #(deliver p (try [ok-tag (f)] (catch Throwable t [threw-tag t]))) true)
              (tagged-result @p))
       :cljs (do
               ;; §5.0: T21 first (a released world is :org.replikativ.spindel.core/released, also
               ;; when it is not inline); then §2.4: a world that cannot
               ;; answer synchronously refuses before submission
               (admit-world! w)
               (when-not (g w rw/W-INLINE) (throw (not-synchronous op)))
               ;; a one-shot open token: a turn that missed the wrapper
               ;; leaves it open, the caller closes it, and the wrapper,
               ;; run later, does nothing (one thread: no race)
               (let [box (volatile! call-open)]
                 (ingress* w #(when (identical? call-open @box)
                                (vreset! box (try [ok-tag (f)] (catch :default t [threw-tag t]))))
                           true)
                 (let [r @box]
                   (if (identical? call-open r)
                     (do (vreset! box nil) (throw (not-synchronous op)))
                     (tagged-result r))))))))

(defn ^:no-doc host-call!
  "R5: runs `(f)` as a host item of `w` and returns its value, or rethrows
   its throw (nil and false included). Inside `w` (its slice, item or
   callback) it runs at once. Elsewhere the JVM caller waits outside the
   gate; a thread processing another world may not wait (B7: use
   send-world!), and an interrupt ends the wait while the item still runs
   later. On CLJS the call answers or never runs `f` (§2.4): a world that
   is not inline throws :org.replikativ.spindel.core/invalid
   :not-synchronous before submission, and a call whose item the turn
   missed (a backlog) withdraws it and throws the same; `f` never ran."
  [w f]
  (host-call-for! :host-call w f))

(declare current-world)

;; ---------------------------------------------------------------------------
;; §5.0 composites: the operand checks at a composite's public entry

(defn- creating-world?
  "S5: whether `w` is the world creating pending `h` (the registry's fixed
   creator ID): the only world that will have its row."
  [w h]
  (= (aget ^objects (:pending (aget ^objects (.-cell ^Handle h) 2)) 4) (g w rw/ID)))

(defn- await-creation!
  "§5.0: a free caller's barrier on pending `h`: a no-op `host-call!` item
   of its home queued behind the creation (H1; on CLJS
   :org.replikativ.spindel.core/released, or :not-synchronous for a world
   that is not inline or a turn that misses the item), then the decided
   operand is checked again: refused or let go meanwhile is
   :org.replikativ.spindel.core/released."
  [h]
  (host-call! (or (anchor-world h) (throw (released-ex))) (fn [] nil))
  (when (or (creation-state h) (released-handle? h)) (throw (released-ex))))

(defn ^:no-doc preflight-operands!
  "§5.0, a constructing composite's user operands at its public entry,
   before any coercion, tagging or allocation. Every handle among `xs` is
   checked first (a handle of the family, not let go, its creation not
   refused: :org.replikativ.spindel.core/released); a pending one is refused in a body (:unbound),
   in a creation world `t` other than its home (:lineage) and on a thread
   holding any gate (B7). A free caller then waits for each pending
   creation: a no-op `host-call!` item of its home queues behind it (H1;
   on CLJS :org.replikativ.spindel.core/released, or :not-synchronous for a world that is not inline
   or a turn that misses the item, nothing allocated), and the decided
   operand is checked again. Returns the operands' kinds (`handle-kind`,
   nil for a value that is not a handle), resolved once all are bound."
  ([op xs] (preflight-operands! op (current-world) xs))
  ([op t xs]
   (let [hs (filterv #(instance? Handle %) xs)
         pending (filterv (fn [h]
                            (require-handle op t h)
                            (case (creation-state h)
                              nil false
                              :refused (throw (released-ex))
                              :pending (cond (processing-run*) (throw (unbound-ex op))
                                             (and t (not (creating-world? t h))) (throw (lineage-ex nil))
                                             (holding-gate?) (throw (b7-ex op))
                                             :else true)))
                          hs)]
     (doseq [h pending] (await-creation! h))
     ;; the kinds as `t` sees them (its lineage), not the handle's own world
     (mapv #(when (instance? Handle %) (if t (binding [*world* t] (handle-kind %)) (handle-kind %))) xs))))

(defn ^:no-doc admit-sequence-operand!
  "§5.0, unary `sequence` of handle `h`, before its kind is dispatched on:
   a handle of the family of the selected world `t`, not let go, its
   creation not refused (:org.replikativ.spindel.core/released). An alias
   whose kind is not known yet (pending) is then a composite operand in
   `t` (`preflight-operands!`: a body :unbound, another world :lineage, a
   gate B7, a free caller waits). A position, queued or not, takes no wait
   (it is its own sequence)."
  [t h]
  (require-handle :sequence t h)
  (case (creation-state h)
    nil nil
    :refused (throw (released-ex))
    :pending (when (nil? (:kind (aget ^objects (.-cell ^Handle h) 2)))
               (preflight-operands! :sequence t [h])))
  h)

(defn ^:no-doc admit-observation!
  "§5.0, `render!` (a registration composite) at its entry, before any
   aliasing or allocation: root `h` against the requested world `w` (a
   handle of its family, not let go, its creation not refused: :org.replikativ.spindel.core/released;
   pending: a body :unbound, `w` other than its home :lineage; bound: a row
   `w` has, else :lineage), then `w`'s admission for an observation: a
   released world takes no new root, also from its own cleanup slice
   (`shut-roots!`), and a sealed one none from the host (C2). Its
   registration item keeps these checks for refusals decided later."
  [op w h]
  (require-handle op w h)
  (case (creation-state h)
    nil (handle-row w h)
    :refused (throw (released-ex))
    :pending (cond (processing-run*) (throw (unbound-ex op))
                   (not (creating-world? w h)) (throw (lineage-ex nil))))
  (admit-world! w)
  (when (g w rw/W-RELEASED) (throw (released-ex)))
  (when (host-sealed? w) (throw (sealed-ex)))
  h)

(defn- enqueue-world-item! [w f admitted]
  ;; The finish reservation spans the release check and the enqueue (H2).
  ;; Record admission before releasing it, since unreserve! may dispatch.
  #?(:clj (let [r (not (hs/held? (g w rw/W-LOCK)))]
            (when r (when-not (hs/submit-enter! (g w rw/W-SUBMITTING)) (throw (released-ex))))
            (try (when (g w rw/W-RELEASED) (throw (released-ex)))
                 (when (g w rw/W-SHUT) (throw (shut-ex w)))
                 (hs/mpsc-add! (g w rw/W-INGRESS) f)
                 (when admitted (vreset! admitted true))
                 (finally (when r (unreserve! w)))))
     :cljs (do (when (g w rw/W-RELEASED) (throw (released-ex)))
               (when (g w rw/W-SHUT) (throw (shut-ex w)))
               (hs/mpsc-add! (g w rw/W-INGRESS) f)
               (when admitted (vreset! admitted true)))))

(defn- send-world-item! [w f admitted]
  (enqueue-world-item! w f admitted)
  (if (holding-gate?)
    (when-not (identical? w (processing-world*)) (aadd! (g (processing-world*) rw/W-AFTER) w))
    (handoff! w))
  nil)

(defn ^:no-doc send-world!
  "R5: enqueues `(f)` as a host item of `w` and returns nil. Usable from a
   body or callback of another world: the item is only scheduled after the
   current gate is left, so no thread processes two worlds at once."
  [w f]
  (require-world :send-world w)
  (admit-host-domain! w true)
  (send-world-item! w f nil))

(defn- offer-item! [w ^Handle h v]
  (let [x (aget ^objects (.-cell h) 0)]
    (if (and x (mailbox? x))
      (post-status! w h v)
      (append-item! w h v nil identity))))

(defn- offer-now! [w h v]
  (prohibit-initializer-reentry!)
  (let [lk (g w rw/W-LOCK)]
    (admit-host-domain! w false)
    (or (shut-reason w true)
        (cond
          (and (identical? w (processing-world*)) (hs/held? lk))
          (if (pending-unbound? h) :busy (offer-item! w h v))

          (or (holding-gate?) (not (g w rw/W-INLINE))
              #?(:clj (not (inline-turns?)) :cljs false)
              (not (hs/try-lock! lk)))
          :busy

          ;; The empty ingress check is the admission cut. The command
          ;; stays ahead of concurrent later enqueues until we unlock.
          (or (pending-unbound? h) (not (hs/mpsc-empty? (ingress w))))
          (do (isolated! "offer handoff" #(unlock-gate! w lk)) :busy)

          :else
          (let [prev (enter-world! w)]
            (try
              (refuse-frozen! w)
              (or (shut-reason w true)
                  (when (g w rw/W-SHUT) :released)
                  (let [status (run-inline-item! w #(offer-item! w h v))]
                    (end-turn! w false)
                    status))
              (finally (isolated! "offer handoff" #(unlock-gate! w lk prev)))))))))

(defn ^:no-doc offer!
  "Attempts a mailbox put or stream append in this call. Returns :accepted
   once committed, :full or :closed when refused, or :busy when the world
   cannot decide immediately. A :busy result leaves no queued command.
   Other command refusals, such as :released and :sealed, return their
   reason. Invalid caller operands throw."
  [h v]
  (offer-now! (command-world :offer h) h v))

(deftype ^:no-doc SendReceipt [state]
  #?@(:clj [clojure.lang.IDeref (deref [_] (if-let [result (:result @state)] (tagged-result result) :pending))]
      :cljs [IDeref (-deref [_] (if-let [result (:result @state)] (tagged-result result) :pending))]))

#?(:clj (ns-unmap *ns* '->SendReceipt))

(defn- notify-receipt! [cb [tag v]]
  (isolated! "send receipt observer" #(cb v (identical? tag threw-tag))))

(defn- settle-receipt! [state result]
  (let [[before _] (reset-vals! state {:result result})]
    (when-let [callbacks (seq (:callbacks before))]
      (after-gate! #(doseq [cb callbacks] (notify-receipt! cb result))))))

(defn ^:no-doc on-receipt
  "Calls (cb outcome failed?) once when a `submit!` receipt settles.
   Called outside any world gate, including for an already-settled receipt.
   Returns the receipt. Unexpected errors are delivered with failed? true."
  [^SendReceipt receipt cb]
  (prohibit-initializer-reentry!)
  (when-not (and (instance? SendReceipt receipt) (ifn? cb))
    (throw (invalid-ex :on-receipt "on-receipt requires a send receipt and a callback")))
  (let [state (.-state receipt)
        [before _] (swap-vals! state #(if (:result %) % (update % :callbacks conj cb)))]
    (when-let [result (:result before)]
      (after-gate! #(notify-receipt! cb result))))
  receipt)

(defn ^:no-doc submit!
  "Submits one mailbox put or stream append to the world's ingress and
   returns a host-local receipt. A receipt observes only the submission
   to this world, even when shared with a fork. The item attempts admission once when it runs and
   settles to an offer status, including :full, :closed, :released or
   :sealed. Deref polls the receipt (:pending until decided) and rethrows
   unexpected errors. Use `on-receipt` to receive the result asynchronously."
  [h v]
  (let [w (command-world :offer h)
        state (clojure.core/atom {:callbacks []})
        receipt (SendReceipt. state)
        admitted (volatile! false)]
    (admit-host-domain! w true)
    (try
      (send-world-item!
       w
       #(settle-receipt! state
                         (try [ok-tag (offer-item! w h v)]
                              (catch #?(:clj Throwable :cljs :default) e [threw-tag e])))
       admitted)
      (catch #?(:clj Throwable :cljs :default) e
        (cond
          ;; Handoff can fail after enqueue. The item owns its outcome now.
          @admitted (report! "send receipt handoff" e)
          (hs/condition? e :released) (settle-receipt! state [ok-tag :released])
          :else (throw e))))
    receipt))

;; ---------------------------------------------------------------------------
;; Routers (§4.3, Q11): `pub` creates a router row R in one item, with its
;; control stream, its terminal link T and its worker task, and a close
;; obligation that settles R's streams, T and pending replies exactly once
;; per world copy, at the worker's end (T12), its cancellation (T14) or its
;; scope's close (T16), in phase :live or :release (W-PHASE).

(deftype ^:no-doc Router [family ^objects anchor creator ^objects cell])
;; The value `pub` returns: it holds no row of its own, only the family, the
;; home's clearable anchor, the creating world's ID and a cell [state id
;; carrier t] under its monitor: :pending until the creation item moves it
;; once, to :published (R's ID, an allowance in R's generation and R's T) or
;; :refused (T21). The allowance and T are held only by `Router`s (and the
;; items deciding an admitted `sub`): W-ROUTERS is a lookup index, and a
;; terminal R holds T weakly, so no payload of T that holds a `Router` keeps
;; R's allowance alive from the world.
#?(:clj (ns-unmap 'org.replikativ.spindel.impl.engine '->Router))

(def ^:private ^:const ROUTER-SITE -3)   ; a creation site of its own (§5.2), never a macro's

(defn ^:no-doc router? [x] (instance? Router x))

(defn- router-cell
  "[state id] of `rt`, read under its monitor."
  [^Router rt]
  (let [^objects cell (.-cell rt)]
    (rw/locking-row cell [(aget cell 0) (aget cell 1)])))

(defn- weak-ref? [x]
  #?(:clj (instance? java.lang.ref.WeakReference x)
     :cljs (and (exists? js/WeakRef) (instance? js/WeakRef x))))

(defn- router-t
  "R's T as `w` sees it: held strongly while R's obligation is registered,
   weakly once R is terminal (a `Router` pins it); nil once collected."
  [w x]
  (when-let [t (g x rw/RT-T)]
    (when-let [t (if (weak-ref? t) (hs/deref-weak t) t)] (rv w t))))

(defn- weaken-t!
  "R is terminal: it holds T weakly from here on (where the host has weak
   references), so T's payload cannot pin R's allowance through W-ROUTERS."
  [x]
  (let [t (g x rw/RT-T)]
    (when (and t (not (weak-ref? t)))
      (s! x rw/RT-T (or (hs/weak (rw/origin t)) t)))))

(defn- router-refused! [^Router rt]
  (let [^objects cell (.-cell rt)]
    (rw/locking-row cell (aset cell 0 :refused))))

(defn- router-of
  "R of ID `rid` as `w` sees it (W-ROUTERS), for writing; nil once removed."
  [w rid]
  (when-let [x (get (g w rw/W-ROUTERS) rid)] (rv w x)))

(defn- router-stream!
  "A stream owned by router `rid` (§5.2): never in a scope's sources (no
   scope close ends it), retained by R until the transition."
  [w rid]
  (let [x (new-source! w rw/SRC-STREAM nil rid 0 0)
        sid (id-of x)]
    (s! x rw/HANDLES 0)
    (s! x rw/X-VALUE (new-link! w [nil nil nil (stream-id w sid) 0] nil (inc sid)))
    (ref-inc! x)
    x))

(defn- terminal-link!
  "An unrealized push link of the root scope with no handle: R's T (the
   caller counts R's edge), or a sub's sealed link. Its aliases hold it."
  [w]
  (let [id (alloc-id! w)
        x (new-source! w rw/SRC-LINK nil (rv w (g w rw/W-ROOT)) 0 0 id)]
    (s! x rw/X-REALIZE [nil nil nil (stream-id w id) 0])
    (s! x rw/HANDLES 0)
    x))

(defn- fresh-alias!
  "A fresh public alias of link `x` that holds its own allowance at once,
   so it keeps `x` after R is gone: an own row's alias starts a generation
   of its own (+1 handle, whatever generations live), so the count is a
   function of the state; an inherited row's carries nothing, and so does
   one on a released world (the model's `alias-count`: none is reached, T21's
   sweep leaves no obligation to run; formal/docs/readings.md R-RT-6)."
  [w x]
  (if (and (own-row? w x) (not (g w rw/W-RELEASED)))
    (let [h (new-handle w x)
          x (rv w x)]
      (s! x rw/HANDLES (inc (gl x rw/HANDLES)))
      (aset ^objects (.-cell ^Handle h) 3 (new-gen! w x 1))
      h)
    (new-handle w (rw/origin x))))

(defn- settle-reply!
  "Delivers reply deferred `d` (a row of `w`) with `v`, inside the caller's
   item (the `deliver` body, without its own commit)."
  [w d v]
  (s! d rw/X-VALUE v)
  (s! d rw/VERSION 1)
  (settle! w d))

(defn- router-close!
  "The tagged internal close (§4.3) of stream `x`: its tail ends with the end
   (`fail?` false) or with the failure `o`. The tag is never inferred from
   `o`, so a CLJS nil throw stays a failure (the public close reads nil as
   the end)."
  [w x fail? o]
  (when (g x rw/X-OPEN)
    (let [t (row-of (g x rw/X-VALUE))]
      (when (zero? (gl t rw/VERSION))
        (realize! w t (when fail? (Failure. o)))))
    (s! x rw/X-OPEN false)
    (settle! w x)))

(defn- router-append!
  "Appends `v` to router stream `x` (the `append` body, without its commit):
   the new tail's handle."
  [w x v]
  (append-link! w x v))

(defn- router-transition!
  "§5, the close obligation of router `x` (any reference), once per world
   copy, inside the enclosing transition (no commit of its own): the state;
   the tagged close of the control stream, then of the topics in ascending
   ID; T realized (tag 0 or 2), and held weakly from here on; in phase
   :live a fresh alias of T to each pending reply, in FIFO order (nothing
   in :release); the unregistration; then R lets go of everything but its
   state and T. Verify mode records the supply for the enclosing item's
   entry (W-SUPPLY). An unborn world executes no obligation: one raised
   while it is unborn is owed (W-OWED; R stays :running), runs at its
   activation (`run-owed!`) and is dropped at its discard (E4, phase
   :discard)."
  [w x0 tag o]
  (when-let [x (pk w x0)]
    (when (and (= :running (g x rw/RT-STATE)) (g w rw/W-UNBORN) (not= :discard (g w rw/W-PHASE)))
      ;; the registration moves to W-OWED: its scope may go (the model's
      ;; subtree emptiness reads no registration); the obligation's edge stays
      (when-let [s (rv w (g x rw/RT-SCOPE))]
        (s! s rw/S-OBLIG (not-empty (dissoc (g s rw/S-OBLIG) (id-of x)))))
      (s! w rw/W-OWED (assoc (or (g w rw/W-OWED) (sorted-map)) (id-of x) x0)))
    (when (and (= :running (g x rw/RT-STATE)) (not (g w rw/W-UNBORN)) (not= :discard (g w rw/W-PHASE)))
      (let [x (rv w x0)
            fail? (not= :ended tag)
            live? (not= :release (g w rw/W-PHASE))
            log? (logging? w)
            close (fn [s0]
                    (let [s (rv w s0)]
                      (router-close! w s fail? o)
                      (s! s rw/OWNER nil)
                      (ref-dec! w s)))
            t (router-t w x)
            aliases (when log? (volatile! []))]
        (s! x rw/RT-STATE tag)
        (s! w rw/W-RUNNING (not-empty (disj (g w rw/W-RUNNING) (id-of x))))
        (close (g x rw/RT-CTL))
        (doseq [s (g x rw/RT-STREAMS)] (close s))
        (realize! w t (when fail? (Failure. o)))
        (weaken-t! x)
        (doseq [d0 (g x rw/RT-PENDING)]
          (let [d (rv w d0)]
            (when live?
              (let [a (fresh-alias! w t)]
                (settle-reply! w d a)
                (when log? (vswap! aliases conj a))))
            (ref-dec! w d)))
        (when-let [s (rv w (g x rw/RT-SCOPE))]
          (s! s rw/S-OBLIG (not-empty (dissoc (g s rw/S-OBLIG) (id-of x)))))
        (when-let [k (rv w (g x rw/RT-WORKER))] (s! k rw/K-ROUTER nil))
        (doseq [i [rw/RT-SCOPE rw/RT-WORKER rw/RT-STAGED rw/RT-CTL rw/RT-TOPICS rw/RT-STREAMS rw/RT-PENDING]] (s! x i nil))
        (when log?
          (s! w rw/W-SUPPLY (conj (or (g w rw/W-SUPPLY) [])
                                  [(id-of x) tag [:opaque o] [:opaque-seq @aliases]])))
        ;; the obligation's edge goes last: R may now be Rule R work
        (ref-dec! w x)))))

(defn- router-backstop!
  "§5 (c), T16: the obligations of scope `s` still registered after its
   tasks were cancelled, in ascending router ID."
  [w s]
  (when-let [m (g s rw/S-OBLIG)]
    (doseq [rid (sort (keys m))]
      (router-transition! w (get m rid) :cancelled (cancelled-ex :org.replikativ.spindel.core/cancelled)))))

(defn- router-sweep!
  "§5, T21, the end of the wind-down: the obligation of every router still
   running, `:cancelled` in phase :release, in ascending router ID (the
   model's `oblig-sweep`; W-RUNNING, so no terminal router is visited).
   On reachable states none is left: the
   wind-down cancelled every worker. Verify mode records one as a Rule R
   reference-check violation (`verify-checks` :sweep), so a regression
   shows instead of being repaired here."
  [w]
  (when-let [m (g w rw/W-ROUTERS)]
    (doseq [rid (g w rw/W-RUNNING)]
      (let [x0 (get m rid)]
        (when (= :running (some-> (pk w x0) (g rw/RT-STATE)))
          (when (some? (g w rw/W-REG))
            (when-let [f (:sweep @verify-checks)] (f w rid)))
          (router-transition! w x0 :cancelled (cancelled-ex :org.replikativ.spindel.core/cancelled)))))))

(defn- run-owed!
  "S4: the obligations owed while unborn run at the activation, before the
   pending savepoint fires: `:cancelled` in phase :live, in ascending router
   ID; their supply goes on the activation's own entry."
  [w]
  (when-let [m (g w rw/W-OWED)]
    (s! w rw/W-OWED nil)
    (doseq [[_ x0] m]
      (router-transition! w x0 :cancelled (cancelled-ex :org.replikativ.spindel.core/cancelled)))))

(defn- remove-router!
  "Rule R removes R (no `Router` holds it and no obligation is registered):
   it leaves W-ROUTERS and lets go of T."
  [w x]
  (unregister! w x)
  (s! w rw/W-ROUTERS (dissoc (g w rw/W-ROUTERS) (id-of x)))
  (let [t (router-t w x)]
    (s! x rw/RT-T nil)
    ;; a collected T was reachable from nothing (its count goes with it)
    (when t (ref-dec! w t))))

(defn- publish-router!
  "The creation item binds `rt` to R: its allowance starts R's generation,
   and it pins R's T `t`."
  [w ^Router rt x t]
  (let [c (new-gen! w x 1)
        ^objects cell (.-cell rt)]
    (s! x rw/RT-CELL (hs/weak cell))
    (rw/locking-row cell
                    (aset cell 0 :published)
                    (aset cell 1 (g x rw/ID))
                    (aset cell 2 c)
                    (aset cell 3 t))))

(defn- new-router-row [w rid state]
  (let [x (debtor-row w rid rw/T-ROUTER rw/RT-SIZE nil 0 0 1)]
    (s! x rw/RT-STATE state)
    (register! w x)
    (s! w rw/W-ROUTERS (assoc (g w rw/W-ROUTERS) rid x))
    x))

(defn- router-sealed!
  "§4.1: `pub` queued behind a seal: R is terminal at creation, [:failed
   sealed], with T settled (tag 2); no worker, no obligation."
  [w rt s]
  (let [x (new-router-row w (alloc-id! w) :failed)
        t (terminal-link! w)
        o (sealed-ex)]
    (s! x rw/RT-T t)
    (ref-inc! t)
    (realize! w t (Failure. o))
    (weaken-t! x)
    (publish-router! w rt x t)
    (commit! w [:router-create 0 (id-of x) 0 (id-of t) 0 (id-of s) [:sealed [:opaque o]]])))

(defn- router-create!
  "§4.1, the creation item: R, its control stream, T, and the worker task
   owned by `owner` (a scope, or a computation whose run made it: never
   adopted), with the obligation registered on the worker and in `scope`'s
   S-OBLIG (none for a computation's). The worker's private cursor is the
   control stream's head. `r` the creating run, nil on the host."
  [w rt owner scope key at make-body frame r]
  ;; `key`: the creation key (§5.2), the worker's KEY in a computation's basis
  (let [x (new-router-row w (alloc-id! w) :running)
        rid (id-of x)
        ctl (router-stream! w rid)
        t (terminal-link! w)
        cp (public-position w (g ctl rw/X-VALUE))
        k (new-task! w owner (if scope 0 key) at empty-inputs (make-body cp) 0)
        local (and scope (boolean (g scope rw/S-LOCAL)))]    ; Z#77: K2 inheritance
    (when r (set-origin! k (conj (frame-of (rv w (g r rw/R-OF))) key) r))
    (when local (s! k rw/K-LOCAL true))
    (if scope
      (hs/oset-add! (gm scope rw/S-TASKS) (id-of k) k)
      ;; §4.1: in the computation's basis, never adopted: the cut cancels it
      ;; (`cut-workers!`)
      (do (aadd! (or (gm owner rw/C-BASIS) (let [l (alist)] (s! owner rw/C-BASIS l) l)) k)
          (set-creator! k owner)))
    (ref-inc! k)
    (s! k rw/K-ROUTER rid)
    (s! x rw/RT-CTL ctl)
    (s! x rw/RT-TOPICS {})
    (s! x rw/RT-STREAMS [])
    (s! x rw/RT-PENDING #?(:clj clojure.lang.PersistentQueue/EMPTY :cljs cljs.core/PersistentQueue.EMPTY))
    (s! x rw/RT-T t)
    (ref-inc! t)
    (s! x rw/RT-WORKER k)
    (s! x rw/RT-SCOPE scope)
    (when scope (s! scope rw/S-OBLIG (assoc (g scope rw/S-OBLIG) rid x)))
    (s! w rw/W-RUNNING (conj (or (g w rw/W-RUNNING) (sorted-set)) rid))
    (ref-inc! x)                                           ; the obligation's edge
    (start-task! w k frame)
    (publish-router! w rt x t)
    (commit! w [:router-create (if r (g r rw/ID) 0) rid (id-of ctl) (id-of t) (id-of k)
                (if scope (id-of scope) 0) :running])))

(defn ^:no-doc new-router!
  "`pub` after its operand checks (§4.1): an ordinary creation. In a body it
   runs inline in the slice's item (a task run: owned by the current scope;
   a computation run: by the computation, with no scope entry, a fresh
   router per run, whose worker the next cut cancels); on the host one item of `current-world`, its seal
   checked at the call. `make-body`: (fn [ctl-position]) → the worker's
   body. Returns the `Router`, pending until its item runs."
  [make-body]
  (require-body!)
  (if-let [r (processing-run*)]
    (when (valid-run)
      (body-released!)
      (let [w (processing-world*)
            x (rv w (g r rw/R-OF))
            key (creation-key! r ROUTER-SITE)     ; §5.2
            at (next-at! r)
            rt (Router. (g w rw/W-FAMILY) (g w rw/W-ANCHOR) (g w rw/ID) (object-array [:pending nil nil nil]))]
        (if (comp? x)
          (router-create! w rt x nil key at make-body (thread-frame) r)
          (let [s (current-scope! w r)]
            (router-create! w rt s s key at make-body (thread-frame) r)))
        rt))
    (let [w (require-creation-world :pub (current-world))
          rt (Router. (g w rw/W-FAMILY) (g w rw/W-ANCHOR) (g w rw/ID) (object-array [:pending nil nil nil]))
          fr (host-frame)]
      (admitting w
                 #(gated w
                         (let [s (rv w (g w rw/W-ROOT))]
                           (cond
                             ;; admitted before T21, processed after it: refused
                             (host-released? w)
                             (do (router-refused! rt)
                                 (refuse! w [:router-create 0 0 0 0 0 (id-of s) :running]))
                             ;; admitted before the seal, processed after it (C2)
                             (host-sealed? w) (router-sealed! w rt s)
                             :else (router-create! w rt s s 0 0 make-body fr nil)))))
      rt)))

(defn- worker-router
  "The router whose worker is the running task, while its obligation is
   registered."
  [w]
  (when-let [r (processing-run*)]
    (when-let [rid (g (peek-row w (g r rw/R-OF)) rw/K-ROUTER)]
      (router-of w rid))))

(defn ^:no-doc router-serve!
  "The worker serves control element [topic did] (§4.3, FIFO): `did` is the
   head of the pending replies. One item [:router-serve R d s p fresh?]: the
   topic's stream (made on its first sub), a fresh position at its tail
   delivered to the reply. The topic's key methods (user code) run before
   anything is made or written; a `sub` they made on this router meanwhile
   (the gate's own thread) is refused :reentrant-sub, at the commit."
  [[topic did]]
  (let [w (processing-world*)]
    (when-let [x (worker-router w)]
      (let [q (g x rw/RT-PENDING)
            d (rv w (peek q))]
        (when-not (and d (== (long did) (id-of d)))
          (throw (invalid-ex :invariant "router: the served reply is not the head of the pending replies"
                             {:reply did})))
        (let [topics (g x rw/RT-TOPICS)
              streams (g x rw/RT-STREAMS)
              i (get topics topic)
              topics' (when-not i (assoc topics topic (count streams)))]
          (when-not (and (identical? q (g x rw/RT-PENDING)) (identical? topics (g x rw/RT-TOPICS)))
            (throw (invalid-ex :reentrant-sub "a topic's key method subscribed to the router it serves")))
          (let [s (if i (rv w (nth streams i)) (router-stream! w (id-of x)))
                p (public-position w (g s rw/X-VALUE))]
            (when-not i
              (s! x rw/RT-TOPICS topics')
              (s! x rw/RT-STREAMS (conj streams s)))
            (settle-reply! w d p)
            (s! x rw/RT-PENDING (pop q))
            (ref-dec! w d)
            (commit! w [:router-serve (id-of x) did (id-of s) [:opaque p] (nil? i)])))))))

(defn ^:no-doc router-route!
  "The worker appends element `v` to the streams of `topics` that exist, one
   [:append] item each, so a routing that fails part-way keeps what it
   routed."
  [v topics]
  (let [w (processing-world*)]
    (doseq [topic topics]
      (when-let [x (worker-router w)]
        (when-let [i (get (g x rw/RT-TOPICS) topic)]
          (let [s (rv w (nth (g x rw/RT-STREAMS) i))
                nh (router-append! w s v)]
            (commit! w [:append (id-of s) [:opaque v] (handle-id nh)])))))))

(defn ^:no-doc router-stage!
  "The worker's tagged outcome (§5 (a)): `[tag o]`, :ended or :failed, read
   by its T12; one item [:router-stage R tag o]. After the transition it
   does nothing."
  [tag o]
  (let [w (processing-world*)]
    (when-let [x (worker-router w)]
      (s! x rw/RT-STAGED [tag o])
      (commit! w [:router-stage (id-of x) tag [:opaque o]]))))

(defn- reply-row!
  "A reply: a deferred of the root scope that only its router settles (its
   handles are read capabilities, §4.2)."
  [w]
  (let [d (new-source! w rw/SRC-DEFERRED nil (rv w (g w rw/W-ROOT)) 0 0)]
    (s! d rw/X-REPLY true)
    d))

(defn- router-sub-item!
  "§4.2 item 5, `sub`'s own decision in `w`: running, `[topic d]` is appended
   to the control stream and d enters the pending replies; terminal, d gets
   a fresh alias of T. `bind` makes reply row d the caller's handle. `st`
   the subscribing run's ID, 0 on the host."
  [w st rid topic bind]
  (let [x (router-of w rid)
        d (reply-row! w)]
    (if (= :running (g x rw/RT-STATE))
      (let [e [topic (id-of d)]]
        (router-append! w (rv w (g x rw/RT-CTL)) e)
        (s! x rw/RT-PENDING (conj (g x rw/RT-PENDING) d))
        (ref-inc! d)
        (let [h (bind d)]
          (commit! w [:router-sub st rid (id-of d) [:enqueue [:opaque e]]])
          h))
      (let [a (fresh-alias! w (router-t w x))]
        (settle-reply! w d a)
        (let [h (bind d)]
          (commit! w [:router-sub st rid (id-of d) [:late [:opaque a]]])
          h)))))

(defn- router-sub-sealed!
  "§4.2: `sub` queued behind a seal: the reply is a fresh link settled
   :org.replikativ.spindel.core/sealed; R does not change."
  [w rid bind]
  (let [o (sealed-ex)
        l (terminal-link! w)
        d (reply-row! w)]
    (realize! w l (Failure. o))
    (let [a (fresh-alias! w l)]
      (settle-reply! w d a)
      (let [h (bind d)]
        (commit! w [:router-sub 0 rid (id-of d) [:sealed (id-of l) [:opaque o] [:opaque a]]])
        h))))

(defn ^:no-doc router-sub!
  "`sub` (§4.2), a constructing composite on its `Router`. Checks at the
   call: the lexical finalizer domain (B8, as `pub`), then §4.0.1's order:
   a `Router`; its family against the effective world E (§2.10); a refused
   one (:org.replikativ.spindel.core/released); pending, a body gets
   :unbound, E other than its home :lineage, a gate B7, and a free caller
   waits for the creation (JVM; CLJS: released, then :not-synchronous);
   published, R must be inherited by E. Then E admits it (released,
   sealed). The reply is a deferred of E returned at once, a read
   capability (`deliver!` refuses it): in a body bound in the slice's
   item, on the host by the [:router-sub] item. The `Router` stays
   reachable until the admitted item has decided (its allowance keeps R in
   W-ROUTERS)."
  [rt topic]
  (require-body!)
  (when-not (router? rt) (throw (wrong-kind :sub :router (input-kind rt))))
  (let [^Router rt rt
        home (aget ^objects (.-anchor rt) 0)
        run (processing-run*)
        e (or (selected-world) home (throw (released-ex)))]
    (when-not (identical? (.-family rt) (g e rw/W-FAMILY))
      (throw (invalid-ex :lineage "sub: the router belongs to an unrelated family" {:op :sub})))
    (let [[st rid] (router-cell rt)
          rid (case st
                :refused (throw (released-ex))
                :pending (cond run (throw (unbound-ex :sub))
                               (not (same-id? (g e rw/ID) (.-creator rt))) (throw (lineage-ex nil))
                               (holding-gate?) (throw (b7-ex :sub))
                               :else (do (host-call! (or home (throw (released-ex))) (fn [] nil))
                                         (let [[st rid] (router-cell rt)]
                                           (when (= :refused st) (throw (released-ex)))
                                           rid)))
                rid)]
      (when-not (inherited-id? e (.-creator rt) rid) (throw (lineage-ex nil)))
      (if run
        (when (valid-run)
          (body-released!)
          ;; §3: R leaves W-ROUTERS only once no `Router` holds it
          (when-not (contains? (g e rw/W-ROUTERS) rid) (throw (released-ex)))
          (next-at! run)
          (let [h (router-sub-item! e (g run rw/ID) rid topic (fn [d] (s! d rw/HANDLES 0) (handle! e d)))]
            (hs/fence! rt)
            h))
        (let [w (require-creation-world :sub e)
              h (top-handle w :deferred)
              ^objects cell (.-cell ^Handle h)]
          (aset cell 2 (assoc (aget cell 2) :reply true))
          (admitting w
                     #(gated w
                             (do (cond
                                   (or (host-released? w) (not (contains? (g w rw/W-ROUTERS) rid)))
                                   (do (top-refused! w h)
                                       (refuse! w [:router-sub 0 rid 0 :refused]))
                                   (host-sealed? w) (router-sub-sealed! w rid (fn [d] (bind-handle! h d) h))
                                   :else (router-sub-item! w 0 rid topic (fn [d] (bind-handle! h d) h)))
                                 ;; the admitted item holds the `Router` until it has decided
                                 (hs/fence! rt))))
          (hs/fence! rt)
          h)))))

;; ---------------------------------------------------------------------------
;; World state (M6 R1): application data of a world, outside the reactive
;; graph, forked by value. Engine references go in as world-neutral refs.

(defn ^:no-doc handle? [x] (instance? Handle x))

;; Equality is fixed by the first row read (§3): a ref that found its row
;; is bound and compares by family and origin row (fork aliases share the
;; origin), with a hash of the family rank and origin row id taken at
;; construction; a ref made before the row existed is pending and
;; identity-only for life, even once its cell is filled, so its hash never
;; changes. Retention does not depend on the mode: both hold their cell.
(deftype ^:no-doc Ref [^objects cell family creator bound? #?(:clj ^long hc :cljs hc)]
  #?@(:clj [Object
            (equals [this o]
                    (or (identical? this o)
                        (and bound? (instance? Ref o) (.-bound? ^Ref o)
                             (identical? family (.-family ^Ref o))
                             (identical? (aget cell 0) (aget ^objects (.-cell ^Ref o) 0)))))
            (hashCode [this] (if bound? (int hc) (System/identityHashCode this)))]
      :cljs [IEquiv
             (-equiv [this o]
                     (or (identical? this o)
                         (and bound? (instance? Ref o) (.-bound? ^Ref o)
                              (identical? family (.-family ^Ref o))
                              (identical? (aget cell 0) (aget (.-cell ^Ref o) 0)))))
             IHash
             (-hash [this] (if bound? hc (goog/getUid this)))]))
#?(:clj (doseq [v [#'->Ref]] (alter-meta! v assoc :no-doc true)))

(defn- bound-ref
  "A bound ref of `row`'s origin in `family`."
  [family row]
  (let [o (rw/origin row)]
    ;; combined without a vector or boxing: world-ref is a hot creation path
    (Ref. (object-array [o]) family (rw/creator o) true
          #?(:clj (long (clojure.lang.Util/hashCombine (clojure.lang.Util/hasheq (:rank family))
                                                       (clojure.lang.Util/hasheq (g o rw/ID))))
             :cljs (hash-combine (hash (:rank family)) (hash (g o rw/ID)))))))

(defn- pending-creation
  "Verify mode: the creation record of unbound handle `h` (an alias carries
   its creation's), which a pending ref and the aliases resolved from it
   name in the command probe's evidence (§4.4); nil otherwise."
  [h]
  (or (:creation (aget ^objects (.-cell ^Handle h) 2))
      (when (:stamps (handle-family h)) (creation! h))))

(defn- handle-ref
  "The world-neutral reference of admitted handle `h` (`world-ref`). Of an
   unbound handle, a pending ref [nil registry creation], registered with
   the creation's `pending-registry`, unless the row was published meanwhile.
   A bound one names the creator's row (S1), not a fork's copy. Its equality
   is fixed by this call: bound, it equals every bound ref of the same row
   (fork aliases included); pending, it equals only itself."
  [h]
  (try
    (let [^objects cell (.-cell ^Handle h)]
      (if-let [bound (aget cell 0)]
        (bound-ref (handle-family h) bound)
        ;; pending: it equals only itself, also when the row was published
        ;; since the read (the registration returns it; the ref receives it
        ;; here) or binds later; it resolves only in the creating world,
        ;; whose ID it carries (S5)
        (let [reg (:pending (aget cell 2))
              ref-cell (object-array [nil reg (pending-creation h)])]
          (when-let [row (register-pending! reg 2 ref-cell)]
            (rw/locking-row reg (aset ref-cell 0 row)))
          (Ref. ref-cell (handle-family h) (aget ^objects reg 4) false 0))))
    (finally (hs/fence! h))))

(defn ^:no-doc world-ref
  "A world-neutral row reference. It is not an allowance (A4): it holds the
   creator's row, never a generation's carrier. Bound (the handle's row
   exists), it equals every bound ref of that row, also through a fork's
   alias; pending (its creation is queued), it equals only itself for life."
  [h]
  (require-handle :world-ref h)
  (handle-ref h))

(defn ^:no-doc ref? [x] (instance? Ref x))

(defn ^:no-doc selected-world
  "The world the caller selected: the slice's world inside a body, else the
   bound *world*, else the world this thread is processing (a host item or a
   callback on a drainer thread); nil when none. Operations on a handle that
   fall back to the handle's own world (`handle-kind`, unary `sequence`) use
   this, so the default world never replaces that fallback."
  []
  (if (and (processing-run*) (processing-world*))
    (processing-world*)
    (or *world* (processing-world*))))

(defn ^:no-doc current-world
  "The world an operation acts on: the selected world (`selected-world`),
   else the default world (`set-default-world!`)."
  []
  (or (selected-world) @default-world*))

(defn ^:no-doc set-default-world!
  "Makes `w` the world operations act on when nothing else selects one: no
   running body, no `with-world`, no world this thread is processing (see
   `current-world`). For programs with one world: set it once at startup,
   `(set-default-world! (world))`, and create at top level without
   `with-world`. `nil` clears it. The default is held until it is replaced
   or cleared; releasing it is the caller's (`release-world!`). Returns `w`."
  [w]
  (when-not (or (nil? w) (world? w))
    (throw (wrong-kind :set-default-world! :world (input-kind w))))
  (reset! default-world* w)
  w)

(defn- require-creator!
  "S5 lineage of a pending creation: only `creator`, the creating world,
   will have its row. Else :org.replikativ.spindel.core/invalid :lineage."
  [w creator]
  (when-not (= creator (g w rw/ID)) (throw (lineage-ex nil))))

(defn- require-unrefused!
  "A creation that T21 refused (registry `reg`) fails its derivatives as it
   did: :org.replikativ.spindel.core/released."
  [reg]
  (when (= :refused (rw/locking-row reg (aget ^objects reg 0))) (throw (released-ex))))

(defn- pending-alias
  "S5: a handle in `w` of the row a pending creation will create (its item
   has not committed): `reg` is the creation's `pending-registry`,
   `creation` its verify-mode record, `creator` the creating world's ID.
   Only the creating world will have that row: every other world of the
   family exists already, so it can never inherit it (a fork's cut precedes
   the row's ID, an ancestor never inherits). There the alias is unbound,
   like the creation's own handle (H2), registered with the creation, and is
   bound when the item commits (`bind-handle!`), or at once if it did. The
   caller checked that `w` is the creating world (`require-creator!`). One
   decision (`new-handle`'s) covers the alias, its registration and, the
   creation published already, its bind and capsule; the registration
   refuses a refused creation last."
  [w reg ^Creation creation]
  (top-handle w nil reg
              (fn [h]
                (when creation
                  (aset ^objects (.-cell ^Handle h) 2 {:pending reg :creation creation})
                  ;; verify mode: the alias names its creation (§4.4)
                  (handle-event! (g w rw/W-FAMILY) [:h-alias (intern-handle! (g w rw/W-FAMILY) h) (.-hid creation)]))
                (when-let [row (register-pending! reg 3 (hs/weak h))]
                  (bind-alias! h row (g row rw/HREF) w)))))

(defn ^:no-doc resolve-ref
  "The handle of `r`'s row in `w` (default: the current world). The row must
   be in `w`'s lineage (created by `w` or inherited from an ancestor before
   its fork), as for `in-world`: a row created in a child, or in a sibling
   after the fork, does not resolve elsewhere. A ref to a row whose creating
   item has not committed yet (`world-ref` of an unbound handle) resolves
   only in the creating world, to a handle that is bound when the item
   commits, as the creation's own handle is; elsewhere it fails lineage.
   In a released world it fails :org.replikativ.spindel.core/released, as
   a ref of a creation that T21 refused does. The order is fixed: family,
   lineage, liveness, then the creation's refusal."
  ([r] (resolve-ref (current-world) r))
  ([w r]
   (require-world :resolve-ref w)
   (when-not (ref? r) (throw (wrong-kind :resolve-ref :ref (input-kind r))))
   (let [cell (.-cell ^Ref r)
         x (ref-row cell)]
     ;; family, and a bound ref's cut
     (require-inherited! w (.-family ^Ref r) x)
     (when-not x (require-creator! w (.-creator ^Ref r)))
     ;; liveness: a released world makes no alias and attaches no watch
     ;; (its own finalizers excepted, Z#40); a fast path, decided by the
     ;; constructor (`new-handle`)
     (when (host-released? w) (throw (released-ex)))
     (if x
       (alias! w (rw/origin x))
       (do (require-unrefused! (aget ^objects cell 1))
           (pending-alias w (aget ^objects cell 1) (aget ^objects cell 2)))))))

#?(:clj
   (do
     (deftype ^:no-doc StateDependency [^Ref source])
     (alter-meta! #'->StateDependency assoc :no-doc true)

     (defn ^:no-doc state-dependency!
       "For layers under the current world's gate. T1 at the root even when
        first read in a computation. T20 holds the source for the lifetime
        of the state key (including copies). Keep only a world-neutral ref."
       []
       (let [h (create-source-top-host! (processing-world*) rw/SRC-SIGNAL state-change nil)]
         (StateDependency. (world-ref (pin! h)))))

     (defn ^:no-doc dependency-handle [^StateDependency dep]
       (resolve-ref (processing-world*) (.-source dep)))

     (defn ^:no-doc invalidate-state!
       "T2 under the same gate as the application state commit. The private
        source has no host observers or watches. Never queue a second item."
       [^StateDependency dep]
       (let [w (processing-world*)
             r (.-source dep)
             x (ref-row (.-cell ^Ref r))]
         (require-inherited! w (.-family ^Ref r) x)
         (write-row! w (rv w x) state-change nil)))))

(defn- updater-abort!
  "Verify mode: a swap's updater threw after its probe accepted, so the
   command neither committed nor was refused: the abort answers the probe
   (`[:h-abort hid stamp]`)."
  [w ev]
  (when ev
    (handle-event! (g w rw/W-FAMILY) [:h-abort (aget ^objects ev 0) (aget ^objects ev 1)])))

(defn- handle-swap!
  "Apply f to the plain source value in one host item. With deltas?, f
   returns exactly [new-value operations], operations nil or a vector, for
   the source's bounded delta log; any other result throws before the write.
   f runs inline in the world, so it can itself write the source. Its
   operations then describe a value the write does not replace: the write
   records unknown deltas (§4.4) and, as a plain swap! does, replaces the
   nested write's value."
  ([h f] (handle-swap! h f (fn [_ n] n) false))
  ([h f ret deltas?] (handle-swap! :swap h f ret deltas?))
  ([op h f ret deltas?]
   (host-call! (let [w (doto (command-world op h) admit-change!)] (admit-sync! op h) w)
               #(let [w (processing-world*)
                      ev (command-evidence w)
                      o (or (shut-reason w true) (probe w h op ev))]
                  ;; a probe refusal, or a closed source, is decided before f
                  ;; runs (§4.4), so a throwing f cannot replace it
                  (if (or (keyword? o) (closed? (peek-row w o)))
                    (throw (refusal-ex (write-decided w h o ev nil nil)))
                    (let [x (peek-row w o)
                          old (g x rw/X-VALUE)
                          ver (gl x rw/VERSION)
                          result (try (f old)
                                      (catch #?(:clj Throwable :cljs :default) t
                                        ;; verify mode: the probe is answered by the abort
                                        (updater-abort! w ev)
                                        (throw t)))]
                      (when (and deltas?
                                 (not (and (vector? result)
                                           (= 2 (count result))
                                           (let [ops (nth result 1)]
                                             (or (nil? ops) (vector? ops))))))
                        (updater-abort! w ev)
                        (throw (invalid-ex :delta (str (name op) " expects the updater to return [new ops], ops nil or a vector")
                                           {:op op :expected '[new ops-or-nil]})))
                      (let [n (if deltas? (nth result 0) result)
                            ;; f may have written the source: its deltas then
                            ;; describe a replaced value (unknown)
                            ds (when (and deltas? (== ver (gl (peek-row w o) rw/VERSION))) (nth result 1))
                            ;; the write is decided on the probe's operand
                            ;; (its linearization point; the handle is not
                            ;; consulted again), against the world as f left
                            ;; it: f may have sealed or released it. A
                            ;; refusal throws its condition
                            r (write-decided w h (or (shut-reason w true) o) ev n ds)]
                        (if (instance? Refusal r) (throw (refusal-ex r)) (ret old n)))))))))

;; ---------------------------------------------------------------------------
;; Conditional writes (§2.5 of the API cut, B7b): JVM `compareAndSet` and
;; `swap-await!` commit only on success.

(defn- cas-stale!
  "A conditional write whose comparison failed: no state change. In verify
   mode the projected diagnostic `[:cas-stale s v]`, row `o`'s ID and the
   version the comparison read in its view `x`, neither accepted nor refused (replay skips
   it without re-syncing), answering the probe with its fields."
  [w o x ev]
  (when-let [log (g w rw/W-LOG)]
    (aadd! log (cond-> {:item [:cas-stale (id-of o) (gl x rw/VERSION)]}
                 ev (assoc :probe [(aget ^objects ev 0) (aget ^objects ev 1) (aget ^objects ev 2)]))))
  :stale)

(defn- conditional-write!
  "One host item writing `v` through signal or cell `h` only when `(hit? x)`
   holds of the source's read-only view `x`: the §4.4 probe and refusal
   order (world shut, handle, lineage, removal, kind), the open check, then
   the comparison, which acquires no alias and copies nothing, and T2 on
   the validated operand only on success. The world-shut check is the
   unconditional write's (`write!`, `reset!`, `swap!`): inside a run's own
   slice a seal does not refuse it, and after T21 the cleanup exception
   applies (Z#40). true committed, :stale, or a Refusal."
  [op h hit? v]
  (host-call! (let [w (doto (command-world op h) admit-change!)] (admit-sync! op h) w)
              #(let [w (processing-world*)
                     ev (command-evidence w)
                     o (or (shut-reason w true) (probe w h op ev))]
                 (if (keyword? o)
                   (write-decided w h o ev v nil)
                   ;; one read-only view for the open check, the comparison
                   ;; and the stale entry
                   (let [x (peek-row w o)]
                     (cond (closed? x) (write-closed w o ev v)
                           (hit? x) (write-committed! w h o ev v nil)
                           :else (cas-stale! w o x ev)))))))

(defn- cas-identity!
  "JVM `compareAndSet`: writes `v` when the value is `identical?` to
   `expected` (Clojure's identity semantics). true committed, :stale, or a
   Refusal (a seal landing after admission refuses although `expected`
   still matches)."
  [h expected v]
  (conditional-write! :swap h #(identical? (g % rw/X-VALUE) expected) v))

(defn ^:no-doc source-snapshot
  "`swap-await!`'s snapshot: [value version] of signal or cell `h` in the
   current world, read inline in a slice of it (`host-call!`'s own-world
   path: no effect, no dependency edge, no reply cell). The kind is checked
   at the call; then, under the gate, the preflight of `swap!`: the §4.4
   probe and the open check, a refusal throwing its condition."
  [h]
  (host-call! (command-world :swap-await h)
              #(let [w (processing-world*)
                     o (or (shut-reason w true) (probe w h :swap-await nil))]
                 (if (keyword? o)
                   (throw (refusal-ex (Refusal. :swap-await o {:row (operand-id h)})))
                   (let [x (peek-row w o)]
                     (if (closed? x) (throw (closed-ex)) [(g x rw/X-VALUE) (gl x rw/VERSION)]))))))

(defn ^:no-doc write-if-version!
  "`swap-await!`'s write: `v` through signal or cell `h` when its version is
   still `version` (a `source-snapshot`). :committed or :stale; a refusal
   throws its condition (:org.replikativ.spindel.core/closed, released or
   invalid; from the task's own slice a seal does not refuse it)."
  [h version v]
  (let [r (conditional-write! :swap-await h #(== (long version) (long (gl % rw/VERSION))) v)]
    (cond (instance? Refusal r) (throw (refusal-ex r))
          (true? r) :committed
          :else r)))

(defn ^:no-doc swap-deltas!
  "Update a signal or cell in one host item. f receives its plain value
   and returns [new-value ops]. ops is a vector of shallow operations
   (`incremental.deltaable/apply-delta`) that compose by concatenation, or
   nil for unknown deltas. Returns the new value.

   Supplying ops promises that `(reduce apply-delta old ops)` yields
   new-value itself, up to the collection types later deltas address, not
   merely a value `=` to it. The engine checks only that ops is nil or a
   vector; trackers receive the claim as given."
  [h f]
  (handle-swap! :swap-deltas h f (fn [_ n] n) true))

(defn ^:no-doc swap-changed!
  "swap! on a signal or cell, returning whether its value changed."
  [h f & args]
  (handle-swap! :swap-changed! h #(apply f % args) (fn [old n] (not= old n)) false))

(defn- handle-row-id [h] (aget ^objects (aget ^objects (.-cell ^Handle h) 0) rw/ID))
(defn- install!
  "§3.1 decision 2: replaces a table (watch callbacks, savepoint handlers)
   without running user code under the lifetime monitor. Under it: `admit!`
   (throws), `(locate)` the storage and read its table m0 (`read`). Outside
   it: m1 = (f m0), where the keys' hash and equality run. Under it again:
   `admit!`, and m1 is stored (`write!`) only if the storage still holds m0
   itself (`identical?`, no key method). Else another installation
   changed it meanwhile: from this thread (reentry from a key method or
   callback) it fails :org.replikativ.spindel.core/invalid
   :reentrant-watch; from another thread, which made progress, it
   retries. The installations a thread is computing are its own (context
   slot `ctx-installs`, never conveyed); a commit that changes the table's identity
   marks those on the same storage."
  [admit! locate read write! f]
  (loop []
    (let [[st m0] (lt/locked #(do (admit!) (let [st (locate)] [st (read st)])))
          flag (volatile! false)
          c (ctx)
          outer (aget c ctx-installs)
          m1 (do (aset c ctx-installs (cons [st flag] outer))
                 (try (f m0) (finally (aset c ctx-installs outer))))]
      (if (lt/locked #(do (admit!)
                          (when (identical? (read st) m0) (write! st m1) true)))
        (do (when-not (identical? m0 m1)
              (doseq [[st' fl] outer] (when (identical? st' st) (vreset! fl true))))
            m1)
        (if @flag
          (throw (invalid-ex :reentrant-watch "the table changed under its own installation, from this thread"))
          (recur))))))

(defn- callbacks-of [c] @(:callbacks c))
(defn- set-callbacks! [c m] (vreset! (:callbacks c) m))

(defn- handle-watch-at!
  "In `w`'s item: `op` on the callbacks of the capsule of `h`'s row (nil:
   read them), admitted at the commit point (`commit-admitted?`) with the
   capsule's lookup or insertion (`install!`): an item admitted before T21
   and processed after it is refused, so no callback and no capsule
   reaches a torn-down index."
  [h w op]
  (require-handle :watch w h)
  ;; §5.0: a creation refused since the call (T21 ran first)
  (refuse-refused! h)
  (let [cell (.-cell ^Handle h) row (handle-row w h)
        admit! #(require-commit-admission! w)
        locate #(if (identical? w (anchor-world h))
                  (aget ^objects cell 1)
                  (let [owner (or (:foreign-owner (aget ^objects cell 2))
                                  (let [o (lt/owner)]
                                    (aset ^objects cell 2 (assoc (aget ^objects cell 2) :foreign-owner o)) o))]
                    (lt/owned-token! (g w rw/W-WATCHES) (g w rw/ID) (g row rw/ID) owner)))]
    (when-not (watchable-source? row)
      (throw (invalid-ex :watch "watches are supported on signals and cells")))
    (if op
      (install! admit! locate callbacks-of set-callbacks! op)
      (lt/locked #(do (admit!) (callbacks-of (locate)))))))

(defn- handle-watch-op! [h op]
  (try
    (require-handle :watch h)
    (admit-sync! :watch h)
    (let [w (world-of h)]
      (host-call! w #(handle-watch-at! h w op)))
    (finally (hs/fence! h))))

(defn- watch-registration [k f]
  (require-body!)
  #(assoc % k f))

(defn- handle-watch! [h k f] (handle-watch-op! h (watch-registration k f)))
(defn- handle-unwatch! [h k] (handle-watch-op! h #(dissoc % k)))
(defn- handle-watches [h] (handle-watch-op! h nil))

(defn- handle-claim!
  "(d v) delivers a deferred, (mb v) posts to a mailbox: the command's
   status (§4.4). A handle whose kind is not known yet (an alias of a
   pending ref) delivers."
  [h v]
  (require-handle :invoke h)
  (let [^objects cell (.-cell ^Handle h)
        x (aget cell 0)]
    (case (if x (row-kind x) (:kind (aget cell 2)))
      :deferred (deliver! h v)
      :mailbox (post! h v)
      ;; §5.0: an alias of a pending ref, kind unknown: one command whose
      ;; item dispatches on the bound row's kind (a body is refused first)
      ;; a refused creation keeps the command's probe path (its :refused
      ;; evidence), also from a cleanup body
      nil (do (when (and (processing-run*) (pending-unbound? h)) (throw (unbound-ex :invoke)))
              (admit-change! (command-world :deliver h))
              (hgate :invoke h (world-of h)
                     (case (some-> (item-operand h) row-kind)
                       :mailbox (post-item! (processing-world*) h v)
                       :deferred (deliver-item! (processing-world*) h v)
                       ;; refused or let go meanwhile: the probe refuses it
                       nil (deliver-item! (processing-world*) h v)
                       (throw (invalid-ex :invoke "only deferreds and mailboxes are invokable")))))
      (throw (invalid-ex :invoke "only deferreds and mailboxes are invokable")))))

(defn- check-state-value! [v]
  (when (instance? Handle v)
    (throw (invalid-ex :world-state "a handle in world state: store (world-ref h)"))))

(defn ^:no-doc world-state
  "The world's application state (a persistent map)."
  [w]
  (host-call-for! :world-state w #(g w rw/W-STATE)))

(defn- swap-world-for! [op w f args]
  (host-call-for! op w
                  #(let [old (g w rw/W-STATE)
                         new (apply f old args)]
                     (s! w rw/W-STATE new)
                     (commit! w [:world-state (some-> (processing-run*) (g rw/ID)) [:opaque old] [:opaque new]])
                     new)))

(defn ^:no-doc swap-world!
  "Atomically sets the world state to `(apply f state args)`; returns it. An
   effect at its site inside a body (not rolled back on re-run)."
  [w f & args]
  (swap-world-for! :swap-world w f args))

(defn ^:no-doc reset-world! [w m] (swap-world-for! :reset-world w (constantly m) nil))
(defn ^:no-doc get-in-world [w path] (host-call-for! :get-in-world w #(get-in (g w rw/W-STATE) path)))
(defn ^:no-doc assoc-in-world! [w path v]
  (check-state-value! v)
  (swap-world-for! :assoc-in-world w assoc-in [path v]))
(defn ^:no-doc update-in-world! [w path f & args]
  (swap-world-for! :update-in-world w
                   (fn [m] (let [new (apply update-in m path f args)]
                             (check-state-value! (get-in new path))
                             new))
                   nil))

;; ---------------------------------------------------------------------------
;; Atoms (M6 R6): clojure.core/atom semantics on a world's private atom
;; table, forked by value. The wrapper names an id, not a world: it acts on
;; the current world. A collected wrapper is dropped from every live world of
;; its family: collection requests an atom sweep of each registered world.

(defn- missing-state [id]
  (invalid-ex :missing-state "this world has no state for the atom" {:row id}))

(defn- atom-world [family id]
  (let [w (require-world :atom (current-world))]
    (when-not (identical? family (g w rw/W-FAMILY)) (throw (missing-state id)))
    w))

(defn- atom-watch-op!
  "`op` on the atom's watch callbacks in the current world (nil: read them),
   as a handle's watch (`handle-watch-at!`)."
  [ref family id owner op]
  (try
    (let [w (atom-world family id)
          admit! #(do (require-commit-admission! w)
                      (when-not (contains? (g w rw/W-ATOMS) id) (throw (missing-state id))))
          locate #(lt/owned-token! (g w rw/W-WATCHES) (g w rw/ID) id owner)]
      (host-call! w #(if op
                       (install! admit! locate callbacks-of set-callbacks! op)
                       (lt/locked (fn [] (admit!) (callbacks-of (locate)))))))
    (finally (hs/fence! ref))))

(defn- atom-op!
  "Operate on the value, preserving the wrapper's weak entry. Fence on all
   paths, including failed user updates and throwing watch callbacks."
  [ref family id f]
  (try
    (let [w (atom-world family id)]
      (host-call! w #(let [m (g w rw/W-ATOMS)]
                       (if-let [[weak-ref old] (get m id)]
                         (let [[v' ret] (f old)]
                           (when-not (identical? v' old)
                             (s! w rw/W-ATOMS (assoc (g w rw/W-ATOMS) id [weak-ref v']))
                             (notify-watches! w id ref old v'))
                           ret)
                         (throw (missing-state id))))))
    (finally (hs/fence! ref))))

(deftype ^:no-doc RAtom [^long id family ^:volatile-mutable mta watch-owner]
  #?@(:clj
      [clojure.lang.IDeref
       (deref [this] (atom-op! this family id (fn [v] [v v])))
       clojure.lang.IRef
       (addWatch [this k f] (atom-watch-op! this family id watch-owner (watch-registration k f)) this)
       (removeWatch [this k] (atom-watch-op! this family id watch-owner #(dissoc % k)) this)
       (getWatches [this] (atom-watch-op! this family id watch-owner nil))
       (getValidator [this] (hs/fence! this) nil)
       (setValidator [this _] (try (throw (invalid-ex :validator "atoms take no validator"))
                                   (finally (hs/fence! this))))
       clojure.lang.IMeta
       (meta [this] (try mta (finally (hs/fence! this))))
       clojure.lang.IReference
       (alterMeta [this f args] (try (set! mta (apply f mta args)) mta (finally (hs/fence! this))))
       (resetMeta [this m] (try (set! mta m) m (finally (hs/fence! this))))
       clojure.lang.IAtom
       (swap [this f] (atom-op! this family id (fn [v] (let [n (f v)] [n n]))))
       (swap [this f a] (atom-op! this family id (fn [v] (let [n (f v a)] [n n]))))
       (swap [this f a b] (atom-op! this family id (fn [v] (let [n (f v a b)] [n n]))))
       (swap [this f a b xs] (atom-op! this family id (fn [v] (let [n (apply f v a b xs)] [n n]))))
       (compareAndSet [this o n] (atom-op! this family id (fn [v] (if (identical? v o) [n true] [v false]))))
       (reset [this n] (atom-op! this family id (fn [_] [n n])))
       clojure.lang.IAtom2
       (swapVals [this f] (atom-op! this family id (fn [v] (let [n (f v)] [n [v n]]))))
       (swapVals [this f a] (atom-op! this family id (fn [v] (let [n (f v a)] [n [v n]]))))
       (swapVals [this f a b] (atom-op! this family id (fn [v] (let [n (f v a b)] [n [v n]]))))
       (swapVals [this f a b xs] (atom-op! this family id (fn [v] (let [n (apply f v a b xs)] [n [v n]]))))
       (resetVals [this n] (atom-op! this family id (fn [v] [n [v n]])))]
      :cljs
      [IDeref (-deref [this] (atom-op! this family id (fn [v] [v v])))
       IMeta (-meta [_] mta)
       IWatchable
       (-add-watch [this k f] (atom-watch-op! this family id watch-owner (watch-registration k f)) this)
       (-remove-watch [this k] (atom-watch-op! this family id watch-owner #(dissoc % k)) this)
       (-notify-watches [_ _ _] nil)
       IReset (-reset! [this n] (atom-op! this family id (fn [_] [n n])))
       ISwap
       (-swap! [this f] (atom-op! this family id (fn [v] (let [n (f v)] [n n]))))
       (-swap! [this f a] (atom-op! this family id (fn [v] (let [n (f v a)] [n n]))))
       (-swap! [this f a b] (atom-op! this family id (fn [v] (let [n (f v a b)] [n n]))))
       (-swap! [this f a b xs] (atom-op! this family id (fn [v] (let [n (apply f v a b xs)] [n n]))))]))
#?(:clj (doseq [v [#'->RAtom]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc atom
  "A fork-safe atom in the current world. Values are strong; a value that
   references its wrapper makes that wrapper application-reachable. The
   one option is `:meta`; any other key (a `:validator` among them) is
   refused."
  [init & {:as opts}]
  (let [{:keys [meta]} (options :atom #{:meta} opts)]
    (require-body!)
    (let [w (require-creation-world :atom (current-world))
          id (alloc-id! w)
          family (g w rw/W-FAMILY)
          a (RAtom. id family meta (lt/owner))]
      ;; a creation item, like a source's: never a synchronous call into `w`,
      ;; so a callback under another world's gate can create here (spec §5.0,
      ;; effective world). The item holds `a` until it has registered it.
      ;; Admitted before T21 but processed after it, it stores nothing: the
      ;; atom is one of a released world.
      (host! w #(when-not (host-released? w)
                  (s! w rw/W-ATOMS (assoc (g w rw/W-ATOMS) id [(hs/weak a) init]))))
      (lt/clean-atom-on-collection! a family request-atom-sweep!)
      a)))

(defn ^:no-doc value-async
  "T22/H3: demands `h` through a host wait edge and calls `(cb v err?)` once
   it settles. Returns a fn that withdraws the wait (host-unawait): after it
   returns no delivery starts; one already claimed may still finish (§4.3).
   A release this call observes on its own thread throws
   :org.replikativ.spindel.core/released; one decided by another thread or
   after the return reaches `cb` as (cb e true). `cb` runs under the gate,
   while the world is processing (H3): it must not block (B7; spec §5.0,
   callback threads)."
  [h cb]
  (require-handle :value-async h)
  (refuse-refused! h)
  (let [w (world-of h)
        ev (volatile! nil)
        m (calling-frame)
        live (hs/flag true)
        cb (claimed live cb true)]
    (when-not (g w rw/W-RELEASED) (require-body!))
    (try
      (hgate :value-async h w
             (cond
               ;; withdrawn before the edge exists (the withdrawal ran
               ;; first, inline): nothing is installed
               (not (hs/flag? live)) nil
               ;; T21 first, before the operand is resolved (a released
               ;; unborn instance, a handle released meanwhile): no new host
               ;; wait after release, also from a cleanup slice. The calling
               ;; thread's own item refuses its caller, another thread's
               ;; delivers to the callback
               (g w rw/W-RELEASED) (release-refusal! w m cb)
               (g w rw/W-UNBORN)
               (aadd! (g w rw/W-CALLBACKS) [cb [(unborn-ex) true]])
               :else
               ;; read-only until it links an edge (SF4: no fork copy for a
               ;; read); §5.0: resolved once, refused or let go since the
               ;; call reaches the caller or the callback
               (if-let [[x d] (item-view w h)]
                 (cond
                   (consuming? d)
                   (aadd! (g w rw/W-CALLBACKS) [cb [(invalid-ex :value "a host read of a mailbox or semaphore (Z#54)") true]])
                   (stream? d)
                   (aadd! (g w rw/W-CALLBACKS) [cb [(stream-ex) true]])
                   (and (source? d) (not (deferred? d)))
                   (aadd! (g w rw/W-CALLBACKS) [cb (debtor-result d)])
                   :else
          ;; T22 allocates the host-wait edge first (the model's order); a
          ;; debtor that is settled consumes it at once, so no edge row is made.
                   (let [idle? (and (comp? d) (g d rw/C-IDLE))]
                     (if (and (not idle?) (settled? d))
                       (let [eid (alloc-id! w)]
                         (aadd! (g w rw/W-CALLBACKS) [cb (read-result w d)])
                         (commit! w [:host-await (g d rw/ID) eid]))
                       (let [d (rv w x)
                             e (link-host-demand! w rw/EK-WAIT cb d)]
                         (vreset! ev e)
                         (if (settled? d)
                           (do (fire-wait! w e)
                               (commit! w [:host-await (g d rw/ID) (g e rw/ID)]))
                           (do (commit! w [:host-await (g d rw/ID) (g e rw/ID)])
                               (demand! w d)))))))
                 (release-refusal! w m cb))))
      (finally (leave-calling-frame! m)))
    (refused! m)
    (fn []
      (hs/flag-set! live false)
      (withdraw!
       (fn []
         (hgate nil h w
                (when-let [e @ev]
                  (when (linked? w e)
                    (unlink! w e)
                    (commit! w [:host-unawait (g e rw/ID)]))))))
      nil)))

#?(:clj
   (defn ^:no-doc value
     "Host read (H3), JVM only: blocks the calling host thread on a host
      promise, outside the gate. Never call it inside a body (B7). With a
      timeout, returns `timeout-val` when the result is not there in time."
     ([h] (value h nil nil))
     ([h timeout-ms timeout-val]
      (when (processing-run*) (throw (invalid-ex :host-call "blocking value inside a body (B7)")))
      ;; R7: a callback runs under the gate; waiting there would deadlock
      (when (holding-gate?) (throw (invalid-ex :host-call "blocking value while processing a world (B7)")))
      (let [p (promise)
            unawait (value-async h (fn [v err?] (deliver p [v err?])))
            res (if timeout-ms (deref p timeout-ms :org.replikativ.spindel.core/timeout) @p)]
        (if (= :org.replikativ.spindel.core/timeout res)
          (do (unawait) timeout-val)
          (let [[v err?] res] (if err? (throw v) v)))))))

;; ---------------------------------------------------------------------------
;; Resources (T15, T17, T18): offload and timers

(defn- armed-set [w]
  (or (g w rw/W-ARMED) (let [s (hs/oset)] (s! w rw/W-ARMED s) s)))

(declare join! cancel-resource! resource-fire! resource-ack! op-cancel!)

(defn- set-ctl!
  "A resource's physical controller, owned by world `w` (copies elsewhere
   drop it, F1)."
  [w z ctl]
  (s! z rw/Z-CTL ctl)
  (s! z rw/Z-ORIGIN (g w rw/ID)))

(defn- consume-cleanup! [w r origin region sequence result inherited? delivery]
  (let [[expected current-region ticket _ k ek operation :as wait] (:wait (g r rw/R-FINS))]
    (when (and wait (= origin expected) (= region current-region (first (:pending (g r rw/R-FINS)))) (= sequence ticket)
               (= inherited? (not= origin (g w rw/ID))))
      (when-not inherited?
        (lt/with-ownership (g w rw/W-FAMILY) #(lt/remove-join! (:joins (g w rw/W-FAMILY)) (id-of w) (id-of r))))
      (s! r rw/R-FINS (dissoc (g r rw/R-FINS) :wait))
      (s! w rw/W-WAITING-FINALIZERS
          (not-empty (dissoc (g w rw/W-WAITING-FINALIZERS) (id-of r))))
      (s! r rw/R-SLICE true)
      (commit! w [:cleanup-complete origin (id-of r) region sequence
                  (if inherited? :forked (if (second result) :error :value)) [:opaque (first result)]
                  [:opaque (if (second result) ek k)] (if inherited? operation delivery)])
      (slice! r #(continue! result k ek)))))

(defn- drain-inherited-wait! [w]
  (let [pending (g w rw/W-INHERITED-WAITS)
        [rid basis] (first pending)]
    (s! w rw/W-INHERITED-WAITS (next pending))
    ;; A fork-local run may already have retired at first entry (T28).
    (when (get (g w rw/W-WAITING-FINALIZERS) rid)
      (let [r (rv w basis)
            [origin region sequence] (:wait (g r rw/R-FINS))]
        (consume-cleanup! w r origin region sequence [(forked-ex) true] true nil)))))

(defn- activate-dormant!
  "§8.1: a fork's inherited armed resources, at its first turn. A timer
   re-arms for its remaining time; any other resource (offload, external
   wait, savepoint: S3) never had a physical counterpart here: it fires err
   :org.replikativ.spindel.core/forked into its edges and joins at once. An instance's pending
   savepoint has fired by then (activate!)."
  [w]
  ;; C1 R1: inherited resources that were cancelling or fired but not yet
  ;; acknowledged have no counterpart here: they acknowledge now, without
  ;; touching the source's controller
  (when-let [zs (g w rw/W-DISCHARGE)]
    (s! w rw/W-DISCHARGE nil)
    (doseq [z0 zs]
      (let [z (rv w z0)]
        (when (not= rw/Z-ARMED (gl z rw/Z-PHASE))
          (resource-ack! w z)))))
  (when-let [zs (g w rw/W-DORMANT)]
    (s! w rw/W-DORMANT nil)
    (doseq [z0 zs]
      (let [z (rv w z0)]
        (when (== rw/Z-ARMED (gl z rw/Z-PHASE))
          (if (and (= :timer (g z rw/Z-KIND)) (g z rw/Z-DEADLINE))
            (let [left (max 0 (- (long (g z rw/Z-DEADLINE)) (hs/now-ms)))]
              (hs/oset-add! (armed-set w) (id-of z) z)
              (set-ctl! w z (hs/schedule! left (fn [] (join! w z [nil false])))))
            (let [ex (forked-ex)]
              ;; B3: the injection is recorded on this world's image of the
              ;; owning run before it fires (`forked-retry?`)
              (let [r (rv w (g z rw/OWNER))
                    k (g r rw/R-OF)]
                ;; only a realizer task's run consults it (K-LINK is fixed
                ;; at creation), so no other run keeps the error
                (when (and (task? k) (g k rw/K-LINK))
                  (s! r rw/R-FORKED [(g w rw/ID) ex])))
              (resource-fire! w z [ex true])
              (resource-ack! w z))))))))

(defn- drop-entries!
  "Removes the elements `x` of list `l` with `(pred x)`."
  [l pred]
  (loop [i (dec (acount l))]
    (when-not (neg? i)
      (when (pred (anth l i)) (hs/remove-at! l i))
      (recur (dec i)))))

(defn- retire-local-runs!
  "`retire-local!` up to its item."
  [w]
  (let [rs (into [] (comp (mapcat vals) (map #(rv w %))) (g w rw/W-RETIRE))
        ids (into #{} (map id-of) rs)
        mine? (fn [x] (contains? ids (id-of x)))
        zids (volatile! #{})]
    (s! w rw/W-RETIRE nil)
    ;; every run first, so that no retired run is filled or resumed below:
    ;; its activation goes (wait members unlinked), its resources with their
    ;; outstanding/dormant/discharge entries, its finalizers and slice
    (doseq [r rs]
      (drop-activation! w r)
      (when-let [zs (g r rw/R-RES)]
        (dotimes [i (acount zs)]
          (let [z (rv w (anth zs i))]
            (vswap! zids conj (id-of z))
            (some-> (g w rw/W-OUTSTANDING) (hs/oset-del! (id-of z)))
            (some-> (g w rw/W-ARMED) (hs/oset-del! (id-of z)))
            (unregister! w z)))
        (s! r rw/R-RES nil))
      (s! r rw/R-ACT rw/ACT-DONE)
      (run-ended! w r)
      (s! r rw/R-MODE 1)
      (s! r rw/R-SLICE false)
      (s! r rw/R-INFIN nil)
      (s! r rw/R-FINS nil))
    (s! w rw/W-WAITING-FINALIZERS (not-empty (apply dissoc (g w rw/W-WAITING-FINALIZERS) ids)))
    (let [zids @zids
          res? (fn [z] (contains? zids (id-of z)))]
      (when (seq zids)
        (s! w rw/W-DORMANT (seq (remove res? (g w rw/W-DORMANT))))
        (s! w rw/W-DISCHARGE (seq (remove res? (g w rw/W-DISCHARGE)))))
      (drop-entries! (g w rw/W-START) mine?)
      (drop-entries! (g w rw/W-RESUME) #(mine? (g % rw/A-RUN)))
      (drop-entries! (g w rw/W-CLEANUP) (fn [[x ek]] (if ek (mine? x) (res? x)))))
    ;; the debtor side (T10): a task without a result fails; inherited host
    ;; waits are the parent's and are not called (Z#45)
    ;; (one error per commit: the item's value, as the model's `retire-local v`)
    (let [ex (forked-local-ex)]
      (doseq [r rs] (finish-task! w (rv w (g r rw/R-OF)) ex true)))
    ;; T13: the runs retire, their scopes close with their sources (Z#18)
    ;; and go, and the tasks complete (C1c)
    (doseq [r rs] (retire! w r))))

(defn- retire-local!
  "Z#77 T28 `[:retire-local]`, at a fork's first gate entry: the fork-local
   runs it inherited (W-RETIRE) are removed without running anything: no
   slice, finalizer, cleanup slice, host callback, resource fire or
   acknowledgement, timer re-arm. A task without a result fails with
   :org.replikativ.spindel.core/forked (fork-local), which its inherited waiters receive; the run
   scopes close with the sources they own (Z#18). Everything else stays."
  [w]
  (holding-supply w #(retire-local-runs! w))
  (commit! w [:retire-local])
  (maybe-complete! w))

(defn- new-resource!
  "T17: an outstanding resource owned by `r`, with `at = R.effect-index`."
  [w id r kind at]
  (let [z (debtor-row w id rw/T-RES rw/Z-SIZE r 0 at 0)]
    (s! z rw/Z-KIND kind)
    (s! z rw/Z-PHASE rw/Z-ARMED)
    (hs/oset-add! (armed-set w) (id-of z) z)
    (hs/oset-add! (or (g w rw/W-OUTSTANDING) (let [o (hs/oset)] (s! w rw/W-OUTSTANDING o) o))
                  (id-of z) z)                         ; C1 R1: until acknowledged
    (aadd! (or (gm r rw/R-RES) (let [l (alist)] (s! r rw/R-RES l) l)) z)
    (register! w z)))

(defn- resource-fire!
  "T18: an armed resource fires once; its wait edges fire (Z#6)."
  [w z res]
  (if (== rw/Z-ARMED (gl z rw/Z-PHASE))
    (let [[v err?] res]
      ;; §10.10 T4: a savepoint that fires ends roots 5 and 6 for its run's entity
      (when (= :savepoint (g z rw/Z-KIND))
        (when-let [r (g z rw/OWNER)] (purple! w (g (peek-row w r) rw/R-OF))))
      (s! z rw/Z-PHASE rw/Z-FIRED)
      (hs/oset-del! (armed-set w) (id-of z))
      (s! z rw/Z-RESULT v)
      (s! z rw/Z-ERR (boolean err?))
      (let [outs (acopy (g z rw/OUTS))]
        (dotimes [i (acount outs)] (fire-wait! w (rv w (anth outs i)))))
      (commit! w [:resource-fire (g z rw/ID) (if err? 2 1) [:opaque v]]))
    (refuse! w [:resource-fire (g z rw/ID)])))

(defn- resource-ack!
  "T15: the resource has joined; its run may retire (T13)."
  [w z]
  (if (pos? (acount (g z rw/OUTS)))
    (refuse! w [:resource-ack (g z rw/ID)])
    (let [r (rv w (g z rw/OWNER))
          zs (gm r rw/R-RES)
          i (idx-of zs z)]
      (when-not (neg? i)
        (hs/remove-at! zs i)
        (when (zero? (acount zs)) (s! r rw/R-RES nil))
        (some-> (g w rw/W-OUTSTANDING) (hs/oset-del! (id-of z)))
        ;; joined: nothing reads its controller any more (an op's result
        ;; and hooks, an external cancel fn, a publication's cell), and the
        ;; row may outlive it in its forks' token cells
        (s! z rw/Z-CTL nil)
        (unregister! w z)
        ;; T15, then T13 within the item (Z#55)
        (retire-check! w r)
        (commit! w [:resource-ack (g z rw/ID)])))))

(defn- take-dormant! [w z]
  (when-let [zs (g w rw/W-DORMANT)]
    (let [id (id-of z)]
      (when (some #(== id (id-of %)) zs)
        (s! w rw/W-DORMANT (seq (remove #(== id (id-of %)) zs)))
        true))))

(defn- external-cancel!
  "R2: tells an external operation to cancel. True when it provably will not
   complete (its cancel fn answered :joined): the resource joins now."
  [{:keys [cancel flag ^objects cell]}]
  (if (hs/flag? flag)
    false                                   ; its completion is in flight and acks
    (let [r (when cancel (try (cancel) (catch #?(:clj Throwable :cljs :default) _ nil)))]
      (if (and (= :joined r) (hs/flag-cas! flag false true))
        (do (aset cell 0 nil) (aset cell 1 nil) true)
        false))))

(defn- cancel-resource!
  "T14: an armed resource is told to cancel. One that provably never started
   (or whose timer was unscheduled) joins at once; a running offload is
   interrupted and joins when its function returns. An await-op that
   delivered its result but has not finished is cancelled too (C1): its
   hooks run, and a detached one joins at once."
  [w z]
  (when (and (== rw/Z-FIRED (gl z rw/Z-PHASE)) (= :op (g z rw/Z-KIND)))
    (when-let [c (:op (g z rw/Z-CTL))]
      (when (op-cancel! c) (aadd! (g w rw/W-CLEANUP) [z]))))
  (when (== rw/Z-ARMED (gl z rw/Z-PHASE))
    (s! z rw/Z-PHASE rw/Z-CANCELLING)
    (hs/oset-del! (armed-set w) (id-of z))
    (let [ctl (g z rw/Z-CTL)
          ;; §8.1: an inherited resource still dormant here holds the source's
          ;; controller; it joins at once and never touches that controller
          joined? (or (take-dormant! w z)
                      (cond (nil? ctl) true
                            ;; a savepoint whose run is cancelled (T14: abandoned, a
                            ;; scope closed, T21): its publication is no longer
                            ;; pending; its basis stays an anchor until S9
                            (:publication ctl) (let [[state wc] (:publication ctl)]
                                                 (when (compare-and-set! state :pending :abandoned)
                                                   ;; a collected publication holds no world
                                                   (when-let [^objects cell (hs/deref-weak wc)]
                                                     (aset cell 0 nil)))
                                                 true)
                            (hs/timer? ctl) (hs/unschedule! ctl)
                            (:external ctl) (external-cancel! ctl)
                            (:op ctl) (op-cancel! (:op ctl))
                            :else (hs/ctl-cancel! ctl)))]
      ;; the acknowledgement is its own item, after the cancelling one
      (when joined? (aadd! (g w rw/W-CLEANUP) [z])))))

(defn- arm-and-park!
  "T17 then T6 on the new resource, one effect and one commit (Z#55): the
   resource, its activation and the wait edge, in that id order."
  [r kind k ek start!]
  (let [w (processing-world*)
        at (next-at! r)
        zid (alloc-ids! w 3)
        z (new-resource! w zid r kind at)
        aid (inc zid)
        members (object-array 1)
        a (new-activation! w aid r :one k ek members (object-array 1) 1)
        e (link-id! w (inc aid) rw/EK-WAIT a z at)]
    (aset members 0 e)
    (park! r a)
    (s! a rw/A-INLINE false)
    (commit! w [:arm (g r rw/ID) kind [:opaque k] (g z rw/ID)])
    (notify-blocked! (rv w (g r rw/R-OF)) 0)
    (start! w z)
    nil))

(defn- join! [w z res]
  ;; the callback captured the row before any later fork: resolve it in `w`
  ;; a completion, not an admission: accepted after release (T21, L2)
  (internal! w #(let [z (rv w z)] (resource-fire! w z res) (resource-ack! w z))))

(defn ^:no-doc offload-effect!
  "`(offload f)`: runs the plain function `f` on the world's executor,
   outside every world (§4.3). `f` must not call into the world
   synchronously; it may enqueue ingress. It is submitted after the gate, as
   await-op's start: an executor that runs it in the caller still runs it
   outside the world's processing. H2 capacity: an `f` that waits for the
   world's progress (an item it enqueued) needs the drain to run on another
   worker than its own: a `:pool` of its own threads, or a world executor
   with a worker to spare (not a single-worker pool, nor a direct `:pool`
   on one). The one option is `:pool` (JVM only)."
  [f opts k ek]
  (if-let [refusal (or (option-error :offload #{:pool} #{:pool} opts) (finalizer-refusal))] (ek refusal)
          (if-let [r (valid-run)]
            (arm-and-park!
             r :offload k ek
             (fn [w z]
               (let [ctl (hs/offload-ctl)
                     ;; :pool runs f on another executor than the world's (M6 R8, blocking)
                     ex (or (:pool opts) (g w rw/W-EXEC))]
                 (set-ctl! w z ctl)
                 (aadd! (g w rw/W-AFTER)
                        #(hs/execute-or! ex
                                         ;; a rejecting executor fails the effect (old blocking)
                                         (fn [t] (hs/ctl-cancel! ctl) (join! w z [t true]))
                                         (fn []
                                           (when (hs/ctl-start! ctl)
                                             (let [res (try [(f) false] (catch #?(:clj Throwable :cljs :default) t [t true]))]
                                               #?(:clj (do (hs/ctl-finish! ctl) (join! w z res))
                                                  ;; a returned promise is awaited (old blocking on JS)
                                                  :cljs (if (and (not (second res)) (instance? js/Promise (first res)))
                                                          (.then (first res)
                                                                 (fn [v] (hs/ctl-finish! ctl) (join! w z [v false]))
                                                                 (fn [e] (hs/ctl-finish! ctl) (join! w z [e true])))
                                                          (do (hs/ctl-finish! ctl) (join! w z res))))))))))))
            (unwind! ek))))

(defn ^:no-doc sleep-effect!
  "`(sleep ms)`: a timer resource."
  [ms k ek]
  (if-let [refusal (finalizer-refusal)] (ek refusal)
          (if-let [r (valid-run)]
            (arm-and-park!
             r :timer k ek
             (fn [w z]
               (s! z rw/Z-DEADLINE (+ (hs/now-ms) (long ms)))
               (set-ctl! w z (hs/schedule! ms (fn [] (join! w z [nil false]))))))
            (unwind! ek))))

(defn ^:no-doc external-effect!
  "R2 `(external f)`: parks on an external operation. After the commit, under
   the gate, `(f complete!)` is called once; it must be finite and must not
   block, and returns nil or a cancel fn. `(complete! v)` / `(complete! e
   true)` may be called from any thread, once (later calls do nothing), and
   drops its references to the world once used. On cancel the cancel fn is
   called (also under the gate): `:joined` means the operation will not
   complete and the resource joins at once; anything else waits for the
   physical completion, whose value is dropped. If `f` throws, the effect
   fails with that error."
  [f k ek]
  (if-let [refusal (finalizer-refusal)] (ek refusal)
          (if-let [r (valid-run)]
            (arm-and-park!
             r :external k ek
             (fn [w z]
               (let [cell (doto (object-array 2) (aset 0 w) (aset 1 z))
                     flag (hs/flag false)
                     complete! (fn complete!
                                 ([v] (complete! v false))
                                 ([v err?]
                                  (when (hs/flag-cas! flag false true)
                                    (let [w (aget cell 0) z (aget cell 1)]
                                      (aset cell 0 nil) (aset cell 1 nil)
                                      (when w (join! w z [v (boolean err?)]))))
                                  nil))
                     ctl {:external true :flag flag :cell cell}]
                 (set-ctl! w z ctl)
                 ;; a flag, not the thrown value: CLJS may throw nil or false
                 (let [[x threw?] (try [(f complete!) false] (catch #?(:clj Throwable :cljs :default) t [t true]))]
                   (if threw?
                     (complete! x true)
                     (when (fn? x)
                       (set-ctl! w z (assoc ctl :cancel x))))))))
            (unwind! ek))))

;; ---------------------------------------------------------------------------
;; await-op (C1 W5/R3): a partial-cps op `(fn [resolve reject])` as a resource
;; with a controller. Start and cancel are arbitrated atomically; the result
;; (first resolve/reject) fires the resource; the resource acknowledges only
;; when start has returned, every committed cancel hook has returned, and the
;; op settled (or was cancelled before it started). `:detach` waives the
;; physical join. Start and hooks run on the world's executor after the gate.

(def ^:private ^:dynamic *op-ctl* nil)

(defn ^:no-doc can-register-cancel-hook?
  "Whether `on-cancel!` may register a hook here: inside an `await-op` op's
   start, also after a cancel was requested."
  [] (some? *op-ctl*))

;; controller: [0 state :new|:started|:never  1 cancelled?  2 result
;;              3 start-returned?  4 hooks  5 hooks-pending  6 acked?
;;              7 detach?  8 world  9 resource  10 executor  11 optional terminal flag
;;              12 join-before-resume?]
(defn- op-physically-done? [^objects c]
  (and (zero? (long (aget c 5)))
       ;; cancelled before it started, or started, returned and settled (a
       ;; cancellation after start still waits for the physical result)
       (or (= :never (aget c 0))
           (and (aget c 3) (some? (aget c 2))))))

(defn- op-finish!
  "Acknowledges the resource once every part of the op is done."
  [^objects c]
  (let [wz (rw/locking-row c
                           (when (op-physically-done? c)
                             (when-let [done (aget c 11)] (hs/flag-set! done true))
                             (when-not (aget c 6)
                               (aset c 6 true)
                               (let [wz [(aget c 8) (aget c 9)]] (aset c 8 nil) (aset c 9 nil) wz))))]
    (when-let [[w z] wz]
      ;; the result's fire may still be queued: fire it here if not (the
      ;; fire item then finds the resource fired), so the ack never precedes it
      (when w (internal! w #(let [z (rv w z)
                                  res (rw/locking-row c (when-not (aget c 1) (aget c 2)))]
                              (when (and res (== rw/Z-ARMED (gl z rw/Z-PHASE))) (resource-fire! w z res))
                              (resource-ack! w z)))))))

(defn- op-run-hook!
  "Runs the cancel hook `f` of the op `c`: its pending count ends however
   the hook or its report ends."
  [^objects c f]
  (try (dispatching f)
       (catch #?(:clj Throwable :cljs :default) t (report! "await-op cancel hook" t))
       (finally
         (rw/locking-row c (aset c 5 (#?(:clj num :cljs identity) (dec (long (aget c 5))))))
         (op-finish! c))))

(defn- op-settle!
  "resolve/reject: the first result fires the resource (dropped after
   cancellation or detachment)."
  [^objects c v err?]
  (let [fire (rw/locking-row c
                             (when (nil? (aget c 2))
                               (aset c 2 [v (boolean err?)])
                               ;; Joined waits use op-finish!'s single fire + ack
                               ;; item. An early fire could resume into S8 while
                               ;; this resource still belongs to the run.
                               (when-not (or (aget c 1) (aget c 12)) [(aget c 8) (aget c 9)])))]
    (when-let [[w z] fire]
      (when w (internal! w #(let [z (rv w z)] (when (== rw/Z-ARMED (gl z rw/Z-PHASE)) (resource-fire! w z [v (boolean err?)]))))))
    (op-finish! c)))

(defn ^:no-doc on-cancel!
  "Inside an `await-op` op's start: registers `f` to run once when the op is
   cancelled. Hooks run on the executor, outside every world (on the
   dispatching thread if submitting one throws), each once, and the op's
   join waits for them. If the op is already cancelled, `f` is delivered at
   registration (spec §5.0): registered under a gate (from an item the
   start reached inline), it runs after that gate; otherwise synchronously
   on the registering thread."
  [f]
  (let [^objects c (or *op-ctl* (throw (invalid-ex :on-cancel "on-cancel! outside an await-op start")))
        now? (rw/locking-row c
                             (if (aget c 1)
                               (do (aset c 5 (#?(:clj num :cljs identity) (inc (long (aget c 5))))) true)
                               (do (aset c 4 (conj (aget c 4) f)) false)))]
    ;; counted pending (above) until it has run, also when deferred
    (when now? (after-gate! #(op-run-hook! c f)))
    nil))

(defn- op-cancel!
  "T14 on an :op resource, under the gate. True when it joins at once
   (cancelled before start, or detached). Cancellation and physical
   completion contend on the controller: once `op-finish!` claimed the
   acknowledgement (the op is physically done, its ack item in flight),
   cancellation commits no hook; hooks committed first hold the claim back
   until they return."
  [^objects c]
  (let [[hooks joined?]
        (rw/locking-row c
                        (if (or (aget c 1) (aget c 6))
                          [nil false]
                          (do (aset c 1 true)
                              (let [before? (= :new (aget c 0))
                                    hooks (aget c 4)]
                                (when before? (aset c 0 :never))
                                (aset c 4 [])
                                (aset c 5 (#?(:clj num :cljs identity) (+ (long (aget c 5)) (count hooks))))
                                (if (or before? (aget c 7))
                                  (do (aset c 6 true) (aset c 8 nil) (aset c 9 nil) [hooks true])
                                  [hooks false])))))]
    (when (seq hooks)
      (let [ex (aget c 10)]
        (aadd! (g (processing-world*) rw/W-AFTER)
               ;; each hook on its own: a failed submission runs that hook
               ;; here (once), and never skips the others
               #(doseq [f hooks]
                  (isolated! "cancel hook submission"
                             (fn [] (hs/execute-or! ex (fn [_] (op-run-hook! c f)) (fn [] (op-run-hook! c f)))))))))
    joined?))

(defn ^:no-doc await-op-effect!
  "Await an operation. :join-before-resume? delays delivery through its physical join."
  [op opts k ek]
  (if-let [refusal (or (option-error :await-op #{:detach? :join-before-resume?} #{} opts) (finalizer-refusal))] (ek refusal)
          (if-let [r (valid-run)]
            (let [#?@(:clj [frame (thread-frame)])]
              (arm-and-park!
               r :op k ek
               (fn [w z]
                 (let [ex (g w rw/W-EXEC)
                       c (object-array [:new false nil false [] 0 false (boolean (:detach? opts)) w z ex nil
                                        (boolean (:join-before-resume? opts))])
                       ;; the start's accounting ends however the start ends
                       start (fn []
                               (try
                                 (when (rw/locking-row c (when (= :new (aget c 0)) (aset c 0 :started) true))
                                   (try
                                     ;; B10: the run's bindings, plus the originating world
                                     #?(:clj (let [prev (clojure.lang.Var/getThreadBindingFrame)]
                                               (clojure.lang.Var/resetThreadBindingFrame frame)
                                               (try (push-thread-bindings {#'*op-ctl* c #'*world* w})
                                                    (try (dispatching #(op (fn [v] (op-settle! c v false)) (fn [e] (op-settle! c e true))))
                                                         (finally (pop-thread-bindings)))
                                                    (finally (clojure.lang.Var/resetThreadBindingFrame prev))))
                                        :cljs (binding [*op-ctl* c *world* w]
                                                (dispatching #(op (fn [v] (op-settle! c v false)) (fn [e] (op-settle! c e true))))))
                                     (catch #?(:clj Throwable :cljs :default) t (op-settle! c t true))
                                     (finally (rw/locking-row c (aset c 3 true)))))
                                 (finally (op-finish! c))))]
                   (set-ctl! w z {:op c})
                   (aadd! (g w rw/W-AFTER)
                          #(hs/execute-or! ex
                                           ;; a rejecting executor fails the op
                                           (fn [t] (rw/locking-row c (aset c 0 :never)) (op-settle! c t true))
                                           start))))))
            (unwind! ek))))

;; ---------------------------------------------------------------------------
;; World completion (C1, c1-cancellation-joins-design.md W1-W2, R1-R2): a world
;; is complete when it is released, none of its runs is unretired and every
;; child world it owns is complete or was collected. Cancellation settles at
;; once (T14); completion is when the work has physically stopped.

(declare owned-done! dispatch-after! world-close-failures close-owner)

(defn- close-event! [w event]
  (let [[previous _] (swap-vals! (:close-events (g w rw/W-FAMILY)) conj event)]
    (count previous)))

(defn- acknowledge-child! [o token reason]
  (let [debt (hs/kids-add! (g o rw/W-KIDS) -1)]
    (when (logging? o)
      (close-event! o [:ack (id-of o) (aget ^objects token 4) reason debt]))))

(defn- kid-done!
  "Child token `t` ends once (the child completed, or was collected): its
   owner's obligation ends. Completion calls this after the child's gate and
   collection off the collector (`kid-collector`). Transfer uses the same acknowledgement
   for the old token or a rolled-back reservation. A counted child also
   needs [:owned-done s child] in owner ingress before its scope can close.
   `async?`: from the engine lane after a gate, the owner's item is queued
   and its turn scheduled, never run on this thread (the turn could run the
   owner's callbacks, which may block)."
  ([t reason] (kid-done! t reason false))
  ([^objects t reason async?]
   (when (hs/flag-cas! (aget t 1) false true)
     (when-let [o (hs/deref-weak (aget t 0))]
      ;; Request and direct acknowledgement linearize under the same lock.
      ;; Only a counted scope or pending close needs an owner turn.
       (let [pending? (with-close-lock o #(if (g o rw/W-CLOSE)
                                            true
                                            (do (acknowledge-child! o t reason) false)))
             sid (aget t 2)]
         (when (or pending? sid)
           (let [item (fn []
                        (when pending?
                          (when-let [pending (g o rw/W-CLOSING-KIDS)]
                            (s! o rw/W-CLOSING-KIDS (not-empty (dissoc pending t))))
                          (with-close-lock o #(acknowledge-child! o t reason)))
                        (when sid (owned-done! o sid (aget t 3)))
                        (maybe-complete! o))]
             ;; collected (H2: never an inline turn, `kid-collector`) or
             ;; from the engine lane: queued, the owner's drainer runs it
             (if (or async? (= reason :collected))
               (do (hs/mpsc-add! (ingress o) item) (handoff! o))
               (dispatch-after! o item)))))))))

(defn- announce-completion-at-discard!
  "E4 (§5.1), the exception to H2's announcement contract, under the gate:
   a discarded unborn instance satisfies `complete?`, `on-complete` and
   `await-complete` at once, before its physical close publishes (that
   waits for its accepted child acks). The same announcement transition
   (`announce-completion!`); the subscriptions it takes are delivered after
   the gate, later ones at once."
  [w]
  (doseq [[live cb] (announce-completion! w)]
    (aadd! (g w rw/W-AFTER) (sub-after live cb))))

(defn- complete-host-joins!
  "W-COMPLETE and the host joins. Completion itself is announced (on-complete,
   await-complete) only by the terminal publication (`publish-close-outcome!`,
   H2), never on W-COMPLETE alone, except at an unborn instance's discard
   (E4, `announce-completion-at-discard!`). Its early abandonment of its
   host joins is delivered here."
  [w]
  (when-not (g w rw/W-COMPLETE)
    ;; a release store, read by `complete-acq?` (H2): a handoff that reads it
    ;; true sees what preceded completion, and a producer whose install
    ;; synchronizes with that handoff's slot write (its retraction) reads it
    ;; true in turn: happens-before is transitive, a plain flag is not
    (hs/set-release! w rw/W-COMPLETE true)
    ;; released and complete: its handles no longer reach it, so a snapshot
    ;; that keeps one (a basis, a body's capture, a cached handle) keeps no
    ;; released world. Not at T21 itself: joins are accepted until completion
    (let [^objects anchor (g w rw/W-ANCHOR)] (aset anchor 0 nil))
    ;; C1c: host joins still pending name tasks that never run again (an
    ;; unborn instance's copies): abandoned, delivered with the world
    (when-let [m (g w rw/W-JOIN-SUBS)]
      (s! w rw/W-JOIN-SUBS nil)
      (doseq [subs (vals m)] (deliver-subs! w subs)))))

(declare notify-close-observers!)

(defn- publish-close-outcome!
  "Engine lane, in this order: publishes the terminal report (later
   subscribers are told at once); delivers the engine's own close
   subscribers (`EngineAfter`: a finalizer's close join through the
   built-in adapter, which enqueues and hands off); announces completion
   (H2, `announce-completion!`: read by the public `complete?`,
   await-complete's fast path and registrations), taking the completion
   subscriptions in the same step (later ones are delivered at once by
   their own gate) and delivering the engine waits taken; then
   acknowledges the owner, whose turn is scheduled, never run on this
   thread. Announced before the acknowledgement: an owner's completion is
   announced only after its owned worlds' (structured completion). Returns
   the public observers and completion callbacks for the action lane:
   [observers callbacks] (after the acknowledgement, as a child subscriber
   may wait for that owner)."
  [state report owner-token w]
  (let [[pending _] (reset-vals! state {:outcome report})
        subs (:subscribers pending)
        engine? (fn [[_ cb]] (instance? EngineAfter cb))]
    (notify-close-observers! (filter engine? subs) report)
    (let [taken (announce-completion! w)]
      (doseq [[live cb] taken]
        (when (and (engine? [live cb]) (hs/flag-cas! live true false))
          (isolated! "completion wait" cb)))
      (when owner-token (isolated! "owner acknowledgement" #(kid-done! owner-token :done true)))
      [(into [] (remove engine?) subs) (into [] (remove engine?) taken)])))

(defn- notify-completion!
  "Action lane: the public completion callbacks the publication took."
  [subs]
  (doseq [[live cb] subs]
    (when (hs/flag-cas! live true false)
      (isolated! "completion callback" cb))))

(defn- notify-close-observers! [subscribers report]
  (doseq [[live notify] subscribers]
    (when (hs/flag-cas! live true false)
      (isolated! "close observer" #(notify report)))))

(defn- owner-path
  "The ids of `w` and its close owners (§9 request path): `w`, its owner,
   the owner's owner, ..., built without lazy sequences."
  [w]
  (loop [x w acc (transient [])]
    (if x (recur (close-owner x) (conj! acc (id-of x))) (persistent! acc))))

(defn- maybe-complete!
  "Publish physical closure once local cleanup and every accepted child have
   retired. An unborn world's host joins may have been abandoned already.
   `retired` names the run whose retirement inside an item called this: the
   verify journal then places the terminal after that item's commit."
  ([w] (maybe-complete! w nil))
  ([w retired]
   (when-not (or (not (g w rw/W-RELEASED)) (g w rw/W-CLOSE))
     (throw (invalid-ex :invariant "released world without a close request")))
   (when (and (g w rw/W-RELEASED)
              (or (g w rw/W-UNBORN) (zero? (gl w rw/W-RUNS)))
              (zero? (hs/kids-count (g w rw/W-KIDS)))
              (nil? (g w rw/W-OWNED-N))
              (or (g w rw/W-UNBORN) (nil? (g w rw/W-NORMALIZE)))
              (nil? (:outcome (g w rw/W-CLOSE))))
     (when (logging? w)
       (close-event! w [:terminal (id-of w) (acount (g w rw/W-LOG))
                        (hs/kids-count (g w rw/W-KIDS)) retired]))
     (let [report (if (g w rw/W-CLOSE-FAILURES) (world-close-failures w) [])
           state (lt/with-ownership
                   (g w rw/W-FAMILY)
                   #(with-close-lock
                      w
                      (fn []
                        (let [request (g w rw/W-CLOSE)]
                          (s! w rw/W-CLOSE
                              (assoc request :outcome report
                                     :path (owner-path w)
                                     :cut (when (logging? w) (count @(:owner-events (g w rw/W-FAMILY))))))
                          (s! w rw/W-PUB-WORLD nil)
                          (:result request)))))]
      ;; Record terminal authority before removing the owner edge. Publish
      ;; to host observers only after this gate (and any enclosing gate).
       (s! w rw/W-CLOSE-FAILURES nil)
       (let [owner-token (some-> (g w rw/W-KID-TOKEN) (hs/kid-finish! :done))
             public (volatile! nil)]
         ;; the owner waits for this acknowledgement: engine lane; the
         ;; observers and completion callbacks are user callbacks, in their
         ;; place among the actions
         (aadd! (g w rw/W-AFTER) (EngineAfter. #(vreset! public (publish-close-outcome! state report owner-token w))))
         (aadd! (g w rw/W-AFTER) #(let [[observers callbacks] @public]
                                    (notify-close-observers! observers report)
                                    (notify-completion! callbacks)))))
     (complete-host-joins! w))))

(defn- owned-done!
  "C1c stage B: the counted child `cid` of scope `sid` completed or was
   collected: the count drops, and the scope goes if nothing else keeps it
   (Z#18). An internal item, accepted after release."
  [w sid cid]
  (let [m (g w rw/W-OWNED-N)]
    (when-let [[s n] (get m sid)]
      (s! w rw/W-OWNED-N (if (== 1 (long n)) (not-empty (dissoc m sid)) (assoc m sid [s (dec (long n))])))
      ;; a finished world's scopes are gone with its lineage (SF2)
      (when (and (== 1 (long n)) (not (g w rw/W-FINISHED)))
        (when-let [s (rv w s)] (remove-scope-if-empty! w s)))
      (commit! w [:owned-done sid cid])
      (maybe-complete! w))))

(defn- normalize!
  "C1c stage B: a fork's first turn (an instance's activation) drains the
   counts it inherited: each owner scope goes if nothing else keeps it (Z#18)."
  [w]
  (when-let [m (g w rw/W-NORMALIZE)]
    (s! w rw/W-NORMALIZE nil)
    (doseq [s (vals m)] (when-let [s (rv w s)] (remove-scope-if-empty! w s)))
    (commit! w [:normalize])
    (maybe-complete! w)))

(defn- kid-collected!
  "C1 R2: a fork or instance was collected (its world's single collection
   action): if its owner accepted it and it never completed, the obligation
   ends (abandoned, F2). Runs outside every gate."
  [kc]
  (when-let [t (hs/kid-finish! kc :collected)] (kid-done! t :collected)))

(defn- kid-collector
  "The collection action's owner acknowledgement for a world's kid cell,
   built in its own function: a JS closure shares its enclosing function's
   context, so one made in fork-world* would also hold the child world and
   keep it alive (the FinalizationRegistry holds the action strongly).
   JVM: submitted to spindel's executor before the acknowledgement (it takes
   the owner's close monitor and hands the owner off, H2); JS: an explicit
   enqueue and a macrotask handoff, in the callback."
  [kc]
  (fn [] #?(:clj (hs/off-collector! #(kid-collected! kc))
            :cljs (kid-collected! kc))))

(defn- reserve-child!
  "Reserve under the owner's close monitor. The owner's gate serializes
   local admissions with T21. A foreign admission also checks the request
   cut while holding this monitor."
  [w child sid route]
  (let [counter (or (g w rw/W-KIDS)
                    (let [k (hs/kids)] (s! w rw/W-KIDS k) k))
        debt (hs/kids-add! counter 1)
        token [(hs/weak w) (hs/flag false) sid (id-of child)]]
    (object-array
     (cond-> token
       (logging? w) (conj (close-event! w [:reserve (id-of w) (id-of child) debt route
                                           (when (not= route :foreign) (acount (g w rw/W-LOG)))]))))))

(defn- accept-child! [w child sid]
  (let [t (with-close-lock w #(reserve-child! w child sid :local))]
    (when-not (install-owner-edge! child w nil t) (kid-done! t (hs/kid-token (g child rw/W-KID-TOKEN))))))

(defn- publish-owned-child!
  "Reserve the owner's debt before publishing its holder through ingress.
   T21 can run between these steps. The reservation survives that cut."
  [owner child publish]
  (let [token (with-close-lock
                owner
                #(if (or (g owner rw/W-CLOSE) (g owner rw/W-SHUT))
                   (do (when (logging? owner)
                         (close-event! owner [:reserve (id-of owner) (id-of child) nil :foreign nil]))
                       nil)
                   (reserve-child! owner child nil :foreign)))]
    (when (and token (not (install-owner-edge! child owner nil token)))
      (kid-done! token (hs/kid-token (g child rw/W-KID-TOKEN))))
    (when publish
      (try (publish)
           (catch #?(:clj Throwable :cljs :default) e
             (s! child rw/W-SHUT :released)
             (request-close! child nil)
             (throw e))))
    (if token
      ;; a released owner closes the child without reading its root scope:
      ;; a finished owner no longer sees inherited rows (SF2)
      (dispatch-after! owner #(if (g owner rw/W-RELEASED)
                                (close-owned-child! owner child)
                                (hold-child! owner (rv owner (g owner rw/W-ROOT)) child false)))
      (request-close! child nil))))

(defn- dispatch-after!
  "Dispatch an already admitted or internal item without taking two gates: from inside
   another world's gate it is scheduled after that gate is left."
  [w f]
  (if (and (holding-gate?) (not (identical? w (processing-world*))))
    (do (hs/mpsc-add! (g w rw/W-INGRESS) f)
        (aadd! (g (processing-world*) rw/W-AFTER) w))
    (ingress* w f false)))

(defn ^:no-doc on-complete
  "W2: calls `(cb)` once, after the gate, when world `w` is complete
   (released, all its runs retired, its owned worlds complete) and its
   terminal close is published (H2: completion is announced only by the
   publication; a discarded unborn instance at its discard, E4). If it
   already is, `cb` is delivered through an item of `w`, after that item's
   gate. Accepted after release. Returns a fn
   that withdraws it. `cb` is an after-gate action: it runs on the
   thread that unlocks the gate where it became due (a drainer, or a host
   thread whose operation combined inline there, H1). It must not wait for
   any host thread to make progress, since it may be running on that
   thread; it may wait for engine progress (spec §5.0, callback threads)."
  [w cb]
  (require-body!)
  (require-world :on-complete w)
  (let [live (hs/flag true)]
    (dispatch-after! w (fn []
                         ;; before the announcement (also once W-COMPLETE is
                         ;; set) the subscription waits for it; after, it is
                         ;; delivered at once, after this gate
                         (let [[old _] (swap-vals! (g w rw/W-COMPLETE-SUBS)
                                                   (fn [v]
                                                     (if (identical? v completion-announced)
                                                       v
                                                       ;; withdrawn entries are pruned as the list grows
                                                       (conj (if (and (>= (count v) 16) (zero? (mod (count v) 16)))
                                                               (filterv (comp hs/flag? first) v)
                                                               v)
                                                             [live cb]))))]
                           (when (identical? old completion-announced)
                             (aadd! (g w rw/W-AFTER) (sub-after live cb))))))
    (fn [] (hs/flag-set! live false) nil)))

(defn ^:no-doc idle?
  "W6: a snapshot of world `w`: nothing runnable, no cleanup queued, no
   outstanding resource in any phase, nothing dormant and no queued ingress.
   Parked runs may remain (waiting on deferreds, positions, ...): idle is not
   complete. To wait for work to stop, release and use `on-complete`."
  [w]
  (host-call-for! :idle? w #(and (not (work-pending? w))
                                 (let [o (g w rw/W-OUTSTANDING)] (or (nil? o) (zero? (hs/oset-count o))))
                                 (nil? (g w rw/W-DORMANT))
                                 (nil? (g w rw/W-DISCHARGE)))))

(defn ^:no-doc world-close-failures
  "The current close report, in stable run and lexical unwind order.
   Each entry identifies the run, region, release index and failure."
  [w]
  (require-world :world-close-failures w)
  (let [[outcome entries] (with-close-lock w #(vector (:outcome (g w rw/W-CLOSE)) (g w rw/W-CLOSE-FAILURES)))]
    (or outcome
        (into [] (mapcat (fn [[run failures]]
                           (map (fn [[region release error]]
                                  {:run run :region region :release release :error error}) failures)))
              entries))))

(defn ^:no-doc complete?
  "Whether world `w`'s completion (W1) is announced (H2): its terminal close
   is published, or it is an unborn instance discarded (E4). A snapshot."
  [w]
  (require-world :complete? w)
  (announced? w))

(defn ^:no-doc complete-mark?
  "Engine layers: whether world `w` is complete (W1), set under its gate
   before the completion is announced (`complete?`). A snapshot."
  [w]
  (boolean (g w rw/W-COMPLETE)))

(defn ^:no-doc released?
  "Whether world `w` is released: its release (T21) has committed. A
   snapshot, like `complete?`. A requested release whose item has not run
   yet (`release-world!` returned while the gate was busy) is not released
   yet; a released world may still clean up (its runs unwind; see
   `complete?`). From then on the host's source changes, creations, pins,
   observes, reads and items (`write!`, `deliver!`, `pin!`, `observe!`,
   `value`, `swap-world!`, `host-call!`, `idle?`, ...) are refused with
   :org.replikativ.spindel.core/released, except those of a run's own cleanup in it (Z#40); the
   snapshots (`released?`, `complete?`, `sealed?`, `world-id`,
   `world-close-failures`), `on-complete`/`await-complete` and an
   idempotent `release-world!` still work. The read is not synchronized
   with the gate and may lag on another thread; to wait for completion use
   `on-complete`."
  [w]
  (require-world :released? w)
  (boolean (g w rw/W-RELEASED)))

#?(:clj
   (defn ^:no-doc await-complete
     "JVM host: blocks until world `w` is complete; with a timeout, returns
      `timeout-val` if it is not in time (and withdraws). Returns true."
     ([w] (await-complete w nil nil))
     ([w timeout-ms timeout-val]
      (when (processing-run*) (throw (invalid-ex :host-call "blocking await-complete inside a body (B7)")))
      (when (holding-gate?) (throw (invalid-ex :host-call "blocking await-complete while processing a world (B7)")))
      (require-world :await-complete w)
      (if (announced? w)
        ;; completion is announced (in the engine lane by the terminal
        ;; publication, after the report and the verify commit, before the
        ;; owner acknowledgement, or at an unborn instance's discard, E4; a
        ;; volatile read): no registration, no item, no drain needed (an
        ;; executor this thread occupies may be the one the drain would
        ;; need). W-COMPLETE is not enough: it is set under the gate before
        ;; the publication.
        true
        (let [p (promise)
              ;; an engine host wait: delivered in the engine lane, and
              ;; registered without inline turns, so this thread never runs
              ;; other work (or its after-gate actions) while it waits
              withdraw (without-inline-turns #(on-complete w (EngineAfter. (fn [] (deliver p true)))))]
          (if timeout-ms
            (let [r (deref p timeout-ms :org.replikativ.spindel.core/timeout)]
              (if (= :org.replikativ.spindel.core/timeout r) (do (withdraw) timeout-val) true))
            @p))))))

(declare on-joined*)

(defn ^:no-doc on-joined
  "C1c: calls `(cb)` once, after the gate, when task `h` is complete: done,
   its run retired, and its run scope removed. A fork counted on that scope
   or a nested scope holds it until the fork completes or is collected.
   Computations created by the body join at world completion. At
   once if it is, or if its world is complete (a task that never runs again,
   as in an unborn instance, is abandoned with its world). Makes no row, edge
   or handle; accepted after release. Returns a fn that withdraws it.
   A task of a completed world whose handles were let go is joined at once:
   called inside a gate, `cb` runs after that gate; outside any gate it
   runs synchronously on the registering thread.
   `cb` is an after-gate action: it runs on the
   thread that unlocks the gate where it became due (a drainer, or a host
   thread whose operation combined inline there, H1). It must not wait for
   any host thread to make progress, since it may be running on that
   thread; it may wait for engine progress (spec §5.0, callback threads)."
  [h cb]
  (require-body!)
  (admit-kind! h :join)
  ;; §5.0: a body may not wait on a creation that cannot run before it yields
  (when (and (processing-run*) (pending-unbound? h)) (throw (unbound-ex :join)))
  ;; the anchor is read once: completion may clear it at any time (JVM)
  (let [live (hs/flag true)
        w (if (and (processing-run*) (processing-world*)) (processing-world*) (anchor-world h))]
    (if (nil? w)
      ;; its world completed (and let go of its handles): every task in it
      ;; is. Delivered at registration, claimed as every delivery path is
      ;; (§4.3)
      (do (after-gate! (sub-after live cb))
          (fn [] (hs/flag-set! live false) nil))
      (on-joined* w h live cb))))

(defn- join-operand
  "§5.0: what a join names, fixed at admission (a later `release!` of the
   handle object does not affect it): [row nil] for a bound handle (its
   row for `w`), [nil registry] for a pending or refused creation (its row
   read in the item, after the publication)."
  [w h]
  (let [^objects cell (.-cell ^Handle h)]
    (if (aget cell 0)
      [(handle-row w h) nil]
      [nil (:pending (aget cell 2))])))

(defn- on-joined*
  "Registers the join on `w`, the world `on-joined` captured (read once).
   On a pending handle a holder of `w`'s gate appends the item behind the
   creation (§5.0)."
  [w h live cb]
  (let [[x0 ^objects reg] (join-operand w h)
        item (fn []
               ;; a complete world answers before the operand is
               ;; resolved: every task in it is complete, the versions
               ;; it read may be gone (its MVCC token ended), and its
               ;; completion let go of the handles' anchors
               (if (or (g w rw/W-COMPLETE) (g w rw/W-FINISHED))
                 (deliver-subs! w [[live cb]])
                 ;; kind and lineage from the row fixed at admission (kinds
                 ;; never change); a read-only view, no copy
                 (let [x (or x0 (when reg (rw/locking-row reg (when (= :published (aget reg 0)) (aget reg 1)))))]
                   (cond
                     ;; withdrawn before its item: nothing is stored
                     (not (hs/flag? live)) nil
                     ;; a refused creation (T21 ran, the world is not complete
                     ;; yet): joined when the world completes (C1c)
                     (nil? x) (let [m (or (g w rw/W-JOIN-SUBS) {})]
                                (s! w rw/W-JOIN-SUBS (assoc m :refused (conj (get m :refused []) [live cb]))))
                     (not (task? x)) nil
                     (g (peek-row w x) rw/K-COMPLETE) (deliver-subs! w [[live cb]])
                     :else
                     (let [m (or (g w rw/W-JOIN-SUBS) {})
                           id (g x rw/ID)
                           subs (get m id [])
                           ;; withdrawn entries are pruned as the list grows
                           subs (if (and (>= (count subs) 16) (zero? (mod (count subs) 16)))
                                  (filterv (comp hs/flag? first) subs)
                                  subs)]
                       (s! w rw/W-JOIN-SUBS (assoc m id (conj subs [live cb]))))))))]
    (if (and (nil? x0) (pending-unbound? h) (hs/held? (g w rw/W-LOCK)))
      (hs/mpsc-add! (ingress w) item)
      (dispatch-after! w item)))
  (fn [] (hs/flag-set! live false) nil))

#?(:clj
   (defn ^:no-doc await-joined
     "JVM host: blocks until task `h` is complete (`on-joined`); with a
      timeout, returns `timeout-val` if it is not in time (and withdraws).
      Returns true."
     ([h] (await-joined h nil nil))
     ;; a task of a completed world: `on-joined` calls back at once,
     ;; with no item (its handle is let go); a task completed in a live
     ;; world is decided under the gate, by an item
     ([h timeout-ms timeout-val]
      (when (processing-run*) (throw (invalid-ex :host-call "blocking await-joined inside a body (B7)")))
      (when (holding-gate?) (throw (invalid-ex :host-call "blocking await-joined while processing a world (B7)")))
      (let [p (promise)
            ;; an engine host wait: delivered in the engine lane, and
            ;; registered without inline turns, so this thread never runs
            ;; other work (or its after-gate actions) while it waits
            withdraw (without-inline-turns #(on-joined h (EngineAfter. (fn [] (deliver p true)))))]
        (if timeout-ms
          (let [r (deref p timeout-ms :org.replikativ.spindel.core/timeout)]
            (if (= :org.replikativ.spindel.core/timeout r) (do (withdraw) timeout-val) true))
          @p)))))

(defn ^:no-doc release-world!
  "T21: revokes the roots (observe callbacks and host waits receive
   :org.replikativ.spindel.core/released, pins are dropped), closes the root scope, and lets Rule R
   reclaim the rest. Later host operations fail with :org.replikativ.spindel.core/released. Returns
   nil: completion is `on-complete`/`complete?`, rows left are
   `diagnostics/census` (cleanup entries until they retire, L2)."
  [w]
  (require-world :release-world w)
  (refuse-frozen! w)
  ;; idempotent: releasing a released world does nothing (old discard). Not
  ;; an admission: a release racing another one finds it done under the gate
  (request-close! w nil)
  nil)

(defn- mark-released! [w]
  (when-not (g w rw/W-CLOSE) (throw (invalid-ex :invariant "T21 requires a close request")))
  ;; under the lifetime monitor too: a handle constructor's decision holds
  ;; for its hold (§3.1)
  (lt/locked #(s! w rw/W-RELEASED true))
  ;; later host submissions are refused at their reservation, without
  ;; touching its count (`reserve!`)
  (hs/submit-release! (g w rw/W-SUBMITTING)))

(defn- scope-run
  "The run whose scope `s` is or lies under: the run of the nearest run
   scope on its parent chain, or nil (the root scope's subtree above any
   run)."
  [w s]
  (loop [x s]
    (cond (nil? x) nil
          (= :run (g x rw/S-KIND)) (rv w (g x rw/S-RUN))
          :else (recur (rv w (g x rw/S-PARENT))))))

(defn- wind-down!
  "T21's wind-down (2026-12-01, option C): every open explicit scope closes
   and every run is cancelled, except what is already cleanup when it
   starts: a run cancelled earlier (unwinding) is not cancelled again, and
   the scopes of a done run or of one executing a finally clause stay
   open, so their finalizers' cleanup waits and writes go on (Z#56/Z#66);
   they close at its retirement. A run executing a finally clause is
   cancelled (T14 keeps its executing boundary), and so is a run that
   completed but holds an unfinished operation (T14 cancels the operation,
   C1). In order: the root scope (T16); then every other open explicit
   scope, in ascending ID; then (T14) every run not cancelled yet, in
   ascending ID (computation runs, the tasks of computations and their
   children). A parked savepoint's run is cancelled as any other: its
   resource joins and the publication ends (`:abandoned`), its basis an
   anchor until S9. Runs come from W-RUN-ROWS; the open explicit scopes from
   their runs' R-SCOPES (a retired run's scopes are closed)."
  [w]
  (let [runs (when-let [m (g w rw/W-RUN-ROWS)] (sort-by id-of (map #(rv w %) (hs/mvals m))))
        kept (into #{} (comp (filter #(or (== rw/ACT-DONE (gl % rw/R-ACT)) (pos? (long (or (g % rw/R-INFIN) 0)))))
                             (map id-of))
                   runs)
        ;; cancelled: before the wind-down or by it (T14 sets mode 1 once)
        cleanup {:done? #(== 1 (gl (rv w %) rw/R-MODE)) :keep? #(contains? kept (id-of %))}
        scopes (->> runs
                    (mapcat (fn [r] (when-let [ss (g r rw/R-SCOPES)]
                                      (map #(rv w (anth ss %)) (range (acount ss))))))
                    (sort-by id-of))]
    ;; §5: the close obligations run here see the phase :release (W-PHASE),
    ;; also through a run that retires at once inside this extent
    (let [prev (g w rw/W-PHASE)]
      (s! w rw/W-PHASE :release)
      (try
        (holding-supply
         w
         #(do
            (close-scope! w (rv w (g w rw/W-ROOT)) cleanup)
            (doseq [sc scopes]
              (when (and (g sc rw/S-OPEN) (= :explicit (g sc rw/S-KIND))
                         (not (when-let [r (scope-run w sc)] ((:keep? cleanup) r))))
                (close-scope! w sc cleanup)))
            (doseq [r runs]
              (when-not ((:done? cleanup) r)
                (cancel! w (rv w r) :org.replikativ.spindel.core/cancelled)))
            ;; §5: a router still running is a missed obligation (none on
            ;; reachable states)
            (router-sweep! w)))
        (finally (s! w rw/W-PHASE prev))))))

(defn- reclaim-discarded-routers!
  "E4, physical reclamation (F3), no transition: nothing settles (no supply,
   no alias, no state). A discarded unborn instance drops its run rows, its
   scopes' obligation registrations (S-OBLIG) and its router index, and each
   router it created lets go of the work: its worker leaves its owner
   scope's S-TASKS and drops its body, R drops its T, worker and scope, T
   its owner scope, and the `Router` cell its pin on T. A `Router`, a reply
   or the world the host still holds reaches no worker of the discarded
   instance (a `sub` on the `Router` is refused at the call: the world is
   released)."
  [w]
  (s! w rw/W-RUN-ROWS nil)
  (doseq [x0 (vals (g w rw/W-ROUTERS))]
    (when-let [x (pk w x0)]
      (when-let [s (rv w (g x rw/RT-SCOPE))] (s! s rw/S-OBLIG nil))
      (when (own-row? w x)
        (when-let [k (pk w (g x rw/RT-WORKER))]
          (when (own-row? w k)
            (let [o (rv w (g k rw/OWNER))]
              (when (and o (not (fn? o)) (== rw/T-SCOPE (gl o rw/TYPE)))
                (hs/oset-del! (gm o rw/S-TASKS) (id-of k))))
            (s! k rw/K-BODY nil)))
        (when-let [t (router-t w x)] (s! t rw/OWNER nil))
        (when-let [^objects cell (some-> (g x rw/RT-CELL) hs/deref-weak)]
          (rw/locking-row cell (aset cell 3 nil)))
        (doseq [i [rw/RT-T rw/RT-WORKER rw/RT-SCOPE rw/RT-CELL]] (s! x i nil)))))
  (s! w rw/W-ROUTERS nil)
  (s! w rw/W-RUNNING nil))

(defn- release-world*
  "T21 inside `w`'s gate. Also the owner-close release of a fork (F2)."
  [w]
  (when-not (g w rw/W-RELEASED)
    (when-let [^objects h (g w rw/W-HOLDER)]
      (aset h 0 nil)
      (hs/flag-set! (aget h 2) true))
    (if (g w rw/W-UNBORN)
      ;; E4: an instance that never ran is discarded as if dropped: nothing
      ;; in it runs, its copied finalizers included. The router obligations
      ;; it owes are dropped, and none is executed (phase :discard): no
      ;; supply, no alias; its router graph is reclaimed physically.
      (let [item (do (s! w rw/W-OWED nil)
                     (s! w rw/W-PHASE :discard)
                     (rule-r! w)
                     (when (some? (g w rw/W-LOG)) (log-accept! w [:release-world])))]
          ;; the observer runs once the transition is complete (released)
        (mark-released! w)
        (s! w rw/W-WAITING-FINALIZERS nil)
        (s! w rw/W-INHERITED-WAITS false)
        (observe-commit! w item)
        ;; after the item's observers (its projection is the model's E4 state)
        (reclaim-discarded-routers! w)
        (finish-metadata! w) (maybe-finish-token! w)
        ;; E4 abandons host joins immediately. Existing child reservations
        ;; still acknowledge through ingress before publishing physical close.
        (complete-host-joins! w)
        (announce-completion-at-discard! w)
        (release-owned! w (id-of (g w rw/W-ROOT)))
        (maybe-complete! w))
      ;; one :org.replikativ.spindel.core/released error per release, made only when a root callback
      ;; receives it (most released forks have none; the error is costly on JS)
      (let [_ (s! w rw/W-T21 true)   ; A1: inherited rows are not admitted from here on
            ex (volatile! nil)
            roots (g w rw/W-ROOTS)]
        (doseq [e (when (pos? (hs/msize roots)) (map #(rv w %) (hs/mvals roots)))]
          (when (linked? w e)
            (let [cb (host-cb w e)
                  observe? (== rw/EK-OBSERVE (gl e rw/E-KIND))
                  id (id-of e)]
              (unlink! w e)
              ;; Z#45: an inherited root's callback is the parent's host's
              (when (= (g e rw/E-ORIGIN) (g w rw/ID))
                (let [res [(or @ex (vreset! ex (released-ex))) true]]
                  (if observe?
                    ;; H3: an observe registration keeps only its newest
                    ;; pending delivery, at its original place: :org.replikativ.spindel.core/released
                    ;; replaces a value still pending
                    (let [pending (g w rw/W-OBS-DELIVERIES)]
                      (when-not (contains? pending id)
                        (aadd! (g w rw/W-CALLBACKS) [cb nil id]))
                      (s! w rw/W-OBS-DELIVERIES (assoc pending id res)))
                    (aadd! (g w rw/W-CALLBACKS) [cb res])))))))
        (let [pins (g w rw/W-PINS)]
          (when (pos? (hs/msize pins))
            (doseq [[x n] (hs/mvals pins)] (dotimes [_ n] (ref-dec! w (rv w x))))
            (hs/mclear! pins)))
        (wind-down! w)
      ;; host admissions are revoked: released handles hold no row (T21).
      ;; Own rows lose their counts (found through the registry; production
      ;; cannot find them, G1); inherited rows lose their admission (A1) and
      ;; meet Rule R, read-only until it acts (the registry's images, or
      ;; the copies this world made)
        (if-let [reg (g w rw/W-REG)]
          (doseq [x0 (vec (hs/mvals reg))]
            (when (#{rw/T-COMP rw/T-TASK rw/T-SOURCE rw/T-ROUTER} (gl x0 rw/TYPE))
              (if (inherited-row? w x0)
                (when (zero? (gl x0 rw/REFS)) (aadd! (g w rw/W-RQ) x0))
                (when (pos? (gl x0 rw/HANDLES))
                  (let [x (rv w x0)]
                    (s! x rw/HANDLES 0)
                    (when (zero? (gl x rw/REFS)) (aadd! (g w rw/W-RQ) x)))))))
          (do (doseq [x (vals (g w rw/W-FWD))]
                (when (and (#{rw/T-COMP rw/T-TASK rw/T-SOURCE rw/T-ROUTER} (gl x rw/TYPE))
                           (zero? (gl x rw/REFS)) (not (g x rw/REMOVED)))
                  (aadd! (g w rw/W-RQ) x)))
              ;; §3: routers are found through W-ROUTERS, in production too;
              ;; an own router's `Router` allowances are revoked as handles are
              (doseq [x0 (vals (g w rw/W-ROUTERS))]
                (if (inherited-row? w x0)
                  (when (zero? (gl x0 rw/REFS)) (aadd! (g w rw/W-RQ) x0))
                  (when (pos? (gl x0 rw/HANDLES))
                    (let [x (rv w x0)]
                      (s! x rw/HANDLES 0)
                      (when (zero? (gl x rw/REFS)) (aadd! (g w rw/W-RQ) x))))))))
        (let [item (do (rule-r! w) (when (some? (g w rw/W-LOG)) (log-accept! w [:release-world])))]
          ;; the observer runs once the transition is complete (released)
          (mark-released! w)
          (observe-commit! w item))
        (maybe-complete! w)))))

(defn- relinquish-lineage!
  "SF2: a finished world lets go of what it kept to read inherited rows: its
   copies (W-FWD), merge bases, the inherited images of its registry, and
   the copy maps and tokens of its lineage (stripped to [ancestor cut], so
   lineage checks still answer). Captured maps of its descendants and the
   claims of a basis are theirs. An unborn instance (E4) also drops the
   work and dormant resources it copied and never ran."
  [w]
  (s! w rw/W-FINISHED true)
  (s! w rw/W-FWD {})
  ;; Rule R's reusable scratch and spare lists hold capacity, not rows
  (s! w rw/W-RR-SCRATCH nil)
  (s! w rw/W-PURPLE-SPARE nil)
  (s! w rw/W-RQ-SPARE nil)
  (when (g w rw/W-MBASE) (s! w rw/W-MBASE {}))
  (when-let [reg (g w rw/W-REG)]
    (doseq [x (vec (hs/mvals reg))]
      (when (and (#{rw/T-COMP rw/T-TASK rw/T-SOURCE rw/T-RES rw/T-ROUTER} (gl x rw/TYPE)) (inherited-row? w x))
        (hs/mdel! reg (g x rw/ID)))))
  (s! w rw/W-LINEAGE (doall (map (fn [[a cut]] [a cut]) (g w rw/W-LINEAGE))))
  (when (g w rw/W-UNBORN)
    (doseq [i [rw/W-READY rw/W-RESUME rw/W-START rw/W-CLEANUP rw/W-RQ rw/W-PURPLE]]
      (s! w i (alist)))
    (s! w rw/W-DORMANT nil)
    (hs/mclear! (g w rw/W-ROOTS))
    (hs/mclear! (g w rw/W-PINS))))

(defn- maybe-finish-token!
  "MVCC: a released world whose cleanup has completed (metadata closed) and
   that has no work, queued cleanup or retirement left ends its token
   (unless shared): nothing in it can read an inherited row any more. It
   relinquishes its lineage (SF2)."
  [w]
  (when (and (not (g w rw/W-FINISHED))
             ;; a turn's end consumes a due retry: the finish is tried now
             (do (hs/submit-consume! (g w rw/W-SUBMITTING)) true)
             (g w rw/W-RELEASED) (g w rw/W-META-CLOSED)
             (nil? (g w rw/W-WAITING-FINALIZERS))
             (not (work-pending? w))
             ;; T14 disarms before T15. A late acknowledgement can still
             ;; retire a run and read inherited rows (T13). As at completion,
             ;; only a discarded instance abandons its copied runs (E4).
             (or (g w rw/W-UNBORN) (zero? (gl w rw/W-RUNS))))
    ;; T21: not while a host submission is between its release check and
    ;; its enqueue (`reserve!`); the last one to leave leaves the retry due
    ;; and hands the world off; the turn's end comes back here. Queued work is checked again once
    ;; closed: an item enqueued before the close runs first.
    (let [a (g w rw/W-SUBMITTING)]
      (when (hs/submit-close! a)
        (if (work-pending? w)
          (hs/submit-reopen! a)
          (do (finish-token! w)
              (relinquish-lineage! w)))))))

(defn- finish-metadata! [w]
  (when (and (g w rw/W-RELEASED) (not (g w rw/W-META-CLOSED))
             (or (g w rw/W-UNBORN)
                 (let [root (rv w (g w rw/W-ROOT))]
                   (and (zero? (hs/oset-count (g root rw/S-TASKS)))
                        (zero? (acount (g root rw/S-CHILDREN)))))))
    ;; closed and cleared in one hold of the lifetime monitor (§3.1)
    (lt/locked #(do (s! w rw/W-META-CLOSED true)
                    (lt/clear-index! (g w rw/W-WATCHES) (g w rw/ID))))
    (s! w rw/W-ATOMS {})
    (s! w rw/W-ROUTERS nil)
    (s! w rw/W-RUNNING nil)
    (lt/unregister-world! (g w rw/W-FAMILY) (g w rw/ID))))

(defn ^:no-doc open-scope!
  "T16 open: an explicit scope, child of the run's current scope, a root
   while open (§3.1). Used by `with-scope`."
  []
  (require-body!)
  (let [r (or (processing-run*) (throw (invalid-ex :outside-body "with-scope outside a body")))
        ;; a run cancelled during its slice (Rule R inside one of its own
        ;; commits) opens no root under its dead scopes: the body unwinds as
        ;; at an effect. Its finally regions, run in cleanup, still may.
        _ (when (and (== rw/ACT-DONE (gl r rw/R-ACT)) (zero? (long (or (g r rw/R-INFIN) 0))))
            (throw (cancelled-ex :org.replikativ.spindel.core/cancelled)))
        w (processing-world*)
        p (current-scope! w r)
        s (new-scope w (alloc-id! w) :explicit p)]
    (when (g p rw/S-LOCAL) (s! s rw/S-LOCAL true))   ; Z#77
    (aadd! (or (gm r rw/R-SCOPES) (let [l (alist)] (s! r rw/R-SCOPES l) l)) s)
    (commit! w [:open-scope (g r rw/ID) (g s rw/ID)])
    s))

(defn ^:no-doc close-scope-fx!
  "T16 close at the end of `with-scope`: cancels the work it still owns."
  [s]
  (let [w (processing-world*)
        s (rv w s)]                          ; captured before a fork: this world's copy
    (when-let [r (processing-run*)]
      (when-let [ss (gm r rw/R-SCOPES)]
        (let [i (last-idx-of ss s)]
          (when-not (neg? i) (hs/remove-at! ss i)))))
    (close-scope! w s)
    (commit! w [:close-scope (g s rw/ID)])
    nil))

(defn- within?
  "Whether scope `s` is `a` or below it: `a` is on `s`'s parent chain."
  [w s a]
  (loop [x s]
    (cond (nil? x) false
          (same-id? (id-of x) (id-of a)) true
          :else (recur (when-let [parent (g x rw/S-PARENT)]
                         (peek-row w parent))))))

(defn ^:no-doc owned-task?
  "Whether `h` names a task in this world whose owner scope lies in the
   current task run's scope tree. False outside a task body, for borrowed
   or detached tasks, and for values that are not handles. A handle is
   admitted first (§5.0): another family's is :lineage, a let-go one
   :org.replikativ.spindel.core/released. This is a snapshot of ownership."
  [h]
  (let [w (processing-world*)
        r (processing-run*)]
    ;; §5.0, synchronous: the handle's family and object, then refused
    ;; :org.replikativ.spindel.core/released, pending :unbound in a body, B7
    ;; under a gate, and a free caller waits
    (when (instance? Handle h)
      (admit-sync-operand! :owned-task? h)
      (when (pending-unbound? h) (await-creation! h)))
    (boolean
     (when (and r (handle? h) (identical? w (anchor-world h))
                (task? (peek-row w (g r rw/R-OF))))
       (when-let [scope (g r rw/R-SROW)]
         (when-let [k (row-view-of w h)]
           (when (task? k)
             (when-let [owner (g k rw/OWNER)]
               (when-not (fn? owner)
                 (let [owner (peek-row w owner)]
                   (and (== rw/T-SCOPE (gl owner rw/TYPE))
                        (within? w owner scope))))))))))))

(defn ^:no-doc detach-to!
  "`detach!` to the engine scope `s`. A scope in the task's own run-scope
   subtree is refused: the scope tree stays acyclic (Z#69). A command
   (§4.4) without the cleanup exception: true committed, false refused, nil
   queued and not decided during this call."
  [h s]
  (let [w (command-world :detach h)]
    ;; the lexical finalizer guard, except after T21: a finalizer's detach!
    ;; is then the refused command (:released, no cleanup exception)
    (when-not (g w rw/W-RELEASED) (require-body!))
    (admit-change! w)
    (hgate :detach h w
           (let [w (processing-world*)
                 ev (command-evidence w)
                 o (or (shut-reason w false) (probe w h :detach ev))
                 family? (identical? (g s rw/S-WORLD) (g w rw/W-FAMILY))
                 item #(vector :detach % (g s rw/ID))]
             (if (keyword? o)
               (refuse-command! w o ev item h)
               (let [k (peek-row w o)
                     s (if family? (peek-row w s) s)   ; e.g. (root-scope w): a raw row pointer
                     old (let [x (g k rw/OWNER)] (if (or (nil? x) (fn? x)) x (peek-row w x)))
                     rs (when-let [kr (some->> (g k rw/K-RUN) (peek-row w))] (some->> (g kr rw/R-SROW) (peek-row w)))
                     reason (cond
                              (g k rw/K-DONE) :done
                              (not (and family? (inherited? w s))) :scope   ; C1c: a scope of this world
                              (not (g s rw/S-OPEN)) :closed
                              (not (and old (not (fn? old)) (== rw/T-SCOPE (gl old rw/TYPE)))) :owner
                              (and rs (within? w s rs)) :cycle
                              ;; Z#77: no unmarked task inside a fork-local subtree (LOC1)
                              (and (g s rw/S-LOCAL) (not (g k rw/K-LOCAL))) :fork-local)]
                 (if reason
                   (refuse-command! w reason ev item o)
                   (let [k (rv w o)
                         s (rv w s)
                         old (rv w (g k rw/OWNER))
                         rs (when-let [kr (rv w (g k rw/K-RUN))] (rv w (g kr rw/R-SROW)))]
                     (hs/oset-del! (gm old rw/S-TASKS) (id-of k))
                     (hs/oset-add! (gm s rw/S-TASKS) (id-of k) k)
                     ;; the run scope's parent follows the owner (Z#26)
                     (when rs
                       (remove-row! (gm old rw/S-CHILDREN) rs)
                       (s! rs rw/S-PARENT s)
                       (aadd! (gm s rw/S-CHILDREN) rs))
                     (s! k rw/OWNER s)
                     ;; §10.10 T5: the old owner no longer holds the task's run
                     (purple! w old)
                     (remove-scope-if-empty! w old)
                     (probed! w (receipt-commit! w [:detach (g k rw/ID) (g s rw/ID)]) ev)
                     true))))))))

(defn ^:no-doc detach!
  "Q10: re-owns the running task `h` to the root scope of the world the
   body runs in, so it outlives its creator. A command (§4.4): true
   committed, false refused (the task is done, the scope closed or in the
   task's own subtree, the fork-local rule, or the world shut, from a
   cleanup finalizer too), nil queued and not decided during this call."
  [h]
  (detach-to! h (g (world-of h) rw/W-ROOT)))

(defn ^:no-doc root-scope [w] (g (require-world :root-scope w) rw/W-ROOT))

(defn ^:no-doc in-world
  "A handle naming the same row as `h`, in world `w` (e.g. a fork). The row
   resolves to `w`'s copy when `w` processes it. Checked in `resolve-ref`'s
   order: family, lineage, liveness, then the creation's refusal."
  [w h]
  (require-world :in-world w)
  (require-handle :in-world w h)
  (try
    ;; under the cell monitor: a pending creation's row is set there by its
    ;; publication, after its generation is installed
    (let [^objects cell (.-cell ^Handle h)
          x (rw/locking-row cell (aget cell 0))
          ;; registered with the creation directly, never through `h`
          reg (when-not x (:pending (aget cell 2)))]
      (require-inherited! w (handle-family h) x)
      (when reg (require-creator! w (aget ^objects reg 4)))
      (when (host-released? w) (throw (released-ex)))
      (if x
        (alias! w (rw/origin x))
        (do (require-unrefused! reg)
            (pending-alias w reg (pending-creation h)))))
    ;; Keep the original generation live until its alias has joined.
    (finally (hs/fence! h))))

(defn- publish-world!
  "Registers the constructed world `c` with its family. The registry
   insertion publishes it: from then on the family's atom maintenance can
   enter `c` and hand it off (a stale copied sweep generation, or a
   concurrent atom collection, schedules that at once), so every field a
   first entry reads must be set before. `fork-world*` and `instance-world*`
   leave this to their callers. The collection action is installed before
   the insertion. With `failed!` (non-throwing), a throw after the insertion
   goes to `(failed! t)`: it is a failure of a published world; only a throw
   before the insertion propagates."
  ([c] (publish-world! c nil))
  ([c failed!]
   (lt/register-world! (g c rw/W-FAMILY) c (g c rw/ID) (g c rw/W-WATCHES)
                       (gl c rw/W-SWEEP-GEN) request-atom-sweep!
                       (kid-collector (g c rw/W-KID-TOKEN)) failed!)))

(defn- cut-ids
  "Verify mode: the computations, tasks and sources a derived world can see
   at its cut (fork = snapshot: each stays until T21 in that world)."
  [reg]
  (into #{} (keep (fn [x] (when (#{rw/T-COMP rw/T-TASK rw/T-SOURCE} (gl x rw/TYPE)) (g x rw/ID))))
        (hs/mvals reg)))

(defn- copy-live-world
  "A copy of `source` for a derived world. Rule R's scratch and spare lists
   are the source's own: the copy starts without them."
  [source]
  (let [copy #?(:clj (aclone ^objects source) :cljs (printable-world! (aclone source)))]
    (when (g copy rw/W-RELEASED) (throw (released-ex)))
    (s! copy rw/W-PURPLE-SPARE nil)
    (s! copy rw/W-RQ-SPARE nil)
    (s! copy rw/W-RR-SCRATCH nil)
    copy))

(defn- fork-world*
  "D3: the copy-on-write fork of `w` at the current commit (MVCC, §2.7). O(1)
   in the world's rows: `w` keeps owning them and advances its ordinal, so it
   saves a row's state as a version before its first change (for this fork,
   while its token lives); the child reads `w`'s rows at the fork's ordinal
   through its lineage and copies what it touches. The child gets fresh
   administration and copies of the queues, pins and roots (work in flight,
   design v3 §6); its inherited armed resources are dormant until its first
   turn (§8.1). The child is not yet published to its family
   (`publish-world!`). With `init` (child id -> world state), the child's
   world state is `(init id)`, evaluated right after the child's id is
   allocated and before anything else changes: its throw leaves only that
   id unused."
  ([w] (fork-world* w nil))
  ([w init] (fork-world* w init nil))
  ([w init reserved-id]
   (let [c (copy-live-world w)
         id (or reserved-id (alloc-world-id! w))
         st (when init (init id))
         armed (g w rw/W-ARMED)
         o (rw/epoch-ordinal (g w rw/W-EPOCH))
         _ (share-token! w)
         tok (register-token! w o)]
     (when init (s! c rw/W-STATE st))
     (s! w rw/W-EPOCH (rw/epoch (g w rw/ID) (inc o) (g w rw/W-FAMILY)))
     (s! c rw/ID id)
     (s! c rw/W-EPOCH (rw/epoch id 0 (g c rw/W-FAMILY)))
    ;; lineage: w's rows below the child's id are its basis (§8.1), read at
    ;; ordinal o (the token keeps those versions); w's copy map as it is now
     (s! c rw/W-LINEAGE (cons [(g w rw/ID) id o tok (g w rw/W-FWD)] (g w rw/W-LINEAGE)))
     ;; verify mode: the child's fork cuts, which its :lineage refusals name (§4.4)
     (when-let [es (:handle-events (g w rw/W-FAMILY))]
       (swap! es conj [:h-fork id (mapv (fn [l] [(nth l 0) (nth l 1)]) (g c rw/W-LINEAGE))]))
     (s! c rw/W-FWD {})
     (s! c rw/W-TOKENS nil)
     (s! c rw/W-LOCK (hs/lock))
     (s! c rw/W-INGRESS (hs/mpsc))
     (s! c rw/W-SCHEDULED (hs/aref))
     (s! c rw/W-DRAINING false)
     (s! c rw/W-CALLBACKS (alist))
     (s! c rw/W-HOST-CBS nil)                 ; Z#45: the parent's host's
     (s! c rw/W-ANCHOR (object-array [c (g c rw/W-FAMILY)]))   ; handles are per world
     (s! c rw/W-OBS-DELIVERIES nil)
     (s! c rw/W-CALLBACK-DUE false)
     (s! c rw/W-NEXT-LANE nil)
     (s! c rw/W-SERVICE false)
    ;; lifecycle state is the world's own, never inherited (spec §8.1 D3)
     (s! c rw/W-OWNED nil)
    ;; C1c stage B: the parent's counts are the child's to normalize, with
    ;; what the parent itself has not normalized yet
     (s! c rw/W-OWNED-N nil)
     (s! c rw/W-NORMALIZE (not-empty (reduce-kv (fn [m sid [s _]] (assoc m sid s))
                                                (or (g w rw/W-NORMALIZE) {}) (g w rw/W-OWNED-N))))
     (s! c rw/W-HOLDER nil)
     (s! c rw/W-AFTER (alist))
     (s! c rw/W-INHERITED-WAITS (seq (g w rw/W-WAITING-FINALIZERS)))
     (s! c rw/W-UNBORN false)
     (s! c rw/W-SHUT nil)
     (s! c rw/W-PUB-WORLD nil)
     (s! c rw/W-PHASE nil)                    ; §5: never inherited
     (s! c rw/W-SUPPLY nil)
     (s! c rw/W-MAIL-DELIVERIES nil)
     (s! c rw/W-STREAM-READS nil)
     (s! c rw/W-SUPPLY-HOLD nil)
     (s! c rw/W-WATCHES (lt/index))
     (s! c rw/W-SWEEP-PENDING (hs/flag false))
     (s! c rw/W-META-CLOSED false)
    ;; Z#77: the fork-local runs are retired at the child's first gate entry
    ;; (T28), with what this world has not retired itself (a basis)
     (s! c rw/W-LOCAL nil)
     (s! c rw/W-RETIRE (let [l (g w rw/W-LOCAL)] (if l (cons l (g w rw/W-RETIRE)) (g w rw/W-RETIRE))))
     (doseq [i [rw/W-READY rw/W-RESUME rw/W-START rw/W-CLEANUP rw/W-RQ rw/W-PURPLE]]
       (s! c i (hs/lcopy (g w i))))
     ;; §3.1 root 6 stays with the parent (`pubs` start empty, §8.1): the
     ;; runs parked on its savepoints may have lost their last root path here
     (when armed (inherited-savepoints! w c (hs/oset-vals armed)))
     ;; Resource joins are host-local. The child's first turn acknowledges
     ;; every inherited non-armed resource through W-DISCHARGE. Only
     ;; finalizer slices have work to replay from the parent's cleanup queue.
     (drop-entries! (g c rw/W-CLEANUP) #(nil? (second %)))
     (s! c rw/W-PINS (hs/mcopy (g w rw/W-PINS)))
     (s! c rw/W-ROOTS (hs/mcopy (g w rw/W-ROOTS)))
     (s! c rw/W-ARMED nil)
    ;; dormant: this world's armed resources (savepoints among them), plus
    ;; what it still holds dormant itself (a basis is never run, only forked)
     (s! c rw/W-DORMANT (seq (concat (when armed (hs/oset-vals armed)) (g w rw/W-DORMANT))))
     (s! c rw/W-RUN-ROWS (copy-run-rows w))
    ;; C1: the child inherits every unretired run (W-RUNS, copied) and every
    ;; outstanding resource; the non-armed ones are discharged at its first
    ;; turn (R1); its own completion ledger starts empty (W1, R2)
     (let [o (g w rw/W-OUTSTANDING)
           o (when (and o (pos? (hs/oset-count o))) o)]
       (s! c rw/W-OUTSTANDING (when o (hs/oset-copy o)))
       ;; W-OUTSTANDING already includes the parent's pending discharges. What is
       ;; dormant here is armed, also if the parent only held it dormant itself: a
       ;; release before the first turn cancels it, and it acknowledges once.
       (s! c rw/W-DISCHARGE
           (when o
             (let [dormant (into #{} (map id-of) (g w rw/W-DORMANT))]
               (seq (remove #(or (and armed (some? (hs/oset-get armed (id-of %)))) (contains? dormant (id-of %)))
                            (hs/oset-vals o)))))))
     (s! c rw/W-CLOSING-KIDS nil)
     (s! c rw/W-CLOSE nil)
     (s! c rw/W-KIDS nil)
     (s! c rw/W-KID-TOKEN (hs/kid-cell))
     (s! c rw/W-COMPLETE false)
     (s! c rw/W-CLOSE-FAILURES nil)
     (s! c rw/W-COMPLETE-SUBS (clojure.core/atom []))
     (s! c rw/W-JOIN-SUBS nil)
     (s! c rw/W-PENDING-ACT nil)
     (s! c rw/W-MBASE nil)
     (s! c rw/W-SEALED (hs/flag false))   ; C2: a fork starts unsealed
     (s! c rw/W-ADMITTING (hs/kids))
     (s! c rw/W-SUBMITTING (hs/submissions))
     (s! c rw/W-MPARENT nil)
     (when-let [reg (g w rw/W-REG)]
      ;; verify mode: the child's registry holds the rows as they are at the
      ;; fork (the parent keeps changing its own in place)
       (s! c rw/W-REG (let [m (hs/mcopy reg)]
                        #?(:clj (doseq [^java.util.Map$Entry e (vec (.entrySet ^java.util.Map m))]
                                  (.put ^java.util.Map m (.getKey e) (image (.getValue e))))
                           :cljs (doseq [[k v] (vec (es6-iterator-seq (.entries m)))]
                                   (.set m k (image v))))
                        m))
       (s! c rw/W-CUT (cut-ids reg)))
     (when (logging? w)
       (s! c rw/W-LOG (alist)))
     c)))

(defn- instance-world*
  "S3: a fork of the savepoint basis `b` (never run, owns no rows): the basis
   is not changed (no ordinal, no token); the instance reads through the
   basis's lineage, whose tokens keep the versions it needs. Born with all
   its birth fields (E4: unborn, its pending activation `act`, its owner, its
   initial world state), not yet published to its family (`publish-world!`)."
  [b act owner state reserved-id]
  (let [c (copy-live-world b)
        id (or reserved-id (alloc-world-id! b))]
    (share-token! b)
    (s! c rw/ID id)
    ;; verify mode: the instance reads through the basis's lineage, so its
    ;; fork cuts are the basis's, which its :lineage refusals name (§4.4)
    (when-let [es (:handle-events (g c rw/W-FAMILY))]
      (swap! es conj [:h-fork id (mapv (fn [l] [(nth l 0) (nth l 1)]) (g c rw/W-LINEAGE))]))
    (s! c rw/W-EPOCH (rw/epoch id 0 (g c rw/W-FAMILY)))
    (s! c rw/W-FWD {})
    (s! c rw/W-TOKENS nil)
    (s! c rw/W-LOCK (hs/lock))
    (s! c rw/W-INGRESS (hs/mpsc))
    (s! c rw/W-SCHEDULED (hs/aref))
    (s! c rw/W-DRAINING false)
    (s! c rw/W-CALLBACKS (alist))
    (s! c rw/W-HOST-CBS nil)
    (s! c rw/W-ANCHOR (object-array [c (g c rw/W-FAMILY)]))
    (s! c rw/W-OBS-DELIVERIES nil)
    (s! c rw/W-CALLBACK-DUE false)
    (s! c rw/W-NEXT-LANE nil)
    (s! c rw/W-SERVICE false)
    (s! c rw/W-OWNED nil)
    (s! c rw/W-OWNED-N nil)             ; a basis never runs: it has no counts, only W-NORMALIZE
    (s! c rw/W-HOLDER nil)
    (s! c rw/W-AFTER (alist))
    ;; E4: unborn until activate!: host items commit, but its inherited work
    ;; and dormant resources wait; dropped unactivated, it is collected
    ;; without running anything (it never ran)
    (s! c rw/W-UNBORN true)
    (s! c rw/W-SHUT nil)                ; a basis is frozen, its instances are not
    (s! c rw/W-PUB-WORLD nil)
    (s! c rw/W-STATE state)
    (s! c rw/W-WATCHES (lt/index))
    (s! c rw/W-SWEEP-PENDING (hs/flag false))
    (s! c rw/W-META-CLOSED false)
    (doseq [i [rw/W-READY rw/W-RESUME rw/W-START rw/W-CLEANUP rw/W-RQ rw/W-PURPLE]]
      (s! c i (hs/lcopy (g b i))))
    ;; the run parked on this instance's pending activation is held by §3.1
    ;; root 5 here: the basis's search entry for its entity is not inherited
    (when-let [z (some #(when (== (long act) (id-of %)) %) (g b rw/W-DORMANT))]
      (when-let [r (g (peek-row b z) rw/OWNER)]
        (let [eid (g (peek-row b r) rw/R-OF)]
          (when eid
            (let [id (g eid rw/ID)]
              (drop-entries! (g c rw/W-PURPLE) #(= id (g % rw/ID))))))))
    (s! c rw/W-PINS (hs/mcopy (g b rw/W-PINS)))
    (s! c rw/W-ROOTS (hs/mcopy (g b rw/W-ROOTS)))
    (s! c rw/W-RUN-ROWS (copy-run-rows b))
    (s! c rw/W-ARMED nil)
    (s! c rw/W-DORMANT (g b rw/W-DORMANT))
    (s! c rw/W-OUTSTANDING (some-> (g b rw/W-OUTSTANDING) hs/oset-copy))
    (s! c rw/W-DISCHARGE (g b rw/W-DISCHARGE))
    (s! c rw/W-CLOSING-KIDS nil)
    (s! c rw/W-CLOSE nil)
    (s! c rw/W-KIDS nil)
    (s! c rw/W-KID-TOKEN (hs/kid-cell))
    (install-owner-edge! c owner nil nil)
    (s! c rw/W-COMPLETE false)
    (s! c rw/W-CLOSE-FAILURES nil)
    (s! c rw/W-COMPLETE-SUBS (clojure.core/atom []))
    (s! c rw/W-JOIN-SUBS nil)
    (s! c rw/W-PENDING-ACT act)
    (s! c rw/W-MBASE nil)
    (s! c rw/W-SEALED (hs/flag false))   ; C2: a fork starts unsealed
    (s! c rw/W-ADMITTING (hs/kids))
    (s! c rw/W-SUBMITTING (hs/submissions))
    (s! c rw/W-MPARENT nil)
    (when-let [reg (g b rw/W-REG)]
      (s! c rw/W-REG (hs/mcopy reg))
      (s! c rw/W-CUT (cut-ids reg)))
    (when (logging? b)
      (s! c rw/W-LOG (alist)))
    c))

(defn- host-fork-call!
  "host-call! of `f`, a host fork of `w`. A slice or callback of another
   world may not wait for `w` (B7): there `w` forks at once when it can take
   the item now (H2), else the fork is refused. An item `w`'s drainer took
   meanwhile is short and never waits, so its result is awaited."
  [w f]
  (if (and (holding-gate?) (not (identical? w (processing-world*))))
    (let [claim (hs/flag false)
          res (volatile! nil)]
      (gated w (when (hs/flag-cas! claim false true)
                 (vreset! res (try [:org.replikativ.spindel.core/ok (f)] (catch #?(:clj Throwable :cljs :default) t [:org.replikativ.spindel.core/threw t])))))
      (if (hs/flag-cas! claim false true)
        (throw (invalid-ex :busy "fork!: the world is busy, and a body of another world may not wait for it (B7)"))
        (let [[tag x] (loop [] (or @res (do #?(:clj (Thread/onSpinWait)) (recur))))]
          (if (= :org.replikativ.spindel.core/threw tag) (throw x) x))))
    (host-call! w f)))

#?(:clj
   (do
     (deftype ^:no-doc InitialState [state deps])
     (alter-meta! #'->InitialState assoc :no-doc true)

     (defn ^:no-doc with-invalidations
       "Pure result for a layer's host-fork init-state. V9 may replace
        inherited entries. Invalidate exactly their existing dependencies
        in the child before it can serve reads or resume inherited bodies."
       [state deps]
       (if-let [ds (not-empty (vec deps))] (InitialState. state ds) state))))

(defn- fork-host-item!
  "D3, the host fork item of `w` with its default owner (`fork!`), under
   `w`'s gate. In order:
   1. refused (a throw, no log item, nothing allocated) when `w` is unborn
      or released: an item admitted before T21 can run after it, and a fork
      from inside a host item of `w` bypasses ingress admission (H1);
   2. the child's id is allocated, then `init-state` (pure,
      `(f state {:world-id id})`) is applied to `w`'s world state before
      anything else changes: its throw is the fork's, and leaves only an
      unused id (an allocator gap: no MVCC token, epoch step or log item);
   3. the child is built privately (`fork-world*`) with that world state and
      the merge fields; its verify fields are set by the copy;
   4. `w`'s root scope owns it, weakly (F2);
   5. acceptance: Rule R and the logged `[:fork-host c]` (`commit!`). The
      outcome is fixed here; the commit observer is isolated (`log-commit!`);
   6. publication: the child's collection action, then the family registry
      insertion. From then on the family's atom maintenance can enter the
      child (on its own thread, also before `w`'s gate is released); a
      failure after the insertion (the sweep request) is the published
      child's, reported, and the child stays published and owned. A failure
      before it leaves the child unpublished: its host admission is shut at
      once, it is released through its ingress (processed after `w`'s gate)
      and the fork throws
      `:org.replikativ.spindel.core/released` with `:child c`;
   7. `W-AFTER`: the child is handed off after `w`'s gate is released. This
      is the fork's only handoff of the child (`fork!` adds none).
   Returns the child."
  [w init-state mergeable?]
  (when (g w rw/W-UNBORN) (throw (unborn-ex)))
  (let [c (fork-world* w (when init-state
                           (fn [id] (init-state (g w rw/W-STATE) {:world-id id}))))]
    ;; Queue this first item before publication, while the child is still
    ;; private. The turn always services ingress before inherited slices,
    ;; including when atom maintenance reaches the child before handoff.
    #?(:clj (when (and init-state (instance? InitialState (g c rw/W-STATE)))
              (let [^InitialState init (g c rw/W-STATE)
                    deps (.-deps init)]
                (s! c rw/W-STATE (.-state init))
                (hs/mpsc-add! (ingress c) #(run! invalidate-state! deps)))))
    (when mergeable?
      (s! c rw/W-MPARENT (g w rw/ID))
      (s! c rw/W-MBASE {}))
    (own-child! w (rv w (g w rw/W-ROOT)) c false)   ; F2: weakly, by the root scope
    (commit! w [:fork-host (g c rw/ID)])
    (try (publish-world! c #(report! "fork publication" %))
         (catch #?(:clj Throwable :cljs :default) t
           ;; no host work is admitted to it after this decision
           (s! c rw/W-SHUT :released)
           (request-close! c nil)
           (throw (released-ex "fork!: the accepted child could not be published to its family; it is released"
                               {:child c} t))))
    ;; the child's inherited work is scheduled after this gate, also when
    ;; the caller stopped waiting for the reply (D)
    (aadd! (g w rw/W-AFTER) c)
    c))

(defn ^:no-doc fork!
  "D3, host form: a frozen fork of `w` between slices. Returns the child
   world; act on it through `in-world` handles. With `{:mergeable? true}`
   the child keeps the basis of every source it inherited and touches, so
   `merge!` can adopt its writes into `w`. With `{:init-state f}` the
   child's world state starts as `(f state {:world-id id})`: `state` is
   `w`'s at the fork, `id` the child's world id (`world-id`); `f` is pure.
   The child's first entry sees it. With `{:owner o}` (a world of
   the same family) the root scope of `o` owns the child instead of `w`'s
   (F2), so it outlives `w`, as an instance outlives its publication's world
   (S3); `:init-state` is not supported with another owner.

   With its default owner the fork commits before the child is published to
   its family, and the child is returned once committed (`fork-host-item!`);
   it is handed off after the gate that processed the fork is released,
   never under it. From inside a host item of `w` (H1) the fork runs in that
   item. A synchronous watch or nested host item receives
   `:org.replikativ.spindel.core/invalid :busy` if it tries to fork `w` while its slice is suspended."
  ([w] (fork! w nil))
  ([w opts]
   (let [opts (options :fork #{:mergeable? :owner :init-state} opts)]
     (require-body!)
     (require-world :fork w)
     (when-some [owner (:owner opts)] (require-world :fork owner))
   ;; a body forks its own world with the (fork) effect; a host fork of
   ;; another world is a host operation of that world, also from a body
     (when (and (processing-run*) (identical? w (processing-world*)))
       (throw (invalid-ex :effect "fork! inside a body: use the (fork) effect")))
   ;; A watch or cross-world host entry can suspend this world's slice on
   ;; the host stack. That stack cannot be copied to a child.
     (when (interrupted-slice? w)
       (throw (invalid-ex :busy "fork!: a host fork must wait until the world's slice has returned")))
     (let [owner (:owner opts)
           init-state (:init-state opts)
           other-owner? (and owner (not (identical? owner w)))]
       (when owner (require-family! :fork w owner))
       (when (and other-owner? init-state)
         (throw (invalid-ex :init-state "fork!: :init-state with another :owner is not supported")))
       (if-not other-owner?
       ;; the child is handed off from `w`'s W-AFTER only, after the gate
       ;; that processed the item is released: a queued caller's reply is
       ;; delivered from inside that gate
         (host-fork-call! w #(fork-host-item! w init-state (:mergeable? opts)))
         (let [c (host-fork-call!
                  w
                  (fn []
                    (when (g w rw/W-UNBORN) (throw (unborn-ex)))
                    (let [c (fork-world* w)]
                      (install-owner-edge! c owner nil nil)
                      (when (:mergeable? opts)
                        (s! c rw/W-MPARENT (g w rw/ID))
                        (s! c rw/W-MBASE {}))
                    ;; as activate!: the owner's gate is only tried, never waited
                    ;; for (E3); a released owner releases the child
                      (publish-owned-child! owner c #(publish-world! c))
                      (commit! w [:fork-host (g c rw/ID)])
                    ;; the child's inherited work is scheduled after this gate,
                    ;; also when the caller stopped waiting for the reply (D)
                      (aadd! (g w rw/W-AFTER) c)
                      c)))]
         ;; the caller's handoff only outside every gate: inside one (a host
         ;; item of `w`), W-AFTER above hands `c` off after it (S4)
           (when-not (holding-gate?) (handoff! c))
           c))))))

(defn- quiescent*
  "§9 under the gate: no unretired run, no cleanup entry, no outstanding
   resource, nothing queued (C2, model F2: a parked run's armed resource
   could fire and write after a seal)."
  [w]
  (and (zero? (hs/kids-count (g w rw/W-ADMITTING)))   ; checked first: then the queue
       (zero? (gl w rw/W-RUNS))
       (zero? (acount (g w rw/W-CLEANUP)))
       (let [o (g w rw/W-OUTSTANDING)] (or (nil? o) (zero? (hs/oset-count o))))
       (not (work-pending? w))))

(defn- refuse-merge [_ref _base _parent-value _child-value] :org.replikativ.spindel.core/refuse)

;; --- Two-world items (H2, B7) ------------------------------------------------
;; merge! and transfer! decide under the gates of two worlds of one family.
;; The item is issued on the world first in the gate order (family creation
;; sequence, then world ID) and, at top level, waits for the other gate:
;; every gate wait goes up the order, so no cycle of waits can form. A
;; thread in a nested entry (inside another world's gate) never waits: its
;; outer gate could be above the second one. A queued two-world item reached
;; in a nested turn is queued again after the thread's outermost gate
;; (`two-world-call!`); only a direct call from a nested entry (inside a host
;; item of the first world) tries the second gate and refuses if it is held.

(defn- gate-before?
  "The total order of gates of two-world items: family creation sequence,
   then world ID (unique within a family)."
  [a b]
  (let [fa (long (:rank (g a rw/W-FAMILY))) fb (long (:rank (g b rw/W-FAMILY)))]
    (or (< fa fb) (and (== fa fb) (< (id-of a) (id-of b))))))

(defn- second-gate!
  "Under the gate of `lo`, the world being processed: takes `hi`'s gate for a
   two-world item; true when held. Waits only at top level, and only up the
   gate order."
  [lo hi]
  (when-not (gate-before? lo hi)
    (throw (invalid-ex :invariant "two-world item against the gate order")))
  (let [lk (g hi rw/W-LOCK)
        held? (if (nested-entry?) (hs/try-lock! lk) (do (hs/lock! lk) true))]
    (when held?
      (let [c (ctx) n (aget c 5)] (aset c 5 #?(:clj (num (if n (inc (long n)) 1)) :cljs (if n (inc n) 1)))))
    held?))

(defn- release-second-gate!
  "Releases the second gate `second-gate!` took, under the first gate, which
   this thread still holds. As every gate release (`unlock-gate!`), `hi`'s
   after-gate batch is taken under its gate; it is passed on to the first
   gate, followed by `hi`'s handoff: its queued work runs after that gate
   too (S4)."
  [hi]
  (let [cs (take-after! hi)
        c (ctx) n (long (aget c 5))]
    (aset c 5 (when (> n 1) #?(:clj (num (dec n)) :cljs (dec n))))
    (hs/unlock! (g hi rw/W-LOCK))
    (run-after! cs)
    (aadd! (g (processing-world*) rw/W-AFTER) hi)))

(defn- two-world-call!
  "Runs `(f)` as an item of `lo`, the world first in the gate order of a
   two-world operation, and returns its value (a `host-call!` client). An
   item reached in a nested entry (a turn of `lo` run inside another
   world's gate) does not run there: it is queued on `lo` again once the
   thread's outermost gate is left, so the item runs at top level."
  [op lo f]
  #?(:clj
     (if (or (identical? lo (processing-world*)) (holding-gate?))
       (host-call-for! op lo f)
       (let [p (promise)
             item (fn item []
                    (if (nested-entry?)
                      ;; queued again after the outer gate: reserved meanwhile,
                      ;; so `lo` does not finish before the item runs (T21);
                      ;; `lo` is in its turn here, so it has not finished; held
                      ;; also after T21, as the item was admitted before it. A
                      ;; failed enqueue settles the reply with its throw
                      (do (hs/submit-hold! (g lo rw/W-SUBMITTING))
                          ;; engine work: never behind an after-gate action
                          ;; (which may wait for this reply)
                          (aadd! (g (aget (ctx) 4) rw/W-AFTER)
                                 (EngineAfter.
                                  (fn [] (try (hs/mpsc-add! (ingress lo) item)
                                              (catch Throwable t
                                                (deliver p [:org.replikativ.spindel.core/threw t]))
                                              (finally (unreserve! lo)))
                                    (handoff! lo)))))
                      (deliver p (try [:org.replikativ.spindel.core/ok (f)] (catch Throwable t [:org.replikativ.spindel.core/threw t])))))]
         (require-world op lo)
         (admit-host-domain! lo false)
         (ingress* lo item true)
         (let [[tag x] @p] (if (= :org.replikativ.spindel.core/threw tag) (throw x) x))))
     :cljs (host-call-for! op lo f)))

(defn- batch-of
  "The merge batch active on this thread for `parent` (context slot `ctx-batches`):
   [parent deferred], or nil (§3.1)."
  [parent]
  (some #(when (identical? parent (nth % 0)) %) (aget (ctx) ctx-batches)))

(defn- merge-target-live?
  "B3: a merge adopts into a live parent: not released, not shut, no close
   requested (T21 may still be queued after a request in the same item), and
   not sealed (its writes are host writes, which its seal refuses)."
  [parent]
  (not (or (g parent rw/W-RELEASED) (g parent rw/W-SHUT) (g parent rw/W-CLOSE)
           (hs/flag? (g parent rw/W-SEALED)))))

(defn- unchanged-source? [cx ^long base base-read]
  ;; Stream VERSION counts appends. A read can change credit
  ;; without appending a link, so compare its prefix separately.
  (or (nil? cx)
      (and (== base (gl cx rw/VERSION))
           (or (nil? base-read) (= base-read (g cx rw/X-READ))))))

(defn- merge-entries
  "L12 under both gates: [[parent-row value] ...] for every inherited source
   `child` changed, or nil when the merge is refused: the child is not a
   sealed, quiescent (§9), born, live mergeable fork of `parent`; or a
   changed source is not an open signal the parent still holds; or the
   parent changed it since the fork and `resolve` refuses (C2): it gets
   a bound ref of the source's origin row (for `=` and lookup, not
   `resolve-ref`), the base value, the parent's and the child's value and returns the merged value or :org.replikativ.spindel.core/refuse. It runs under
   both gates: pure, no world operation (B7); a throw is a refusal."
  [parent child resolve]
  (when (and (g child rw/W-MBASE)
             (hs/flag? (g child rw/W-SEALED))
             (lineage-parent? parent child)
             (not (g child rw/W-RELEASED)) (not (g child rw/W-UNBORN)) (not (g child rw/W-DRAINING))
             (quiescent* child))
    (let [cfwd (g child rw/W-FWD)]
      (reduce-kv
       (fn [acc id [ident ^long base base-v base-read]]
         (let [cx (get cfwd id)]
           (if (unchanged-source? cx base base-read)
             acc
             ;; the parent's current state, without copying (it owns the row,
             ;; or reads it through its own lineage)
             (let [px (peek-row parent ident)]
               (if-not (and (== rw/SRC-SIGNAL (gl px rw/X-KIND)) (== rw/SRC-SIGNAL (gl cx rw/X-KIND))
                            ;; Z#74: one predicate in every mode
                            (g px rw/X-OPEN)
                            (not (g px rw/REMOVED)))
                 (reduced nil)
                 (if (== base (gl px rw/VERSION))
                   (conj acc [ident (g cx rw/X-VALUE)])
                   (let [v (try (resolve (bound-ref (g parent rw/W-FAMILY) ident) base-v (g px rw/X-VALUE) (g cx rw/X-VALUE))
                                (catch #?(:clj Throwable :cljs :default) _ :org.replikativ.spindel.core/refuse))]
                     (if (= :org.replikativ.spindel.core/refuse v) (reduced nil) (conj acc [ident v])))))))))
       ;; in id order: the writes are items, and their order is part of the log
       [] (into (sorted-map) (g child rw/W-MBASE))))))

(defn ^:no-doc merge!
  "L12/C2: adopts the writes of the mergeable fork `child` into its parent
   `parent`: every inherited signal the child changed is written in the
   parent (T2 each, one host item), then the child is released. The child
   must be sealed (`seal!`) and quiescent (§9: no unretired run, cleanup
   entry or outstanding resource). A source the parent also changed since
   the fork is a conflict: `(:resolve opts)`, called as
   `(f ref base parent-value child-value)`, returns the merged value or
   :org.replikativ.spindel.core/refuse (the default refuses every conflict);
   `ref` is a bound `world-ref` of the source (for `=` and map lookup;
   `resolve-ref` and other world operations are unsupported in `f`), and a
   throw refuses. Refused, changing neither
   world, on any refusal, or when `parent` is itself sealed. Sources created
   in the child are not merged. True when merged. The caller waits for the
   item (as `host-call!`, B7: not from a thread processing another world),
   and the item waits out a turn or metadata job holding the child's gate:
   neither is a refusal. A resolver or watch invoked under both merge gates
   runs in a nested entry (H2). A nested two-world operation that reaches
   its second gate only tries it and refuses if it is unavailable."
  ([parent child] (merge! parent child nil))
  ([parent child opts]
   (options :merge #{:resolve} opts)
   (require-world :merge parent)
   (require-world :merge child)
   ;; another family is misuse; another world of the family a refusal (L12)
   (require-family! :merge parent child)
   (let [resolve (or (:resolve opts) refuse-merge)]
     ;; the parent is first in the gate order: the child is its fork
     (two-world-call!
      :merge parent
      (fn []
        (let [lk (g child rw/W-LOCK)]
          (if (or (processing-run*) (identical? parent child) (hs/held? lk)
                  (not (merge-target-live? parent))
                  ;; a non-parent is a refusal, whatever its place in the order
                  (not (lineage-parent? parent child))
                  ;; a nested entry that misses the child's gate refuses
                  (not (second-gate! parent child)))
            false
            ;; the child's gate is held through the decision, the adoption
            ;; and the close request (B3): no unseal, write or admission of
            ;; the child commits in between. A close of the parent requested
            ;; in the batch (a commit hook, a watch) is deferred past it: T21
            ;; never runs between its writes and their aliases (§3.1)
            ;; the outermost batch of this parent on this thread owns the
            ;; deferral; a nested merge into the parent (a hook, a watch)
            ;; reuses it, so T21 is dispatched once, as the outermost unwinds
            ;; the slot's previous value is restored exactly (no lazy seq
            ;; there: it would keep the parent reachable)
            (let [c (ctx)
                  outer (batch-of parent)
                  batch (or outer [parent (volatile! false)])
                  prev (aget c ctx-batches)]
              (when-not outer (aset c ctx-batches (cons batch prev)))
              (try
                (do
                  (if-let [es (merge-entries parent child resolve)]
                    ;; Settle the complete batch before a watch can release an alias (SF3).
                    (let [notes (mapv (fn [[basis v]]
                                        (let [x (rv parent basis)
                                              old (write-row! parent x v nil)]
                                          [(g x rw/ID) (alias! parent (rw/origin x)) old v]))
                                      es)]
                      (request-close! child nil)
                      (doseq [[id ref old v] notes] (notify-watches! parent id ref old v))
                      true)
                    false))
                ;; the child's queued work runs after the parent's gate (S4)
                (finally
                  (try (release-second-gate! child)
                       (finally
                         (when-not outer
                           (aset c ctx-batches prev)
                           (when @(nth batch 1) (dispatch-after! parent #(release-world* parent))))))))))))))))

(defn ^:no-doc seal!
  "C2 (§9): `w` refuses host admissions (task and computation starts,
   observe) and host source changes (write, swap, deliver, post, release,
   append, close, rerun) until `unseal!`; its bodies and propagation
   continue.
   Idempotent. A sealed world's `diff` is stable once it is quiescent."
  [w]
  (host-call-for! :seal w #(do (hs/flag-set! (g w rw/W-SEALED) true) nil)))

(defn ^:no-doc unseal!
  "C2: lifts `seal!`. A diff or preflight read before is stale: reseal and
   reread. Refused (:org.replikativ.spindel.core/released) in a released world, a merged one included,
   and once a close of the world is requested (merge! requests one)."
  [w]
  (host-call-for! :unseal w #(do (when (or (g w rw/W-RELEASED) (g w rw/W-CLOSE)) (throw (released-ex)))
                                 (hs/flag-set! (g w rw/W-SEALED) false)
                                 nil)))

(defn ^:no-doc sealed? [w] (hs/flag? (g (require-world :sealed? w) rw/W-SEALED)))

(defn ^:no-doc diff
  "C2 (§9): the inherited sources the mergeable fork `w` changed, as
   {source-handle {:base base-value :value value}} (in the parent's terms,
   a handle of `w`). Bounded streams also report :base-read and :read,
   the read prefix lengths at the fork and now. Sources created
   in `w` are not listed. nil for a fork that is not mergeable."
  [w]
  (host-call-for! :diff w (fn []
                            (when-let [mb (g w rw/W-MBASE)]
                              (let [fwd (g w rw/W-FWD)]
                                (reduce-kv (fn [acc id [ident ^long base base-v base-read]]
                                             (let [cx (get fwd id)]
                                               (if (unchanged-source? cx base base-read)
                                                 acc
                                                 (assoc acc (alias! w (rw/origin ident))
                                                        (cond
                                                          (stream? cx)
                                                          (cond-> {:base (public-position w base-v)
                                                                   :value (public-position w (g cx rw/X-VALUE))}
                                                            (some? base-read) (assoc :base-read (credit-prefix base-read) :read (credit-prefix (g cx rw/X-READ))))
                                                          (mailbox? cx) {:base base-v :value (mailbox-buffer cx)}
                                                          :else {:base base-v :value (g cx rw/X-VALUE)})))))
                                           {} (into (sorted-map) mb)))))))

(defn- owner-world
  "The world whose obligation `w` is (its accepted kid token's owner), or nil."
  [w]
  (when-let [kc (g w rw/W-KID-TOKEN)]   ; a root world is nobody's obligation
    (let [t (hs/kid-token kc)]
      (when-not (or (nil? t) (keyword? t)) (hs/deref-weak (aget ^objects t 0))))))

(defn- close-owner [w]
  ;; §9/E4: designation grants close authority until physical completion,
  ;; including when activation cannot reserve the designated owner's debt.
  (or (owner-world w) (when (g w rw/W-UNBORN) (g w rw/W-PUB-WORLD))))

(defn- transfer-cycle?
  "At the ownership CAS, follow incoming ownership and explicit cleanup edges
   from the proposed owner. Adding owner -> child closes a cycle iff this
   reaches child. The family index holds only outstanding local waits."
  [child owner]
  (let [joins (:joins (g child rw/W-FAMILY))]
    (loop [todo [owner] seen #{}]
      (when-let [w (peek todo)]
        (let [id (id-of w) remaining (pop todo)]
          (cond
            (identical? w child) true
            (seen id) (recur remaining seen)
            :else
            (let [parent (or (owner-world w) (g w rw/W-PUB-WORLD))
                  waiters (keep hs/deref-weak (vals (get-in @joins [:waiters id])))]
              (recur (into (cond-> remaining parent (conj parent)) waiters) (conj seen id)))))))))

(defn- install-owner-edge! [child owner old token]
  (let [cell (g child rw/W-KID-TOKEN)]
    (cond
      ;; A fresh child cannot already be on a path to its owner. Reserve
      ;; before publication; regular acceptance takes just the token CAS.
      (nil? token) (s! child rw/W-PUB-WORLD owner)
      (and (nil? old) (nil? (g child rw/W-PUB-WORLD)) (not (logging? child)))
      (hs/kid-accept! cell token)
      :else
      (lt/with-ownership
        (g child rw/W-FAMILY)
        (fn []
         ;; Keep the designated-edge handoff and journal cut atomic with
         ;; cleanup admission. Only moving an existing edge changes ancestry.
          (when-not (and old (transfer-cycle? child owner))
            (let [installed? (if old (hs/kid-move! cell old token) (hs/kid-accept! cell token))]
              (when (and installed? (logging? child))
                (swap! (:owner-events (g child rw/W-FAMILY)) conj [(id-of child) (id-of owner)]))
              (when-not old (s! child rw/W-PUB-WORLD nil))
              installed?)))))))

(deftype ^:no-doc CleanupOperation [origin origin-id target child terminal state declaration-path declaration-cut close-result])
#?(:clj (doseq [v [#'->CleanupOperation]] (alter-meta! v assoc :no-doc true)))

(defn- close-withdrawal [state live]
  ;; A retained withdrawal must not share its callback's JS closure context.
  (fn []
    (when (hs/flag-cas! live true false)
      (swap! state #(if (:outcome %) % (update % :subscribers dissoc live))))
    nil))

(defn- subscribe-close! [state cb]
  (let [live (hs/flag true)
        [prior _] (swap-vals! state #(if (:outcome %) % (assoc-in % [:subscribers live] cb)))]
    (when-let [report (:outcome prior)]
      (let [notify #(when (hs/flag-cas! live true false) (isolated! "close observer" (fn [] (cb report))))
            ;; the engine's own subscriber (a close join) is engine work
            notify (if (instance? EngineAfter cb) (EngineAfter. notify) notify)]
        (after-gate! notify)))
    (close-withdrawal state live)))

(defn ^:no-doc observe-close!
  "Call cb with the ordered report when the target completes. Returns a
   withdrawal. Once the report is published, a later registration is
   delivered at once: called inside a gate, `cb` runs after that gate, on
   the thread that unlocks it (which need not have submitted to the
   target); outside any gate it runs synchronously on the registering
   thread. `cb` is an after-gate action: it runs on the
   thread that unlocks the gate where it became due (a drainer, or a host
   thread whose operation combined inline there, H1). It must not wait for
   any host thread to make progress, since it may be running on that
   thread; it may wait for engine progress (spec §5.0, callback threads)."
  [op cb]
  (require-body!)
  (when-not (and (instance? CleanupOperation op) (.-close-result ^CleanupOperation op))
    (throw (invalid-ex :observe-close "expected a world close operation")))
  (subscribe-close! (.-close-result ^CleanupOperation op) cb))

(defn- request-close! [target origin]
  ;; Explicit origin selection observes one cut of the ownership graph.
  ;; A request without an origin only needs the target's close monitor.
  (let [request! (fn []
                   (with-close-lock
                     target
                     (fn []
                       (let [prior (g target rw/W-CLOSE)
                             snapshot? (and origin (nil? (:outcome prior)))
                             path (if snapshot?
                                    (mapv id-of (take-while some? (iterate close-owner target)))
                                    (:path prior))
                             cut (if (and snapshot? (logging? target))
                                   (count @(:owner-events (g target rw/W-FAMILY))) (:cut prior))]
                         (when (and origin
                                    (not (and (same-family? origin target)
                                              (some #{(id-of origin)} (next path)))))
                           (throw (invalid-ex :close-world "close target must be an owned descendant")))
                         (if prior
                           [(assoc prior :path path :cut cut) false]
                           (let [request {:path path :cut cut :result (clojure.core/atom {:target target})}]
                             (when (logging? target) (close-event! target [:request (id-of target)]))
                             (s! target rw/W-CLOSE request)
                             [request true]))))))
        [request first?] (if origin
                           (lt/with-ownership (g target rw/W-FAMILY) request!)
                           (request!))]
    (when first?
      ;; inside an active merge batch of `target` on this thread, in its
      ;; turn (not a nested turn of another world): deferred past the batch
      (if-let [batch (when (identical? target (processing-world*)) (batch-of target))]
        (vreset! (nth batch 1) true)
        (dispatch-after! target #(release-world* target))))
    request))

(defn ^:no-doc close-world!
  "Request the physical close of an owned descendant. The observation origin
   is explicit, or `current-world`. A slice acts in its world."
  ([target] (close-world! (current-world) target))
  ([origin target]
   (require-world :close-world origin)
   (require-world :close-world target)
   (refuse-frozen! target)
   (when (and (processing-run*) (not (identical? origin (processing-world*))))
     (throw (invalid-ex :close-world "a slice must use its own observation origin")))
   (let [{:keys [result path cut]} (request-close! target origin)]
     (CleanupOperation. (g origin rw/W-LOCK) (id-of origin) (id-of target)
                        (hs/weak target) (g target rw/W-KID-TOKEN)
                        ;; the built-in adapter: its close join is engine work
                        (clojure.core/atom {:register (fn [ok _] (subscribe-close! result (EngineAfter. ok)))})
                        path cut result))))

(defn- cleanup-admission! [w rid ^CleanupOperation op]
  (lt/with-ownership
    (g w rw/W-FAMILY)
    (fn []
      (let [owner (hs/deref-weak (.-child op))
            cached (:outcome @(.-state op))
            path (when owner (take-while some? (iterate (if (.-close-result op) close-owner owner-world) owner)))
            owned (some #(identical? % w) path)
           ;; Read after walking the chain: completion can remove the owner
           ;; token during the walk, before publishing the adapter cache.
            terminal (if (map? (.-target op))
                       (hs/flag? (.-terminal op))
                       (= :done (hs/kid-token (.-terminal op))))
            joining? (boolean (and owned (not terminal) (nil? cached)))]
        (when joining?
          (lt/add-join! (:joins (g w rw/W-FAMILY)) (id-of w) rid (id-of owner) (hs/weak w)))
        [(boolean (or owned terminal cached)) joining?
         (when (logging? w)
           {:declared [(.-origin-id op) (.-target op) (.-declaration-path op)]
            :owner-cuts [(.-declaration-cut op) (count @(:owner-events (g w rw/W-FAMILY)))]
            :close-operation? (boolean (.-close-result op))
            :owners (mapv id-of path)
            :terminal terminal
            :cached cached})]))))

(defn- declare-cleanup [origin owner target terminal register]
  (require-world :cleanup-operation origin)
  (lt/with-ownership
    (g origin rw/W-FAMILY)
    (fn []
      (let [path (take-while some? (iterate owner-world owner))]
        (when (or (identical? origin owner) (not (some #(identical? % origin) path)))
          (throw (invalid-ex :cleanup-operation "cleanup target must be an owned descendant")))
        (CleanupOperation. (g origin rw/W-LOCK) (id-of origin) target (hs/weak owner) terminal
                           (clojure.core/atom {:register register})
                           (when (logging? origin)
                             (mapv id-of path))
                           (when (logging? origin) (count @(:owner-events (g origin rw/W-FAMILY)))) nil)))))

(defn ^:no-doc cleanup-operation
  "Declare a one-shot observation of physical cleanup. The three-argument
   form targets the owned child world. During a native await-op start, the
   two-argument form targets that operation's resource in its owning world.
   The adapter registers success and error callbacks and may return a
   withdrawal function. Withdrawal only stops observation."
  ([origin child register]
   (require-world :cleanup-operation child)
   (declare-cleanup origin child (id-of child) (g child rw/W-KID-TOKEN) register))
  ([origin register]
   (let [^objects controller *op-ctl*
         [owner resource terminal] (when controller
                                     (rw/locking-row controller
                                                     (when (aget controller 9)
                                                       (let [done (or (aget controller 11) (hs/flag false))]
                                                         (aset controller 11 done)
                                                         [(aget controller 8) (aget controller 9) done]))))]
     (when-not resource
       (throw (invalid-ex :cleanup-operation "resource declaration requires a live native operation")))
     (declare-cleanup origin owner {:world (id-of owner) :resource (id-of resource)} terminal register))))

(defn- register-cleanup!
  "One terminal claim. A synchronous callback records readiness until the
   adapter returns, even when the world's executor runs submissions inline."
  [register enqueue]
  (let [claim (clojure.core/atom {:registering true :enqueue enqueue})
        dispatch (fn [send result detach]
                   (when detach (isolated! "cleanup withdrawal" #(dispatching detach)))
                   (send result))
        settle (fn [result]
                 (let [[prior _] (swap-vals! claim
                                             (fn [c]
                                               (when (:registering c)
                                                 (if (:result c) c (assoc c :result result)))))]
                   (when (and prior (not (:registering prior)))
                     (dispatch (:enqueue prior) result (:detach prior)))))
        detach (try (register #(settle [% false]) #(settle [% true]))
                    (catch #?(:clj Throwable :cljs :default) e (settle [e true]) nil))
        [prior _] (swap-vals! claim
                              (fn [c]
                                (when-not (:result c)
                                  {:enqueue (:enqueue c) :detach detach})))]
    (when-let [result (:result prior)]
      (dispatch (:enqueue prior) result detach))))

(defn- observe-cleanup! [state enqueue receipt]
  (let [[prior _] (swap-vals! state
                              (fn [current]
                                (if (:outcome current) current
                                    (update current :observers (fnil conj []) enqueue))))]
    (cond
      (:outcome prior) (enqueue (:outcome prior))
      (nil? (:observers prior))
      (register-cleanup! (if receipt
                           (fn [ok err]
                             (swap! receipt inc)
                             ((:register prior) ok err))
                           (:register prior))
                         (fn [result]
                           (let [[pending _] (reset-vals! state {:outcome result})]
                             (doseq [notify (:observers pending)]
                               (isolated! "cleanup observer" #(notify result)))))))))

(defn ^:no-doc await-finalization-effect! [op k ek]
  (let [w (processing-world*)
        r (processing-run*)]
    (cond
      (not (and r (g r rw/R-SLICE) (:pending (g r rw/R-FINS))))
      (ek (invalid-ex :finalizer "cleanup wait outside an active lexical finalizer" {:op :await-finalization}))
      (not (instance? CleanupOperation op))
      (ek (invalid-ex :await-finalization "expected a declared cleanup operation"))
      (not (identical? (.-origin ^CleanupOperation op) (g w rw/W-LOCK)))
      (do (when (g w rw/W-LOG)
            ;; Family-local IDs can coincide across unrelated roots. Zero
            ;; denotes an origin outside this replay's family in that case.
            (let [origin (.-origin-id ^CleanupOperation op)]
              (refuse! w [:await-finalization (id-of r) (if (= origin (id-of w)) 0 origin)
                          (first (:pending (g r rw/R-FINS))) (gl r rw/R-EIDX) (.-target ^CleanupOperation op)
                          [:opaque k] [:opaque ek]])))
          (ek (forked-ex)))
      (:wait (g r rw/R-FINS))
      (ek (invalid-ex :finalizer "the active finalizer already has a waiter" {:op :await-finalization}))
      :else
      (let [state (.-state ^CleanupOperation op)
            origin (g w rw/ID)
            rid (id-of r)
            region (first (:pending (g r rw/R-FINS)))
            [admitted? joining? evidence] (cleanup-admission! w rid op)
            witness (when evidence
                      (let [[value failed? :as cached] (:cached evidence)]
                        (assoc evidence :operation (intern-opaque! w op)
                               :cached (when cached [(intern-opaque! w value) failed?]))))]
        (if-not admitted?
          (do (when witness
                (refuse! w [:await-finalization rid origin region (gl r rw/R-EIDX) (.-target ^CleanupOperation op)
                            [:opaque k] [:opaque ek] witness]))
              (ek (invalid-ex :await-finalization "cleanup target is outside the owned subtree")))
          (let [sequence (next-at! r)
                receipt (when witness (clojure.core/atom 0))]
            (s! r rw/R-FINS (assoc (g r rw/R-FINS) :wait [origin region sequence (.-target ^CleanupOperation op) k ek (:operation witness) joining?]))
            (s! w rw/W-WAITING-FINALIZERS (assoc (g w rw/W-WAITING-FINALIZERS) rid r))
            (s! r rw/R-SLICE false)
            (let [i (receipt-commit! w [:await-finalization rid origin region sequence (.-target ^CleanupOperation op) [:opaque k] [:opaque ek] witness])]
            ;; The physical start runs after the gate. A detached counter on
            ;; the admitting journal entry lets a log snapshot see every
            ;; actual registration, including one without a terminal claim.
              (when receipt
                (let [log (g w rw/W-LOG)
                      entry (assoc (anth log i) :adapter-starts receipt)]
                  #?(:clj (.set ^java.util.ArrayList log i entry) :cljs (aset log i entry)))))
            (aadd! (g w rw/W-AFTER)
                   ;; the physical start: an action (it calls the user's
                   ;; :register), engine work for the built-in close adapter
                   ((if (.-close-result ^CleanupOperation op) ->EngineAfter identity)
                    #(let [enqueue
                           (fn [result]
                             (hs/mpsc-add! (ingress w)
                                           (fn []
                                             (when-let [basis (get (g w rw/W-WAITING-FINALIZERS) rid)]
                                               (consume-cleanup! w (rv w basis) origin region sequence result false (when (logging? w) (intern-opaque! w op))))))
                             (if (holding-gate?) (aadd! (g (processing-world*) rw/W-AFTER) w) (handoff! w)))]
                       (observe-cleanup! state enqueue receipt))))
            nil))))))

(defn- transfer-call!
  "Withdraw a queued phase when its synchronous reply is abandoned. A phase
   already running owns its result until the caller claims it or abandoned!
   balances it. An interrupted caller never waits for the phase to finish."
  [w abandoned! f & [two-world?]]
  (let [phase (clojure.core/atom :pending)]
    (try
      ((if two-world? #(two-world-call! :transfer %1 %2) host-call!)
       w
       (fn []
         (when (compare-and-set! phase :pending :running)
           (let [reply (volatile! nil)]
             (try (vreset! reply (f))
                  (finally
                    (when-not (compare-and-set! phase :running [@reply])
                      (abandoned! @reply))))))))
      (catch #?(:clj Throwable :cljs :default) e
        (let [[old _] (reset-vals! phase :abandoned)]
          (cond (= old :pending) (abandoned! nil)
                (vector? old) (abandoned! (first old))))
        (throw e)))))

(defn ^:no-doc transfer!
  "C2 R6: `new-owner` (a world of the same family) takes over the ownership
   of the fork `child` from its current owner: the child's completion (or
   collection) acknowledges `new-owner`, and closing `new-owner` releases
   it; the old owner no longer waits for it (and may complete). Only a fork
   owned by a root scope (`fork!`, `:owner`, an instance) moves; the child of
   a body's `(fork)` stays in its scope (stage B). Refused, changing nothing
   (false): a child that is done, released or counted; `new-owner` that is
   the current owner, released or complete, or the child itself or a world
   the child owns, or the move would close a cycle through an outstanding
   cleanup join or a designated owner awaiting acceptance. True when moved. Two steps, as the
   model's sys-xfer-reserve/-move: `new-owner` reserves the obligation, then
   the old owner hands the child over under the child's gate, or the
   reservation is undone. Host operation (B7: not from a world's turn)."
  [child new-owner]
  (require-world :transfer child)
  (require-world :transfer new-owner)
  (require-family! :transfer child new-owner)
  (let [kc (g child rw/W-KID-TOKEN)
        t1 (some-> kc hs/kid-token)
        old (when-not (or (nil? t1) (keyword? t1)) (hs/deref-weak (aget ^objects t1 0)))]
    (if (or (nil? old) (identical? old new-owner) (some? (aget ^objects t1 2)))
      false
      (let [t2 (try
                 (transfer-call! new-owner #(when % (kid-done! % :rollback))
                                 (fn []
                                   (when-not (or (g new-owner rw/W-RELEASED) (g new-owner rw/W-COMPLETE)
                                                 (lt/with-ownership (g child rw/W-FAMILY) #(transfer-cycle? child new-owner)))
                                     (with-close-lock new-owner #(reserve-child! new-owner child nil :transfer)))))
                 ;; a released new owner refuses the host item: no reservation
                 (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
                   (if (hs/condition? e :released) nil (throw e))))]
        (if-not t2
          false
          (let [[lo hi] (if (gate-before? old child) [old child] [child old])
                moved (try
                        ;; issued on the world first in the gate order (H2)
                        (transfer-call!
                         lo #(when-not % (kid-done! t2 :rollback))
                         (fn []
                           (let [lk (g hi rw/W-LOCK)]
                             (when (and (not (or (processing-run*) (hs/held? lk)))
                                        (second-gate! lo hi))
                               (try
                                 (let [^objects h (g child rw/W-HOLDER)]
                                   (when (and (not (g old rw/W-COMPLETE))
                                              (not (g child rw/W-RELEASED)) (not (g child rw/W-COMPLETE))
                                              h (not (holder-dead? h))
                                              (install-owner-edge! child new-owner t1 t2))
                                     ;; the old owner lets go: its scope's close no longer
                                     ;; releases the child, and its obligation ends
                                     (aset h 0 nil)
                                     (hs/flag-set! (aget h 2) true)
                                     (kid-done! t1 :transfer)
                                     ;; queued before the child can complete (its ack is
                                     ;; queued after, FIFO); scheduled after this gate (E3)
                                     (hs/mpsc-add! (g new-owner rw/W-INGRESS)
                                                   #(hold-child! new-owner (rv new-owner (g new-owner rw/W-ROOT)) child false))
                                     (aadd! (g lo rw/W-AFTER) new-owner)
                                     true))
                                 ;; the other world's queued work runs after lo's gate (S4)
                                 (finally (release-second-gate! hi))))))
                         true)
                        ;; a released old owner refuses the host item: nothing moved
                        (catch #?(:clj Throwable :cljs :default) e
                          (if (hs/condition? e :released) false (throw e))))]
            (when-not moved (kid-done! t2 :rollback))
            (boolean moved)))))))

(defn ^:no-doc world-id
  "The world's id: unique within its family (a world, its forks and
   instances share one allocator), stable for the world's life. A fork
   copies its parent's state but has its own id, so state keyed by the id
   (e.g. a wallet) does not carry over to forks (resource authority stays
   outside the engine, user decision 2026-11-17)."
  [w]
  (require-world :world-id w)
  (g w rw/ID))

(defn ^:no-doc descendant?
  "R2: whether `w` descends from `ancestor` (a fork, a fork of a fork, an
   instance of its publication's world, ...). A world is not its own
   descendant; worlds of unrelated families never are. Ownership transfers
   change no answer."
  [w ancestor]
  (require-world :descendant? w)
  (require-world :descendant? ancestor)
  (and (not (identical? w ancestor))
       (same-family? w ancestor)
       (let [a (long (g ancestor rw/ID))]
         (boolean (some #(== a (long (first %))) (g w rw/W-LINEAGE))))))

(defn ^:no-doc peek-state
  "Engine layers: the application state of `w` as this thread sees it now, without an item of
   `w`, also when it is released. For what is written once: anything else can be old."
  [w]
  (g w rw/W-STATE))

(defn ^:no-doc derived?
  "Engine layers: whether `w` descends from another world of its family."
  [w]
  (boolean (seq (g w rw/W-LINEAGE))))

(defn ^:no-doc fork-effect!
  "D3/Q4 `(fork)` in a task body: the fork boundary is this effect's commit.
   The parent continues with [:parent child-world]; in the child the run
   exists parked at the effect and resumes with [:child nil] (Q4)."
  [k ek]
  (if-let [refusal (finalizer-refusal)] (ek refusal)
          (if-let [r (valid-run)]
            (cond
              (comp? (rv (processing-world*) (g r rw/R-OF)))
              (ek (invalid-ex :effect "fork in a computation body is not supported"))
              (g (rv (processing-world*) (g r rw/R-OF)) rw/K-LOCAL)
              (ek (invalid-ex :fork-local "fork in a fork-local task: the fork would retire it (Z#77)"))
              (> (long (or (aget (ctx) 2) 0)) 1)
              (ek (invalid-ex :effect "fork in a nested slice is not supported yet"))
              :else
              (let [w (processing-world*)
                    owner (current-scope! w r)            ; F2: materialized before the boundary
            ;; in the child the effect is a resource its run arms, fired and acknowledged at
            ;; once: the ids in T17's order (resource, activation, wait edge)
                    zid (alloc-ids! w 4)
                    aid (inc zid)
                    a (new-activation! w aid r :one k ek (object-array 1) (object-array 1) 0)
                    eidx (gl r rw/R-EIDX)]
        ;; the child's view: the run resumed at the effect with its delivery
                (s! a rw/A-RESULT [[:child nil] false])
                (s! a rw/A-RESUMED true)
                (s! a rw/A-INLINE false)
                (s! r rw/R-SLICE false)
                (s! r rw/R-EIDX (inc eidx))       ; the child's run took the effect; the parent's did not
                (s! r rw/R-BIND (thread-frame))   ; the child resumes with the frame live at the effect
                (aadd! (g w rw/W-RESUME) a)
                (unregister! w a)                 ; a delivery carrier, not a parked activation
                ;; built privately: published to its family only once the fork
                ;; has committed (§8.1 F7), so no maintenance enters it before
                (let [child (fork-world* w nil (+ zid 3))]
                  (own-child! w owner child true)
          ;; the parent takes the delivery back and continues on its own copy
                  (remove-row! (g w rw/W-RESUME) a)
                  (let [r (rv w r)]
                    (s! r rw/R-SLICE true)
                    (s! r rw/R-EIDX eidx)
                    (set-active! r)
                    (commit! w [:fork (g r rw/ID) (g child rw/ID)])
                    ;; a failure after the registry insertion is the published
                    ;; child's (reported); one before it leaves the committed
                    ;; child unpublished: its host admission is shut now, before
                    ;; the run gets it, and its queued T21 releases it (its
                    ;; completion acknowledges its owner scope)
                    (if (try (publish-world! child #(report! "fork publication" %)) true
                             (catch #?(:clj Throwable :cljs :default) t
                               (report! "fork publication" t) false))
            ;; scheduled after the parent's gate is released (E3)
                      (aadd! (g w rw/W-AFTER) child)
                      (do (s! child rw/W-SHUT :released)
                          (request-close! child nil)))
                    (k [:parent child])))))
            (unwind! ek))))

(defn ^:no-doc fork [] (throw (invalid-ex :outside-body "fork outside a body")))

;; ---------------------------------------------------------------------------
;; Savepoints (§8.2, S1-S7)

(defn- pub-world
  "The publication's world: held strongly while its savepoint is armed,
   weakly afterwards (S9)."
  [^objects cell ww]
  (or (aget cell 0) (hs/deref-weak ww)))

(deftype ^:no-doc Publication [^objects cell ww family-id rank origin act site payload address state local]
  ;; cell: [world (strong while pending) basis (nil once disposed)]
  ;; address: the occurrence's address, beside the payload (S1; nil when
  ;; the effect gave none). Opaque (§3): lookup answers :site, :payload,
  ;; :address and :world only; the engine reads its fields
  #?@(:clj [clojure.lang.ILookup
            (valAt [this k] (.valAt this k nil))
            (valAt [_ k nf] (case k :world (pub-world cell ww) :site site :payload payload :address address nf))]
      :cljs [ILookup
             (-lookup [this k] (-lookup this k nil))
             (-lookup [_ k nf] (case k :world (pub-world cell ww) :site site :payload payload :address address nf))]))
#?(:clj (doseq [v [#'->Publication]] (alter-meta! v assoc :no-doc true)))

(defn- require-publication [op pub]
  (when-not (instance? Publication pub) (throw (wrong-kind op :publication (input-kind pub))))
  pub)

(defn- pub-state [^Publication pub] (.-state pub))
(defn- pub-act [^Publication pub] (.-act pub))
(defn- pub-basis [^Publication pub] (aget ^objects (.-cell pub) 1))
(defn- pub-local? [^Publication pub] (.-local pub))

(defn ^:no-doc publication-phase
  "Library and test reader: :pending, :resumed, :consumed or :abandoned."
  [pub]
  @(pub-state (require-publication :publication-phase pub)))

(defn ^:no-doc publication-basis
  "Library and test reader: the frozen basis world, nil once disposed."
  [pub]
  (pub-basis (require-publication :publication-basis pub)))

(defn ^:no-doc publication-act
  "Test and oracle reader: the act id of the publication's savepoint."
  [pub]
  (pub-act (require-publication :publication-act pub)))

(defn ^:no-doc publication-identity
  "[family-rank origin-world-id act-id]: numbers fixed at publication,
   naming it within its family (`trace/anchor-id`)."
  [pub]
  (let [^Publication p (require-publication :publication-identity pub)]
    [(.-rank p) (.-origin p) (.-act p)]))

(defn- publication-world
  "Choose the slice's world for a publication operation (Z#46), or the
   origin for a host call. S3 allows a descendant to use the frozen basis
   while leaving the original savepoint edge alone."
  [^Publication pub allow-descendant?]
  (prohibit-initializer-reentry!)
  (if (processing-run*)
    (let [w (processing-world*)
          origin (.-origin pub)]
      (when-not (and (identical? (.-family-id pub) (g w rw/W-NEXT))
                     (inherited-id? w origin (.-act pub)))
        (throw (invalid-ex :lineage "the publication is outside this world's lineage" {:row (.-act pub)})))
      (when (and (not allow-descendant?) (not= origin (id-of w)))
        (throw (forked-ex)))
      w)
    (:world pub)))

(defn- let-go-world!
  "S9: a publication whose savepoint is no longer armed keeps only its basis."
  [pub]
  (aset ^objects (.-cell ^Publication pub) 0 nil))

(declare collected-abandon!)

(defn- publication-collector
  "The collection action of a publication (S7 when still pending), built in
   its own function: it holds the world weakly, the activation id and the
   state, never the publication. JVM: it only submits to spindel's executor
   (H2: collection actions never drain a world)."
  [ww aid state]
  (let [act (fn []
              (when (= :pending @state)
                (when-let [w (hs/deref-weak ww)]
                  (try (collected-abandon! w aid state)
                       (catch #?(:clj Throwable :cljs :default) _ nil)))))]
    (fn [] #?(:clj (hs/off-collector! act) :cljs (act)))))

(defn- publication
  "S1: a read-only publication (no assoc, so it is never copied by accident).
   Dropping it while pending abandons its run (S7): the collection action
   holds the world, the activation id and the state, never the publication."
  [w aid site payload address basis local]
  (let [state (clojure.core/atom :pending)
        ;; weakly: the world may reach the publication (a handler storing it),
        ;; and a strong reference here would keep that cycle alive forever
        ww (hs/weak w)
        p (Publication. (object-array [w basis]) ww (g w rw/W-NEXT) (:rank (g w rw/W-FAMILY)) (id-of w) aid site payload address state local)]
    (hs/on-collect! p (publication-collector ww aid state))
    p))

(defn ^:no-doc install-handlers!
  "Merges `table` ({site handler}) into `w`'s savepoint handlers; a handler is
   called with the publication after the publishing commit (H3). `:default`
   matches every site without its own entry. Not a host item: it works on
   any thread, also before a non-inline world runs. Installed as a watch
   table is (`install!`): merged outside the lifetime monitor, stored under
   it if no other installation completed meanwhile (another thread's:
   retried). A savepoint basis refuses it (S1, frozen)."
  [w table]
  (require-world :install-handlers w)
  (refuse-frozen! w)
  (install! (fn []) (constantly w) #(g % rw/W-SP-HANDLERS) #(s! %1 rw/W-SP-HANDLERS %2) #(merge % table))
  w)

(defn- savepoint-refusal [w r]
  (cond
    (comp? (rv w (g r rw/R-OF))) (invalid-ex :effect "savepoint in a computation body is not supported")
    (> (long (or (aget (ctx) 2) 0)) 1) (invalid-ex :effect "savepoint in a nested slice is not supported yet")
    (g w rw/W-RELEASED) (released-ex)))

(defn ^:no-doc inline-savepoint-world
  "The active world when its running body can publish a handled savepoint."
  []
  (when-not (finalizer-refusal)
    (when-let [r (valid-run)]
      (let [w (processing-world*)]
        (when (and (inline-in-turn? w) (nil? (savepoint-refusal w r))) w)))))

(defn ^:no-doc savepoint-effect!
  "S1 `(savepoint site payload)`: with a handler for `site`, the run arms a
   savepoint resource and parks on it (T17), and a publication is offered to
   the handler, holding a frozen basis of the world at this commit and
   `address` (nil for the built-in effect, else what a registered effect's
   savepoint op carried) beside `payload`; without one the effect is the
   identity on `payload`. The resource has no controller: cancelled, it
   joins at once, and its publication is no longer pending (:abandoned;
   the basis stays an anchor). No savepoint is armed in a released world
   (T21, §8.2 S1): the release cancels every run that is not already in
   cleanup, and a finalizer cannot publish (B8); as a guard, the effect
   fails with :org.replikativ.spindel.core/released in the body before any
   state change, as a creation there throws. Other resources (timer,
   offload, op, external) of a cleanup run still arm: they complete on
   their own."
  [site payload address k ek]
  (if-let [refusal (finalizer-refusal)] (ek refusal)
          (if-let [r (valid-run)]
            (let [w (processing-world*)
                  handlers (g w rw/W-SP-HANDLERS)
                  h (or (get handlers site) (get handlers :default))]
              (if (nil? h)
                (k payload)
                (if-let [refusal (savepoint-refusal w r)]
                  (ek refusal)
                  (arm-and-park! r :savepoint k ek
                                 (fn [w z]
                         ;; the basis is a fork of this commit that is never run, only forked;
                         ;; its run continues with the frame live at the effect
                                   (s! (rv w r) rw/R-BIND (thread-frame))
                                   (let [basis (fork-world* w)
                                       ;; S1: never run, never changed. Unborn (E4) before it is
                                       ;; published, so neither maintenance nor any handoff runs its
                                       ;; copied work; frozen, so no host operation reaches it
                                       ;; (activate!, swap-world!, send-world!, ...)
                                         _ (s! basis rw/W-UNBORN true)
                                         _ (s! basis rw/W-SHUT :frozen)
                                         _ (publish-world! basis)
                                         pub (publication w (id-of z) site payload address basis
                                                          (boolean (g (rv w (g (rv w r) rw/R-OF)) rw/K-LOCAL)))]
                                   ;; the publication ends with its run (its state, its
                                   ;; strong world reference); only this world's copy
                                   ;; holds it (F1), set after the basis was cut. The cell
                                   ;; weakly: it holds the basis, and this row outlives the
                                   ;; publication (the basis's MVCC token cell lists it), so
                                   ;; a strong one keeps the basis, and through its token
                                   ;; this row, reachable while `w` lives (P pins only its
                                   ;; basis pages, §8.2)
                                     (set-ctl! w (rv w z) {:publication [(.-state ^Publication pub)
                                                                         (hs/weak (.-cell ^Publication pub))]})
                           ;; the parent's own copy of the run keeps no slice (it is parked)
                                     (set-active! (rv w r))
                                     (aadd! (g w rw/W-CALLBACKS) [(fn [_ _] (h pub)) [nil false]])))))))
            (unwind! ek))))

(defn ^:no-doc savepoint [_ _] (throw (invalid-ex :outside-body "savepoint outside a body")))

(defn- sp-res
  "The savepoint resource `zid` as `w` holds it while armed: its own row, or
   one it inherited (dormant)."
  [w zid]
  ;; an unborn instance without a pending ID has none (activate!: :missing)
  (when (some? zid)
    (let [zid (long zid)
          ;; the armed set is keyed by ID; the dormant list is short
          z (or (some-> (g w rw/W-ARMED) (hs/oset-get zid))
                (loop [zs (seq (g w rw/W-DORMANT))]
                  (when zs
                    (let [z (first zs)] (if (== (id-of z) zid) z (recur (next zs)))))))]
      (when (and z (== rw/Z-ARMED (gl (peek-row w z) rw/Z-PHASE))) z))))

(defn- sp-fire!
  "S2/S4 = T18 then T15: the savepoint fires `ok v` and joins."
  [w z v]
  (let [z (rv w z)]
    (resource-fire! w z [v false])
    (resource-ack! w z)))

(defn ^:no-doc claim-body-state!
  "Admit a one-shot body operation before making its claim visible."
  [state expected claimed]
  (require-body!)
  (compare-and-set! state expected claimed))

(defn- admit-owner!
  "Admission of an owner's operation on its world's own publication (S2,
   S7, S9): refused as any host admission in a shut world (a frozen basis,
   an unpublished F7 child), but not for a release. Whether its savepoint
   is still armed is decided in the item, under the gate: after T21 it is
   not (T21 cancelled its run), and the operation changes nothing instead
   of throwing; a check of the release before the item would race T21
   committing meanwhile."
  [w]
  (when (and (g w rw/W-SHUT) (not (g w rw/W-RELEASED))) (admit-world! w)))

(defn ^:no-doc resume!
  "S2: continues the publication's savepoint with `v`, at most once. After
   its world's release it does nothing and returns nil: T21 cancelled the
   run and ended the publication (`:abandoned`). A resume racing the
   release is admitted and finds the savepoint gone in its item, which
   changes nothing (a refused log entry); it does not throw."
  [pub v]
  (require-body!)
  (require-publication :resume pub)
  (let [state (pub-state pub)
        w (publication-world pub false)]
    (when (= :pending @state)
      (when w
        (admit-owner! w)
        (admit-host-domain! w false)
        (ingress* w
                  #(when (= :pending @state)
                     (let [zid (pub-act pub)]
                       (if-let [z (sp-res w zid)]
                         (do (reset! state :resumed)
                             (let-go-world! pub)
                             (sp-fire! w z v))
                         (refuse! w [:resource-fire zid]))))
                  false))))
  nil)

(defn- abandon-item
  "S7's item: under the gate, the savepoint still pending decides. After T21
   it is not (T21 cancelled its run): a refused entry, nothing changes."
  [w zid state on-accept]
  #(when (= :pending @state)
     (if-let [z (sp-res w zid)]
       (let [r (rv w (g z rw/OWNER))]
         (reset! state :abandoned)
         (when on-accept (on-accept))
         (cancel! w r :org.replikativ.spindel.core/abandoned)
         (commit! w [:cancel (g r rw/ID)]))
       (refuse! w [:cancel zid]))))

(defn- abandon-act!
  "S7 = T14: the run parked on the savepoint is cancelled; the resource joins
   at once."
  [w zid state on-accept]
  (when (= :pending @state)
    ;; S7 is release-like, including when called from a local finalizer.
    (admit-owner! w)
    (dispatch-after! w (abandon-item w zid state on-accept)))
  nil)

(defn- collected-abandon!
  "S7 of a publication collected while pending (H2: never on the collector;
   JVM on spindel's executor, JS in the collection callback): S7's item,
   enqueued and handed to the drainer under a finish reservation, so it runs
   before T21 finishes the world. Once T21 was published it is refused
   silently, with no entry (T21 cancelled the run and ended the publication),
   as a shut world refuses it (`admit-owner!`); the collector has no caller."
  [w zid state]
  (when (= :pending @state)
    #?(:clj (when (hs/submit-enter! (g w rw/W-SUBMITTING))
              (try (admit-owner! w)
                   (hs/mpsc-add! (ingress w) (abandon-item w zid state nil))
                   (finally (unreserve! w)))
              (handoff! w))
       :cljs (when-not (g w rw/W-RELEASED)
               (admit-owner! w)
               (hs/mpsc-add! (ingress w) (abandon-item w zid state nil))
               (handoff! w))))
  nil)

(defn ^:no-doc abandon!
  "S7: cancels the run suspended at the publication with err :org.replikativ.spindel.core/abandoned."
  [pub]
  (require-publication :abandon pub)
  (when-let [w (publication-world pub false)]
    (abandon-act! w (pub-act pub) (pub-state pub) #(let-go-world! pub)))
  nil)

(defn- require-instance-family! [basis owner]
  (require-family! :instantiate basis owner))

(defn- publish-instance! [child basis act owner]
  (publish-world! child)
  (when (logging? child)
    (lt/with-ownership (g child rw/W-FAMILY) #(swap! (:owner-events (g child rw/W-FAMILY)) conj
                                                     [:instance (id-of child) (ffirst (g basis rw/W-LINEAGE)) act (id-of owner)])))
  child)

(defn- instantiate* [pub owner init-state]
  (require-body!)
  (require-publication :instantiate pub)
  (let [b (or (pub-basis pub)
              (throw (invalid-ex :disposed "instantiate: the publication is disposed")))
        selected (publication-world pub true)
        owner (or owner selected
                  (throw (invalid-ex :owner "instantiate: the publication's world is gone; name an owner")))]
    (require-world :instantiate owner)
    (require-instance-family! b owner)
    (when (pub-local? pub)
      (throw (invalid-ex :fork-local "instantiate: the run is fork-local, every instance would retire it (Z#77)")))
     ;; Compute the initial state before allocating the instance, then set
     ;; it directly while the instance is still private.
    (let [initial (g b rw/W-STATE)
          st (if init-state (with-instance-initializer init-state initial) initial)
          act (pub-act pub)]
      (publish-instance! (instance-world* b act owner st nil) b act owner))))

(defn ^:no-doc instantiate
  "S3: a frozen fork of the publication's basis, not yet activated: the
   run's copy is parked on its savepoint, which is the fork's pending
   activation. Any number of instances are independent. The root scope of
   `owner` owns the instance once it is activated. This defaults to the
   slice's world in a slice, or the publication's world on the host. The
   owner must be of the same family. The pure `init-state`
   (state -> state) runs before anyone can reach the instance. Options are
   `:owner` and `:init-state`; an unknown key is refused before anything
   is made, a key given as nil is omitted."
  ([pub] (instantiate pub nil))
  ([pub opts]
   (let [{:keys [owner init-state]} (options :instantiate #{:owner :init-state} opts)]
     (instantiate* pub owner init-state))))

(declare consume-pending)

(defn ^:no-doc consume!
  "S8: continues the run suspended at the publication only in `k` new
   instances (owned by `owner`, default the publication's world), never in
   its own world: its savepoint is consumed, so it can no longer be resumed
   or abandoned, and its finalizers never run there. Refused (throws, the
   publication stays pending) unless the savepoint is armed and the run
   holds no other resource (S6). `init-of` and the `init-state` functions
   it returns must be pure. They set each instance's initial state under
   the committing gate and cannot re-enter the engine. Returns the
   instances, unborn.

   An ended publication (`:abandoned`: abandoned by its owner, or its run
   cancelled, by its world's release T21 among others) has no continuation
   left to consume, but its basis survives until S9: S8 is then `k`
   instantiations of it (S3), owned by `owner` (default the publication's
   world, whose release discards an instance at activation, F2). Options
   are `:owner` and `:init-of`; an unknown key is refused before anything is
   consumed, a key given as nil is omitted."
  ([pub k] (consume! pub k nil))
  ([pub k opts]
   (let [{:keys [owner init-of]} (options :consume #{:owner :init-of} opts)]
     (require-body!)
     (require-publication :consume pub)
     (let [w0 (publication-world pub false)]
       (if (and (= :abandoned @(pub-state pub)) (pub-basis pub))
         (let [owner (or owner w0 (throw (invalid-ex :owner "consume!: the publication's world is gone; name an owner")))]
           (mapv (fn [i] (instantiate* pub owner (when init-of (init-of i)))) (range k)))
         (consume-pending pub k owner init-of w0))))))

(defn- consume-pending
  "S8 of a pending publication (`consume!`); `w0` its world."
  [pub k owner init-of w0]
  (let [w (or w0 (throw (invalid-ex :consume "consume: the savepoint is not pending")))
        owner (require-world :consume (or owner w))
        act (pub-act pub)
        state (pub-state pub)]
    (host-call!
     w
     (fn []
       (let [z (sp-res w act)
             run (when z (g z rw/OWNER))
             basis (pub-basis pub)]
         (cond
           (or (nil? z) (nil? basis) (not= :pending @state))
           (do (refuse! w [:consume act])
               (throw (invalid-ex :consume "consume: the savepoint is not pending")))
           (pub-local? pub)
           (do (refuse! w [:consume act])
               (throw (invalid-ex :fork-local "consume: the run is fork-local, every instance would retire it (Z#77)")))
           (> (acount (g (peek-row w run) rw/R-RES)) 1)
           (do (refuse! w [:consume act])
               (throw (invalid-ex :consume "consume: the run holds resources besides its savepoint (S6)")))
           :else
           (do
             (require-instance-family! basis owner)
              ;; Evaluate all initializers before allocating the first instance.
             (let [initial (g basis rw/W-STATE)
                   indices (range k)
                   states (if init-of
                            (with-instance-initializer
                              (fn [indices]
                                (mapv (fn [i] (if-let [init (init-of i)] (init initial) initial)) indices))
                              indices)
                            (mapv (constantly initial) indices))
                   n (count states)
                   instances (if (pos? n)
                               (let [id (alloc-ids! basis n)]
                                 (mapv (fn [i state] (instance-world* basis act owner state (+ id i)))
                                       (range n) states))
                               [])]
               (reset! state :consumed)
               (s! (rv w run) rw/R-FINS nil)    ; the continuation lives on in the instances only
               (commit! w [:consume act k])
               (let-go-world! pub)
               (doseq [child instances] (publish-instance! child basis act owner))
               instances))))))))

(defn ^:no-doc dispose!
  "S9: ends a publication used as an anchor. A pending one is abandoned
   first (S7); then it drops its basis and its world. Instantiating it
   afterwards is refused."
  [pub]
  (require-publication :dispose pub)
  (let [w (publication-world pub false)]
    (when (and w (= :pending @(pub-state pub)))
      (abandon-act! w (pub-act pub) (pub-state pub) #(let-go-world! pub))))
  (let [^objects cell (.-cell ^Publication pub)]
    (aset cell 0 nil)
    (aset cell 1 nil))
  nil)

(defn ^:no-doc activate!
  "S4: resumes an instantiated fork's pending activation with `v`. The fork
   is born here: the root scope of its owner (`instantiate`) owns it (F2).
   A command (§4.4): true committed, false refused (`w` is not unborn, was
   released, also by losing to its owner's release, or its pending
   activation is missing), nil queued and not decided during this call."
  [w v]
  (require-body!)
  (require-world :activate w)
  ;; C2: a sealed instance refuses at admission, and in the item when the
  ;; seal landed while it was queued
  (admit-change! w)
  (gated w
         (let [zid (g w rw/W-PENDING-ACT)
               refuse #(do (refuse! w [:resource-fire (or zid 0)] nil %) false)]
           (cond
             (g w rw/W-RELEASED) (refuse :released)
             (not (g w rw/W-UNBORN)) (refuse :born)
             (host-sealed? w) (refuse :sealed)
             (nil? (sp-res w zid)) (refuse :missing)
             :else
             (do
               ;; F2: a released owner releases the still-unborn instance.
               (when-let [pw (g w rw/W-PUB-WORLD)]
                 (publish-owned-child! pw w nil))
               (if (g w rw/W-RELEASED)
                 (refuse :released)
                 (let [z (sp-res w zid)]
                   (s! w rw/W-UNBORN false)
                   (s! w rw/W-PENDING-ACT nil)
                   ;; the obligations owed while unborn run first; their
                   ;; supply goes on the fire's entry
                   (run-owed! w)
                   (sp-fire! w z v)
                   ;; Settle the other inherited resources in this first turn.
                   (when (or (g w rw/W-DORMANT) (g w rw/W-DISCHARGE)) (activate-dormant! w))
                   (when (g w rw/W-NORMALIZE) (normalize! w))
                   true)))))))

(defn ^:no-doc offload [& _] (throw (invalid-ex :outside-body "offload outside a body")))

(defn ^:no-doc external [_] (throw (invalid-ex :outside-body "external outside a body")))
(defn ^:no-doc finalizer-clause [_ _] (throw (invalid-ex :outside-body "finalizer clause outside a body")))
(defn ^:no-doc await-finalization [_] (throw (invalid-ex :outside-body "await-finalization outside a body")))
(defn ^:no-doc await-op [& _] (throw (invalid-ex :outside-body "await-op outside a body")))

(defn ^:no-doc sleep [_] (throw (invalid-ex :outside-body "sleep outside a body")))

(defn ^:no-doc track [_] (throw (invalid-ex :outside-body "track outside a body")))
(defn ^:no-doc await [_] (throw (invalid-ex :outside-body "await outside a body")))
(defn ^:no-doc await-all [_] (throw (invalid-ex :outside-body "await-all outside a body")))
(defn ^:no-doc take! [_] (throw (invalid-ex :outside-body "take! outside a body")))
(defn ^:no-doc put!
  "Sends a value from a task. Returns true when accepted, false if the
   mailbox closed first. Suspends the task while capacity is exhausted."
  [_ _] (throw (invalid-ex :outside-body "put! outside a task body")))
(defn ^:no-doc acquire! [_] (throw (invalid-ex :outside-body "acquire! outside a body")))
(defn ^:no-doc select!
  "Atomically chooses one mailbox arm in a task. Pass a nonempty vector of
   [:take mailbox] or [:put mailbox value] arms. Returns [zero-based-index
   value], where a put returns true on delivery or buffering, false on
   close. A selected take from a closed, empty mailbox throws the closed error
   with the zero-based :arm-index in its ex-data.
   Already-ready ties use input order. Otherwise the task suspends and
   withdraws every other arm when one wins."
  [_] (throw (invalid-ex :outside-body "select! outside a task body")))

(defn ^:no-doc await-any [_] (throw (invalid-ex :outside-body "await-any outside a body")))

;; ---------------------------------------------------------------------------
;; Custom effects (M6 R3): a handler returns an op, the engine executes it;
;; handlers never see continuations.

(defonce ^:private effect-handlers (clojure.core/atom {}))

;; the captured values of a body that captures none: the expansion of `spin`
;; and `task` refers to it, so it exists on both platforms
(def ^:no-doc empty-inputs (object-array 0))

(defonce ^:private effect-checks (clojure.core/atom {}))

(defn ^:no-doc register-effect-check!
  "An argument check of the registered effect `sym`, internal to spindel's
   own effects: `(check args)` runs before the occurrence key is allocated
   and throws to refuse the call, which then consumes no ordinal (§8.2
   addresses stay those of the calls that were made)."
  [sym check]
  (swap! effect-checks assoc sym check)
  sym)

(defn ^:no-doc register-effect!
  "R3: makes `sym` (qualified) an effect of spin/task bodies. `handler` is
   `(fn [args ctx] op)`, called inside the slice. The contract keys of
   `ctx` are `:effect`, `:site` (stable per call site), `:frame`, `:key`
   and `:path` (§8.2 addresses), and `:run`: an opaque equality token,
   non-nil, equal throughout one run and distinct across successive runs
   of the same frame in a world (its representation is unspecified).
   `:effect-index` is diagnostic. A compiler preparation, when present, is
   passed as `:prepared`. `op` is one of [:value v], [:error e],
   [:external f] (R2), [:await h], [:savepoint site payload] or
   [:savepoint site payload {:address a}] (S1, multi-shot; the
   three-element op publishes with address nil). Any other op settles
   `:org.replikativ.spindel.core/invalid :effect` through the body's
   error path. Bodies compiled before registration do not see the effect."
  [sym handler]
  (swap! effect-handlers assoc sym handler)
  #?(:clj (swap! ms/extra-breakpoints assoc sym `bp-custom))
  sym)

(defn ^:no-doc registered-effect-handler [sym]
  (get @effect-handlers sym))

(defn- effect-op
  "R3: `op`, a registered effect handler's result, as `[tag x y address]`
   when it is one of the frozen vocabulary (`register-effect!`), else nil:
   a two-element op is returned as it is. A savepoint op's fourth element
   is nil or exactly `{:address a}`."
  [op]
  (when (vector? op)
    (let [n (count op)]
      (case (when (pos? n) (nth op 0))
        (:value :error :external :await) (when (== n 2) op)
        :savepoint (case n
                     3 [:savepoint (nth op 1) (nth op 2) nil]
                     4 (let [opts (nth op 3)]
                         (when (or (nil? opts)
                                   (and (map? opts) (== 1 (count opts)) (contains? opts :address)))
                           [:savepoint (nth op 1) (nth op 2) (:address opts)]))
                     nil)
        nil))))

(defn- effect-context [sym r site key prepared]
  (cond-> {:effect sym :site site :run (g r rw/ID) :effect-index (gl r rw/R-EIDX)
           :key key :frame (frame-of (rv (processing-world*) (g r rw/R-OF))) :path (g r rw/R-PATH)}
    (some? prepared) (assoc :prepared prepared)))

(defn ^:no-doc custom-effect!
  ([sym args site k ek]
   (custom-effect! sym args site k ek nil))
  ([sym args site k ek prepared]
   (if-let [refusal (finalizer-refusal)]
     (ek refusal)
     (if-let [r (valid-run)]
       (let [h (or (get @effect-handlers sym)
                   (throw (invalid-ex :effect "unregistered effect" {:op sym})))
             ;; [thrown] or nil: CLJS may throw nil or false
             refusal (when-let [check (get @effect-checks sym)]
                       (try (check args) nil (catch #?(:clj Throwable :cljs :default) t [t])))]
         (if refusal
           (ek (nth refusal 0))
           ;; §8.2 addresses: counted on entry, before a savepoint freezes the run
           (let [key (effect-key! r site)
                 op (try (h args (effect-context sym r site key prepared))
                         (catch #?(:clj Throwable :cljs :default) t [:error t]))]
             (if-let [[tag x y address] (effect-op op)]
               (case tag
                 :value (k x)
                 :error (ek x)
                 :external (external-effect! x k ek)
                 :savepoint (savepoint-effect! x y address k ek)
                 :await (await-effect! x k ek))
               (ek (invalid-ex :effect "an effect handler returned no op" {:op sym :value op}))))))
       (unwind! ek)))))

;; ---------------------------------------------------------------------------
;; Body macros (partial-cps)

#?(:clj
   (do
     (def ^:no-doc effect-arities
       "The argument counts of each built-in effect, [least most]. The native
        emitters below and the SCI emitter refuse any other count when they
        expand the call, so an extra argument is never dropped."
       '{track [1 1] await [1 1] await-all [1 1] await-any [1 1] take! [1 1] put! [2 2] select! [1 1] acquire! [1 1]
         offload [1 2] external [1 1] await-finalization [1 1] await-op [1 2] fork [0 0]
         savepoint [2 2] sleep [1 1] append! [2 2]})
     (defn ^:no-doc check-effect-arity!
       "`args` of a call of the built-in effect `effect` (its unqualified
        name), or throws at expansion."
       [effect args]
       (let [[lo hi] (effect-arities effect)
             n (count args)]
         (when-not (<= lo n hi)
           (throw (invalid-ex :effect (str effect " takes " (if (= lo hi) lo (str lo " or " hi)) " arguments, not " n
                                           (when (= 'savepoint effect)
                                             "; a savepoint with options is org.replikativ.spindel.savepoint/savepoint"))
                              {:op effect :expected [lo hi] :actual n})))
         args))
     (defn- arity!
       "The arguments of the call in `ctx` of the built-in effect `effect`;
        a refusal names the effect as written (`take!` or `acquire!`)."
       [ctx effect args]
       (let [written (some-> (:form ctx) first name symbol)]
         (check-effect-arity! (if (contains? effect-arities written) written effect) args)))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-track [ctx r e]
       (fn [args] (let [[x] (arity! ctx 'track args)] `(track-effect! (row-of :track ~x) ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-await [ctx r e]
       (fn [args] (let [[x] (arity! ctx 'await args)] `(await-effect! ~x ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-await-all [ctx r e]
       (fn [args] (let [[xs] (arity! ctx 'await-all args)] `(await-all-effect! ~xs ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-await-any [ctx r e]
       (fn [args] (let [[xs] (arity! ctx 'await-any args)] `(await-any-effect! ~xs ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-savepoint [ctx r e]
       (fn [args] (let [[site payload] (arity! ctx 'savepoint args)] `(savepoint-effect! ~site ~payload nil ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-fork [ctx r e]
       (fn [args] (arity! ctx 'fork args) `(fork-effect! ~r ~e)))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-offload [ctx r e]
       (fn [args] (let [[f opts] (arity! ctx 'offload args)] `(offload-effect! ~f ~opts ~r ~e))))
     (defn ^:no-doc bp-finalizer [ctx k ek]
       (ms/finalizer-breakpoint ioc/invert `begin-finalizer! `finish-finalizer! ctx k ek))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-await-finalization [ctx r e]
       (fn [args] (let [[op] (arity! ctx 'await-finalization args)] `(await-finalization-effect! ~op ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-await-op [ctx r e]
       (fn [args] (let [[op opts] (arity! ctx 'await-op args)] `(await-op-effect! ~op ~opts ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-external [ctx r e]
       (fn [args] (let [[f] (arity! ctx 'external args)] `(external-effect! ~f ~r ~e))))
     (declare site-of)
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-custom [ctx r e]
       (let [{:keys [env form]} ctx
             sym (ms/canonical (ioc/var-name env (first form)))
             site (site-of form)
             prepared (compiler/prepare-effect {:effect sym :site site :form form :env env})]
         (fn [args]
           (if (some? prepared)
             `(custom-effect! '~sym [~@args] ~site ~r ~e '~prepared)
             `(custom-effect! '~sym [~@args] ~site ~r ~e)))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-sleep [ctx r e]
       (fn [args] (let [[ms] (arity! ctx 'sleep args)] `(sleep-effect! ~ms ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-consume [ctx r e]
       (fn [args] (let [[x] (arity! ctx 'take! args)] `(consume-effect! (row-of :take ~x) ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-put [ctx r e]
       (fn [args] (let [[x v] (arity! ctx 'put! args)] `(put-effect! (row-of :put ~x) ~v ~r ~e))))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-select [ctx r e]
       (fn [args] (let [[arms] (arity! ctx 'select! args)] `(select-effect! ~arms ~r ~e))))
     (defn ^:no-doc append-site! [h v] (append! h v))
     (defn ^:no-doc ^:is.simm.partial-cps.ioc/eager-arguments bp-append [ctx r e]
       (fn [args] (let [[h v] (arity! ctx 'append! args)] `(append-effect! ~h ~v ~r ~e))))
     (defn- opaque-head? [env h]
       (or (#{'quote 'var 'fn 'fn* 'reify 'deftype 'proxy 'reify* 'deftype*} h)
           (contains? #{'clojure.core/fn 'cljs.core/fn}
                      (ms/head-name env h))))
     (defn- var-key
       "A stable key for dynamic var `v` (its qualified name) in `env`."
       [env v]
       (keyword (str (or (ioc/var-name env v) v))))
     (defn- cljs-binding [env h]
       ;; `clojure.core/binding` is what a CLJ macro's syntax quote emits (`with-world`)
       (when (and (:ns env) (#{'binding 'cljs.core/binding 'clojure.core/binding} h) (not (ms/local? env h)))
         (fn [[_ bvec & body]]
           (ms/synchronous-region
            `(push-bindings! [~@(for [[v e] (partition 2 bvec)]
                                  `[~(var-key env v) (fn [] ~v) (fn [x#] (set! ~v x#)) ~e])])
            `pop-bindings! body `enter-finally! `exit-finally! `leave-finalizer!))))
     (defn- register-finally [env form task-body?]
       (ms/register-regions
        env form
        {:opaque? opaque-head? :resolve-head ms/head-name
         :rewrite-head (when task-body? {`append! `append-site!})
         :expand (fn [env x]
                   (let [h (first x)]
                     (when (and (symbol? h) (not (ms/local? env h)) (ms/macro-meta env h)
                                (not (#{`with-path `with-scope} (ms/head-name env h))))
                       (ioc/expand-macro x env))))
         :region-call? (fn [env h]
                         (let [sym (ms/head-name env h)]
                           (or (ms/region-operation? sym) (contains? (ms/effects) sym))))
         :binding-form cljs-binding :check-domain `require-body! :guard `guard-catch!
         :catch-type (if (:ns env) :default 'Throwable) :enter `enter-finally! :intrinsic `finalizer-clause}))
     (defn- body-fn
       ([env body] (body-fn env body false))
       ([env body task-body?]
        (let [r (gensym "r") e (gensym "e")
              effects (cond-> (ms/effects) task-body? (assoc `append-site! `bp-append))
              params {:r r :e e :env env :breakpoints effects :opaque-scopes ms/opaque-scopes}]
          `(fn [~r ~e] ~(ioc/invert params (register-finally env (cons 'do body) task-body?))))))
     (defn- inputs-form
       "The captured values as an array, built without an intermediate vector."
       [frees]
       (if (empty? frees)
         `empty-inputs
         (let [a (with-meta (gensym "in") {:tag 'objects})]
           `(let [~a (object-array ~(count frees))]
              ~@(map-indexed (fn [i x] `(aset ~a ~i ~x)) frees)
              ~a))))
     (defn- site-of [form]
       (compiler/site-id *ns* form))
     (defmacro ^:no-doc spin
       "A cached reactive computation (T3). Inside a body it is created in the
        running computation's basis and adopted by later runs."
       [& body]
       (let [frees (vec (sort-by str (filter symbol? (ms/free-variables-or-all &env (cons 'do body)))))]
         `(create-comp! ~(site-of &form) ~(inputs-form frees) ~(body-fn &env body))))
     (defmacro ^:no-doc fold-spin
       "A spin whose initial source can be released as the fold progresses."
       [[source inputs state] & body]
       `(create-comp-with-state! ~(site-of &form)
                                 ~(inputs-form (cons `(fold-key ~source) inputs))
                                 ~(body-fn &env body) ~state))
     (defmacro ^:no-doc with-scope
       "An explicit scope (T16): tasks spawned inside are owned by it and are
        cancelled when it closes, at normal exit, on error or on cancel."
       [& body]
       (ms/synchronous-region `(open-scope!) `close-scope-fx! body `enter-finally! `exit-finally! `leave-finalizer!))
     (defmacro ^:no-doc convey
       "B10: host-level `binding`s of dynamic var `v` reach the tasks and
        computations created under them. JVM: every binding does; no-op. CLJS:
        only declared vars (bindings inside bodies need no declaration)."
       [v]
       (when (:ns &env)
         `(register-conveyed! ~(var-key &env v) (fn [] ~v) (fn [x#] (set! ~v x#)))))
     (defmacro ^:no-doc with-path
       "§8.2 P1-P6: labels the effect sites reached in `body` with the vector
        `p` appended to the run's path; a registered effect receives the path
        in its context (`:path`), and tasks and computations created inside
        inherit it. Restored when `body` exits, however it exits. Outside a
        body it runs `body` unlabeled."
       [p & body]
       (ms/synchronous-region `(push-path! ~p) `pop-path! body `enter-finally! `exit-finally! `leave-finalizer!))
     (defmacro ^:no-doc with-key
       "§5.2 (Z#82): the creations in `body` (also in the functions it calls),
        in the running run, have the creation key [site K n]: K the keys of
        the active `with-key` forms, outermost first, `n` the run's earlier
        creations with the same site and K. A computation run adopts the
        predecessor with the same key, in any order. `k` is an immutable
        value, compared by value, evaluated once before `body`. `body` runs
        synchronously: an effect in it does not compile; the computations and
        tasks it creates run in their own scopes. Outside a body it runs
        `body` unkeyed."
       [k & body]
       `(with-key* ~k (fn [] ~@body)))
     (defmacro ^:no-doc defeffect
       "R3: defines effect `name` in this namespace: `(defeffect choose [args
        ctx] op-form)`; see register-effect!. It registers at expansion too,
        so later bodies in the same file see it."
       [name [args ctx] & body]
       (let [sym (symbol (str *ns*) (str name))]
         (swap! ms/extra-breakpoints assoc sym `bp-custom)
         `(do (defn ~name [& _#] (throw (invalid-ex :outside-body ~(str name " outside a body"))))
              (register-effect! '~sym (fn [~args ~ctx] ~@body)))))
     (defmacro ^:no-doc task
       "A task (T4): started at once; structured child of the creating run."
       [& body]
       (let [frees (vec (sort-by str (filter symbol? (ms/free-variables-or-all &env (cons 'do body)))))]
         `(start-task-at! ~(site-of &form) ~(inputs-form frees) ~(body-fn &env body true))))
     (defmacro ^:no-doc task-with
       "`task` with options, a map evaluated at run time. `{:fork-local? true}`
        (Z#77): the task, and every task its runs create under their scopes,
        is retired in every fork of the world without running anything (no
        finalizer); its waiters there get :org.replikativ.spindel.core/forked with :fork-local? true.
        Fork-local tasks are refused inside a computation. `:limits` is
        reserved. Omitted or nil limits allow ordinary task admission. An
        unknown key is refused before the task is created; a key given as
        nil is omitted."
       [opts & body]
       (let [frees (vec (sort-by str (filter symbol? (ms/free-variables-or-all &env (cons 'do body)))))]
         `(start-task-at! ~(site-of &form) ~(inputs-form frees) ~(body-fn &env body true) ~opts)))
     (defmacro ^:no-doc body*
       "A body (fn [ok err]) compiled like a spin's, in the enclosing scope."
       [& body]
       (body-fn &env body))
     (defmacro ^:no-doc aseq
       "A pull sequence (C0): `(aseq [s init] body...)`. For state `s` the body
        returns `[v s']` (the element and the next state) or nil (the end); it
        may await. Elements are realized on first read, once per world, and
        shared by every reader. Returns the head position."
       [[s init] & body]
       (let [frees (vec (sort-by str (filter symbol? (ms/free-variables-or-all
                                                      &env (list 'fn [s] (cons 'do body))))))]
         `(new-aseq-at ~(site-of &form) ~(inputs-form frees) (fn [~s] (body* ~@body)) ~init)))))
