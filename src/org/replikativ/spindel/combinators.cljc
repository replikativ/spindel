(ns ^:no-doc org.replikativ.spindel.combinators
  "Combinators (.internal/m6-phase-a-design.md R4, R7, R8).

   Most combinators build lazy, cached, reactive computations (spins).
   Race and timeout build eager, one-shot tasks. A race's losers
   lose its demand, so a loser demanded only by the race goes idle and its
   run is cancelled (§3.3); a loser demanded elsewhere keeps running. Tasks
   passed in are observed, never cancelled."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as engine :refer [spin task await await-all await-any]])
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.engine :refer [spin task]])))

;; §5.0: a constructor's operand kinds, as the preflight resolved them
;; (after any wait for a pending creation), against what its body accepts,
;; before anything is created
(def ^:private group-refused #{:stream :mailbox :semaphore})
(def ^:private await-refused #{:stream :semaphore})
(def ^:private track-kinds #{:signal :cell})

(defn- admit-kinds!
  "Refuses the first operand whose kind is in `refused`, or, with `accepted`,
   not in it (`expected` names it): :org.replikativ.spindel.core/invalid
   with reason `op`."
  ([op kinds refused] (admit-kinds! op kinds refused nil :awaitable))
  ([op kinds refused accepted expected]
   (doseq [k kinds]
     (when (and k (or (contains? refused k) (and accepted (not (contains? accepted k)))))
       (throw (engine/invalid-ex op (str (name op) " expects " (name expected) ", got " (name k))
                                 {:expected expected :actual k}))))))

(defn ^:no-doc parallel
  "A computation of the vector of the values of `hs`; fail-fast on the first
   error (Z#61); re-runs when any of them changes."
  [& hs]
  (admit-kinds! :parallel (engine/preflight-operands! :parallel hs) group-refused)
  (let [hs (vec hs)]
    (spin (await-all hs))))

(defn- race*
  "`race` over `hs`, unchecked: its operands were checked by a public entry
   or made by the constructor (§5.0)."
  [hs]
  (task (await-any hs)))

(defn ^:no-doc race
  "An eager, one-shot task of the first completion of `hs`, including errors.
   Already-ready ties use input order. Shared tasks are observed, never
   cancelled as losers; computations lose this race's demand. Owned task
   children are cancelled when their owner finishes. For reactive
   selection, use `(spin (await-any hs))`."
  [& hs]
  (admit-kinds! :race (engine/preflight-operands! :race hs) group-refused)
  (race* (vec hs)))

(defn ^:no-doc timer
  "A computation that settles with `value` after `ms` (lazy: the timer arms
   when it is demanded). Inside a body, `core/sleep` suspends the body
   itself."
  ([ms] (timer ms nil))
  ([ms value] (spin (engine/sleep ms) value)))

(defn ^:no-doc timeout
  "A one-shot task of `h`'s value, or `fallback` after `ms`.
   A timeout withdraws demand from a computation; it does not cancel a
   shared task passed as `h`."
  [h ms fallback]
  (admit-kinds! :timeout (engine/preflight-operands! :timeout [h]) group-refused)
  ;; the timer is made before the race task, in the same world: inline, or
  ;; ahead of it in that world's item order (§5.0)
  (race* [h (timer ms fallback)]))

(defn ^:no-doc never
  "A deferred that is never delivered."
  []
  (engine/deferred))

(defn ^:no-doc demand!
  "Holds host demand on `h` until it settles or the demand is withdrawn, and
   calls `on-success`/`on-error` with its result (host callbacks; an
   exception in one is reported, never re-entered). Returns a fn that
   withdraws the demand. The demand is a host root until it settles or is
   withdrawn (R7); a task's ownership stays with its owner. Options are
   `:on-success` and `:on-error`; an unknown key is refused before the
   demand is held, a key given as nil is omitted."
  ([h] (demand! h {}))
  ([h opts]
   (let [{:keys [on-success on-error]} (engine/options :demand! #{:on-success :on-error} opts)
         report (fn [which t]
                  #?(:clj (binding [*out* *err*] (println "demand!" which "callback failed:" t))
                     :cljs (js/console.error "demand!" which "callback failed:" t)))]
     (engine/value-async h (fn [v err?]
                             (try (if err?
                                    (if on-error (on-error v) (report :on-error v))
                                    (when on-success (on-success v)))
                                  (catch #?(:clj Throwable :cljs :default) t
                                    (report (if err? :on-error :on-success) t))))))))

(defn ^:no-doc blocking
  "A computation of `(f)` run off the world, on `:pool` (an Executor) or the
   world's executor. The calling thread's dynamic bindings are conveyed (JVM);
   on JS a returned promise is awaited. Cancellation interrupts the worker. A
   pool that would run the work on the caller (CallerRunsPolicy) is refused;
   a pool that rejects the work fails the computation. It is a computation,
   retained by demand: a task that awaits it does not own it, so the task's
   join (C1c) does not wait for the work. In a task body use the `offload`
   effect (`(sp/offload f)`), which the task's run owns. The one option is
   `:pool` (JVM only; refused on CLJS with `:reason :pool`)."
  ([f] (blocking f nil))
  ([f opts]
   (engine/options :blocking #{:pool} #{:pool} opts)
   #?(:clj (when-let [p (:pool opts)]
             (when (and (instance? java.util.concurrent.ThreadPoolExecutor p)
                        (instance? java.util.concurrent.ThreadPoolExecutor$CallerRunsPolicy
                                   (.getRejectedExecutionHandler ^java.util.concurrent.ThreadPoolExecutor p)))
               (throw (engine/invalid-ex :pool "blocking: a CallerRunsPolicy pool would run on the world")))))
   (let [g #?(:clj (bound-fn* f) :cljs f)]
     (spin (engine/offload g opts)))))

;; ---------------------------------------------------------------------------
;; Rate operators (old semantics: compositions of a timer with the source).
;; `source` is a handle (awaited) or a plain value such as a tracked interval
;; (returned as is). Inside a computation that tracks a signal, the enclosing
;; computation re-runs on a change, which re-arms the timer: debounce.

(defn ^:no-doc debounce
  "A computation that waits `ms`, then delivers `source`'s value."
  [source ms]
  (admit-kinds! :debounce (engine/preflight-operands! :debounce [source]) await-refused)
  (if (engine/handle? source)
    (spin (engine/sleep ms) (await source))
    (spin (engine/sleep ms) source)))

(defn ^:no-doc throttle
  "A computation that waits 1000/`max-hz` ms, then delivers
   `(merge-fn nil value)`."
  [source max-hz merge-fn]
  (admit-kinds! :throttle (engine/preflight-operands! :throttle [source]) await-refused)
  (let [ms (/ 1000 max-hz)]
    (if (engine/handle? source)
      (spin (engine/sleep ms) (merge-fn nil (await source)))
      (spin (engine/sleep ms) (merge-fn nil source)))))

(defn ^:no-doc sample
  "A computation that waits `ms`, then delivers `source`'s current value."
  [source ms]
  (debounce source ms))

(defn ^:no-doc relieve
  "A computation of `source`'s latest value: a run whose value was overtaken
   while it waited delivers the newest one."
  [source]
  ;; Only the current run can publish. A replaced run's late delivery
  ;; is discarded by the engine before its await continuation can run.
  (admit-kinds! :relieve (engine/preflight-operands! :relieve [source]) await-refused)
  (if (engine/handle? source)
    (spin (await source))
    (spin source)))

(defn ^:no-doc accumulate
  "A computation tracking `signal` that folds every interval it reads into
   one accumulator with the associative `merge-fn` (e.g.
   iv/merge-intervals) and returns the accumulator. The accumulator starts
   at the computation's first read and is never reset. That read has no
   baseline, so with iv/merge-intervals the result has the signal's current
   value as `:new`, no old endpoint and unknown (nil) deltas for the
   computation's whole life: it does not carry deltas through rate
   control, and a consumer recomputes from `:new`."
  [signal merge-fn]
  (admit-kinds! :accumulate (engine/preflight-operands! :accumulate [signal]) #{} track-kinds :signal-or-cell)
  (let [acc (engine/atom nil)]
    (spin (let [cur (engine/track signal)]
            (swap! acc merge-fn cur)))))

;; ---------------------------------------------------------------------------
;; Errors as values (old attempt/absolve)

(defn ^:no-doc attempt
  "A computation that always succeeds with a zero-argument fn: it returns
   `h`'s value, or throws its error."
  [h]
  (admit-kinds! :attempt (engine/preflight-operands! :attempt [h]) await-refused)
  (spin (try (let [v (await h)] (fn [] v))
             (catch #?(:clj Throwable :cljs :default) t (fn [] (throw t))))))

(defn ^:no-doc absolve
  "Inverse of attempt: a computation of calling the fn `h` delivers."
  [h]
  (admit-kinds! :absolve (engine/preflight-operands! :absolve [h]) await-refused)
  (spin ((await h))))

;; ---------------------------------------------------------------------------
;; Signal updates (swap-await!)

(defn ^:no-doc swap-await!
  "A task that sets signal or cell `sig` to `(await (apply f current
   args))`, where `f` returns an awaitable, and returns the new value. It
   snapshots the value and version of `sig` in its own world (a wrong kind
   or a closed source fails it before `f` runs), awaits `f`, and writes only
   when the version is unchanged: a write landing meanwhile in its world
   reruns `f` against the new value. A refused write (the source closed
   during the await, its handle released, or its row outside the world's
   lineage) fails the task with its condition and does not rerun `f`. A
   seal does not refuse it: it is the task's own write, which continues
   after a seal, as `write!` from the task would. In a fork, each copy of the
   task compares against its own world's version."
  [sig f & args]
  (admit-kinds! :swap-await! (engine/preflight-operands! :swap-await! [sig]) #{} track-kinds :signal-or-cell)
  (task (loop []
          (let [[cur version] (engine/source-snapshot sig)
                new (await (apply f cur args))]
            (if (= :committed (engine/write-if-version! sig version new)) new (recur))))))
