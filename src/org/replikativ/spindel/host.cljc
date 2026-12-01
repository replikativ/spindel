(ns org.replikativ.spindel.host
  "Host services for embedders: the executor the runtime uses, deferred
   execution, weak references and one-shot timers, on the JVM and in JS.
   The engine's own queues, locks and scheduling machinery are internal
   (`impl.host`)."
  (:require [org.replikativ.spindel.impl.host :as impl]))

(defn executor
  "The default executor: a virtual-thread-per-task executor (JVM), nil (JS,
   where work runs as macrotasks)."
  []
  (impl/executor))

(defn execute!
  "Runs `f` later: on the executor `ex` (JVM), as a macrotask (JS). Returns
   nil."
  [ex f]
  (impl/execute! ex f))

(defn weak
  "A weak reference to `x` (JS: nil where the host has no WeakRef)."
  [x]
  (impl/weak x))

(defn deref-weak
  "The referent of a `weak` reference, or nil once it was collected (or for
   a nil reference)."
  [r]
  (impl/deref-weak r))

(defn schedule!
  "Runs `f` after `ms` milliseconds; returns a token for `unschedule!`. JVM:
   the callback and `unschedule!` race for one claim, so exactly one of them
   wins."
  [ms f]
  (impl/schedule! ms f))

(defn unschedule!
  "True when the timer will not fire: `f` has not started and never will."
  [t]
  (impl/unschedule! t))
