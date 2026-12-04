# Combinators

Require `org.replikativ.spindel.combinators` for helpers built from Spindel's computation, task, and time primitives.

## Concurrency and time

| Function | Behavior |
| --- | --- |
| `(parallel h1 h2 ...)` | Lazy, reactive computation of the values in input order. Fails on the first error. |
| `(race h1 h2 ...)` | Eager, one-shot task of the first completion, including errors. Already-ready ties follow input order. |
| `(timer ms value)` | Lazy computation that returns `value` after the delay. The value defaults to nil. |
| `(timeout h ms fallback)` | One-shot race between `h` and a timer that returns `fallback`. |
| `(never)` | Deferred that is never delivered. |

A race withdraws its demand from losing computations. A computation with another consumer can keep running. A task passed to a race keeps its original owner. For reactive selection, use `(s/spin (s/await-any handles))`; use `(s/sleep ms)` to suspend the current body.

```clojure
(require '[org.replikativ.spindel.core :as s]
         '[org.replikativ.spindel.combinators :as c])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      [(s/value (c/parallel (s/spin (+ 1 2)) (c/timer 5 :ready)))
       (s/value (c/timeout (c/never) 5 :timed-out))])
    (finally (s/release-world! w))))
;; => [[3 :ready] :timed-out] (JVM)
```

Use `demand!` to hold host demand until settlement or until the returned withdrawal function is invoked. Its options map accepts `:on-success` and `:on-error` callbacks.

## Rate control

These helpers return computations. Build the helper from a tracked value within an enclosing computation to re-arm it when that source changes.

- `(debounce source ms)` waits before yielding a plain value or awaiting a handle.
- `(sample source ms)` has the same delay-and-read behavior for one run.
- `(throttle source max-hz merge-fn)` waits `1000/max-hz` milliseconds and returns `(merge-fn nil value)` for that run.
- `(relieve source)` yields the latest value. A replaced run's late result is discarded.
- `(accumulate signal merge-fn)` folds tracked intervals into an accumulator for the computation's lifetime. With `iv/merge-intervals`, the initial read has no baseline, so the accumulated result carries the current endpoint and unknown deltas.

## Errors and blocking work

`(attempt h)` returns a computation of a zero-argument function. Calling that function returns the value of `h` or throws its error. `(absolve h)` returns a computation that calls the function delivered by `h`. Ordinary `try`, `catch`, and `finally` work in bodies.

`(blocking f opts)` wraps a host function in a lazy computation. On the JVM, `:pool` can select an executor. In JavaScript, the function may return a promise. For offloaded work that should belong to a task and participate in its join, use `(s/offload f)` in that task body.

For concurrency limits, create a semaphore with `s/semaphore`, acquire with `s/acquire!` in a body, and return permits with `s/sem-release!`.

See [Effects](effects.md) for dependency, stream, and synchronization primitives.
