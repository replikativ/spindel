# Effects

Spindel's body macros transform effect sites so the engine can suspend a body and resume it later. Write these calls directly in a `spin`, `task`, or `aseq` body. Inside a regular callback, create a new body for effects or move the work into a lexical `loop`. Use `sp/value` on the JVM or `sp/value-async` from host code to request a result.

For a worked example of composing bodies and calling them from either host, see [Writing portable spins](portable-spins.md).

## Await

`(sp/await h)` waits for a computation, task, deferred, or sequence position. A computation tracks the result it awaits and can re-run when that result changes. A task runs once. Use `(sp/await-all handles)` for an input-ordered vector of results, or `(sp/await-any handles)` for the first completion.

## Track

`(sp/track signal)` reads a signal reactively and returns an [interval](incremental.md#intervals). Its new endpoint is the current value. Read it with `iv/get-new` or `:new`. Write a new value with `sp/write!`.

```clojure
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [temperature (sp/signal 21)
            fahrenheit (sp/spin (+ 32 (/ (* 9 (iv/get-new (sp/track temperature))) 5)))
            before (sp/value fahrenheit)]
        (sp/write! temperature 25)
        [before (sp/value fahrenheit)]))
    (finally (sp/release-world! w))))
;; => [349/5 77] (JVM)
```

## Async sequences

`(sp/aseq [state initial] body...)` creates a pull sequence. At each step the body may use effects and returns either `[value next-state]` or nil to end. Awaiting a position returns `[value next-position]` or nil. Each position is realized once per world and shared by its readers. A nil element is valid when it appears inside the pair.

```clojure
(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [xs (sp/aseq [n 0]
                 (when (< n 3)
                   (sp/sleep 1)
                   [n (inc n)]))]
        (sp/value (sp/into [] xs))))
    (finally (sp/release-world! w))))
;; => [0 1 2] (JVM)
```

The facade also has the sequence functions under their Clojure names: `map`, `filter`, `keep`, `mapcat`, `take`, `drop`, `take-while`, `partition-all`, `dedupe`, `concat`, `merge`, `reductions`, `reduce` and `into`, plus `from-coll`. They accept a position or a plain Clojure collection, which they read lazily, and refuse a signal, task or other handle with a hint. A [push stream](pubsub.md) supplies positions with the same await interface. See [Sequences](api-reference.md#sequences) for transducers.

## Synchronization

| Primitive | Producer or owner | Effect in a body |
| --- | --- | --- |
| Deferred | `(sp/deferred)`, then `(sp/deliver! d value)` once | `(sp/await d)` |
| FIFO mailbox | `(sp/mailbox)`, then `(sp/post! m value)` | `(sp/take! m)` consumes one message |
| Counting semaphore | `(sp/semaphore n)`, then `(sp/release-permit! sem)` to return a permit | `(sp/acquire! sem)` obtains one permit |

## Host operations

Use `(sp/sleep ms)` to park a body on a timer, `(sp/offload f)` to run host work outside the world, and `(sp/external start)` for a callback-driven operation. Use `(sp/await-op op)` for a partial-cps operation that accepts success and error callbacks. See [Custom effects](custom-effects.md) for the external callback contract and [Savepoints](savepoints.md) for publishing a continuation.

## Compose a stream of readings

A sequence operator takes a position and returns another position. This makes a pull sequence and a push stream interchangeable as sources for a pipeline. Each stage pulls as needed. Use ordinary functions for pure transformations, or use `sp/aseq` for a stage that needs to suspend.

```clojure
(require '[org.replikativ.spindel.core :as sp])

(defn high-readings-in-celsius [position]
  (->> position
       (sp/filter #(>= (:fahrenheit %) 68))
       (sp/map #(assoc % :celsius (/ (* 5 (- (:fahrenheit %) 32)) 9)))
       (sp/take 2)))

(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [source (sp/stream)
            readings (sp/into [] (high-readings-in-celsius (sp/position source)))]
        (doseq [f [50 68 77 86]]
          (sp/append! source {:fahrenheit f}))
        (sp/close! source)
        (sp/value readings)))
    (finally (sp/release-world! w))))
;; => [{:fahrenheit 68, :celsius 20} {:fahrenheit 77, :celsius 25}]
```

Swap in a fixture with `(sp/from-coll readings)` to run the same pipeline over a collection. Add `sp/reduce` to fold a finite sequence or `sp/into` to collect it. With an open stream, use `sp/take` when a consumer should finish after a known number of elements.

## Read a result from host code

A JVM command or test can block on `(sp/value handle timeout-ms fallback)`. In a browser or Node.js, request a result with `sp/value-async` and process it in the callback. The callback takes two arguments, `value` and `error?`. It may run immediately if the result is ready. When `error?` is true, the first argument is the error.

```clojure
(ns example.browser
  (:require [org.replikativ.spindel.core :as sp]))

(defn read-status! [w report!]
  (let [status (sp/with-world w
                 (sp/task (sp/sleep 10) :ready))]
    (sp/value-async status
      (fn [value error?]
        (if error?
          (report! {:status :error :cause value})
          (report! {:status value}))))))
```

Pass in a world owned by the app or route. The returned function withdraws the callback's wait. If the route also owns the world, release the world when the route closes to cancel its tasks. For a repeatedly changing computation, use `sp/observe!` to subscribe instead of requesting a single result.
