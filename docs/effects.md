# Effects

Spindel's body macros transform effect sites so the engine can suspend a body and resume it later. Write these calls directly in a `spin`, `task`, or `aseq` body. Inside a regular callback, create a new body for effects or move the work into a lexical `loop`. Use `s/value` on the JVM or `s/value-async` from host code to request a result.

For a worked example of composing bodies and calling them from either host, see [Writing portable spins](portable-spins.md).

## Await

`(s/await h)` waits for a computation, task, deferred, or sequence position. A computation tracks the result it awaits and can re-run when that result changes. A task runs once. Use `(s/await-all handles)` for an input-ordered vector of results, or `(s/await-any handles)` for the first completion.

## Track

`(s/track signal)` reads a signal reactively and returns an [interval](incremental.md#intervals). Its new endpoint is the current value. Read it with `iv/get-new` or `:new`. Write a new value with `s/write!`.

```clojure
(require '[org.replikativ.spindel.core :as s]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [temperature (s/signal 21)
            fahrenheit (s/spin (+ 32 (/ (* 9 (iv/get-new (s/track temperature))) 5)))
            before (s/value fahrenheit)]
        (s/write! temperature 25)
        [before (s/value fahrenheit)]))
    (finally (s/release-world! w))))
;; => [349/5 77] (JVM)
```

## Async sequences

`(s/aseq [state initial] body...)` creates a pull sequence. At each step the body may use effects and returns either `[value next-state]` or nil to end. Awaiting a position returns `[value next-position]` or nil. Each position is realized once per world and shared by its readers. A nil element is valid when it appears inside the pair.

```clojure
(require '[org.replikativ.spindel.seq :as sq])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [xs (s/aseq [n 0]
                 (when (< n 3)
                   (s/sleep 1)
                   [n (inc n)]))]
        (s/value (sq/into [] xs))))
    (finally (s/release-world! w))))
;; => [0 1 2] (JVM)
```

The sequence namespace also provides `from-coll`, `amap`, `afilter`, `take`, `merge`, and `reduce`. A [push stream](pubsub.md) supplies positions with the same await interface.

## Synchronization

| Primitive | Producer or owner | Effect in a body |
| --- | --- | --- |
| Deferred | `(s/deferred)`, then `(s/deliver! d value)` once | `(s/await d)` |
| FIFO mailbox | `(s/mailbox)`, then `(s/post! m value)` | `(s/take! m)` consumes one message |
| Counting semaphore | `(s/semaphore n)`, then `(s/sem-release! sem)` to return a permit | `(s/acquire! sem)` obtains one permit |

## Host operations

Use `(s/sleep ms)` to park a body on a timer, `(s/offload f)` to run host work outside the world, and `(s/external start)` for a callback-driven operation. Use `(s/await-op op)` for a partial-cps operation that accepts success and error callbacks. See [Custom effects](custom-effects.md) for the external callback contract and [Savepoints](savepoints.md) for publishing a continuation.

## Compose a stream of readings

A sequence operator takes a position and returns another position. This makes a pull sequence and a push stream interchangeable as sources for a pipeline. Each stage pulls as needed. Use ordinary functions for pure transformations, or use `s/aseq` for a stage that needs to suspend.

```clojure
(require '[org.replikativ.spindel.core :as s]
         '[org.replikativ.spindel.seq :as sq])

(defn high-readings-in-celsius [position]
  (->> position
       (sq/afilter #(>= (:fahrenheit %) 68))
       (sq/amap #(assoc % :celsius (/ (* 5 (- (:fahrenheit %) 32)) 9)))
       (sq/take 2)))

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [source (s/stream)
            readings (sq/into [] (high-readings-in-celsius (s/position source)))]
        (doseq [f [50 68 77 86]]
          (s/append! source {:fahrenheit f}))
        (s/close! source)
        (s/value readings)))
    (finally (s/release-world! w))))
;; => [{:fahrenheit 68, :celsius 20} {:fahrenheit 77, :celsius 25}]
```

Swap in a fixture with `(sq/from-coll readings)` to run the same pipeline over a collection. Add `sq/reduce` to fold a finite sequence or `sq/into` to collect it. With an open stream, use `sq/take` when a consumer should finish after a known number of elements.

## Read a result from host code

A JVM command or test can block on `(s/value handle timeout-ms fallback)`. In a browser or Node.js, request a result with `s/value-async` and process it in the callback. The callback takes two arguments, `value` and `error?`. It may run immediately if the result is ready. When `error?` is true, the first argument is the error.

```clojure
(ns example.browser
  (:require [org.replikativ.spindel.core :as s]))

(defn read-status! [w report!]
  (let [status (binding [s/*world* w]
                 (s/task (s/sleep 10) :ready))]
    (s/value-async status
      (fn [value error?]
        (if error?
          (report! {:status :error :cause value})
          (report! {:status value}))))))
```

Pass in a world owned by the app or route. The returned function withdraws the callback's wait. If the route also owns the world, release the world when the route closes to cancel its tasks. For a repeatedly changing computation, use `s/observe!` to subscribe instead of requesting a single result.
