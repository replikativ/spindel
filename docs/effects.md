# Effects

A body (`spin`, `task` or `aseq`) is ordinary Clojure code that can stop and
wait without blocking a thread. The places where it can stop are its
*effects*: `await`, `track`, `sleep`, `take!` and a few more. The body macros
rewrite the code around each effect so the engine can suspend it there and
resume it later, possibly on another thread.

Write effects directly in the body. A function you pass to `map` or `filter`
is not part of the body, so an effect inside it cannot suspend anything: use
`loop`/`recur`, or give each item its own `spin` or `task`. Host code outside
any body asks for results with `value` (JVM), `value-async` or `observe!`.

For a worked example that runs on both hosts, see
[Writing portable spins](portable-spins.md).

## Set up

```clojure
(ns effects
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world!
                     spin task aseq await await-all await-any track sleep
                     signal write! value value-async
                     deferred deliver! mailbox post! take! semaphore acquire! release-permit!
                     stream position append! close! from-coll]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def w (world))
(set-default-world! w)
```

## Await

`(await h)` waits for a computation, a task, a deferred or a stream position.
`(await-all hs)` waits for all of them and returns their results in input
order; `(await-any hs)` returns the first to complete. Both are effects
themselves, like `await`:

```clojure
(let [slow (task (sleep 30) :slow)
      fast (task (sleep 5) :fast)]
  (value (task [(await-any [slow fast])
                (await-all [slow fast])])))
;; => [:fast [:slow :fast]]
```

When several are already complete, `await-any` takes the first in input
order.

What `await` means depends on where it runs. A task runs once, so its
`await` is a one-shot wait. A spin is reactive, so when it awaits a
computation whose result can change, it depends on it and runs again when
that result changes.

## Track

`(track s)` reads a signal and makes the spin depend on it. It returns an
[interval](incremental.md#intervals); `iv/get-new` (or `:new`) is the current
value:

```clojure
(let [celsius    (signal 21)
      fahrenheit (spin (+ 32 (/ (* 9 (iv/get-new (track celsius))) 5)))
      before     (value fahrenheit)]
  (write! celsius 25)
  [before (value fahrenheit)])
;; => [349/5 77]
```

In a task, `track` reads the current value once and subscribes to nothing.

## Async sequences

`(aseq [state initial] body…)` makes a pull sequence. Each step may use
effects and returns `[value next-state]`, or nil to end:

```clojure
(value (sp/into [] (aseq [n 0]
                     (when (< n 3)
                       (sleep 1)
                       [n (inc n)]))))
;; => [0 1 2]
```

Reading a position gives `[value next-position]`, or nil at the end. Each
position is realized once per world and shared by all its readers. A nil
element is fine inside the pair.

The sequence functions have their Clojure names: `map`, `filter`, `keep`,
`mapcat`, `take`, `drop`, `take-while`, `partition-all`, `dedupe`, `concat`,
`merge`, `reductions`, `reduce`, `into`, plus `from-coll`. They clash with
`clojure.core`, so call them through the `sp` alias. They take a position or a
plain collection, which they read lazily. A [push stream](pubsub.md) supplies
positions the same way. Any other handle (a signal, a task, a computation) is
refused with a hint. Without the source argument, `map`, `filter`, `keep`,
`mapcat`, `take`, `drop`, `take-while`, `partition-all` and `dedupe` return
transducers; see [Sequences](api-reference.md#sequences).

## A pipeline over a stream

A sequence function takes a position and returns a position, so a pipeline
works the same over a push stream, a pull sequence or a collection:

```clojure
(defn high-readings-in-celsius [readings]
  (->> readings
       (sp/filter #(>= (:fahrenheit %) 68))
       (sp/map #(assoc % :celsius (/ (* 5 (- (:fahrenheit %) 32)) 9)))
       (sp/take 2)))

(let [source (stream)
      result (sp/into [] (high-readings-in-celsius (position source)))]
  (doseq [f [50 68 77 86]]
    (append! source {:fahrenheit f}))
  (close! source)
  (value result))
;; => [{:fahrenheit 68, :celsius 20} {:fahrenheit 77, :celsius 25}]
```

Each stage pulls only what the next one needs. To test the same pipeline on
fixed data, pass a collection or `(from-coll readings)`. On an open stream,
`sp/take` lets a consumer finish after a known number of elements.

## Hand-offs between bodies

Three sources let bodies hand values to each other:

| Primitive | Producer side | In a body |
|---|---|---|
| deferred | `(deferred)`, then `(deliver! d v)` once | `(await d)` |
| mailbox (FIFO) | `(mailbox)`, then `(post! m v)` | `(take! m)` takes one message |
| semaphore | `(semaphore n)`; `(release-permit! s)` returns a permit | `(acquire! s)` takes a permit |

```clojure
(let [ready (deferred)
      inbox (mailbox)
      consumer (task [(await ready) (take! inbox) (take! inbox)])]
  (post! inbox :first)
  (post! inbox :second)
  (deliver! ready :go)
  (value consumer))
;; => [:go :first :second]
```

A deferred can be awaited by any number of bodies; each mailbox message goes
to exactly one taker.

## Work outside the world

`(sleep ms)` parks a body on a timer. `(sp/offload f)` runs a plain function
outside the world, on the world's executor, and parks the body until it
returns, which is how blocking IO belongs in a body. On the JVM pass
`{:pool executor}` to choose the threads; on ClojureScript there is no other
thread, and a returned promise is awaited. `(sp/external start)` wraps a callback-driven operation,
and `(sp/await-op op)` one that takes success and error callbacks. See
[Custom effects](custom-effects.md) for the callback contract and
[Savepoints](savepoints.md) for publishing the rest of a body.

## Read a result from host code

On the JVM, `value` blocks: `(value h)`, or `(value h timeout-ms fallback)`.
In a browser or Node, ask with `value-async`. Its callback takes the value and
an error flag; it may run at once if the result is ready:

```clojure
;; no-check: ClojureScript
(defn read-status! [report!]
  (let [status (task (sleep 10) :ready)]
    (value-async status
                 (fn [v error?]
                   (report! (if error? {:status :error :cause v} {:status v}))))))
```

The returned function withdraws the request. To follow a result that keeps
changing, use `observe!`.

```clojure
(release-world! w)
(set-default-world! nil)
```
