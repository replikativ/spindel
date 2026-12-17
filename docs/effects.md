# Effects

A body (`spin`, `task` or `aseq`) is ordinary Clojure code that can stop and
wait without blocking a thread. The places where it can stop are its
*effects*: `await`, `track`, `sleep`, `take!` and a few more. The body macros
rewrite the code around each effect so the engine can suspend it there and
resume it later, possibly on another thread.

Write effects directly in the body. A function you pass to `map` or `filter`
is not part of the body, so an effect inside it cannot suspend anything: use
`loop`/`recur`, or give each item its own `spin` or `task`. Host code outside
any body asks for results with `@handle` (JVM), `value-async` or `observe!`.

For a worked example that runs on both hosts, see
[Writing portable spins](portable-spins.md).

## Set up

```clojure
(ns effects
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world!
                     spin task aseq await await-all await-any track sleep
                     signal value-async
                     deferred deliver! mailbox post! take! semaphore acquire! release-permit!
                     stream position append! close! from-coll]]))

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
  @(task [(await-any [slow fast])
          (await-all [slow fast])]))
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
[interval](incremental.md#intervals); `:new` is the current
value:

```clojure
(let [celsius    (signal 21)
      fahrenheit (spin (+ 32 (/ (* 9 (:new (track celsius))) 5)))
      before     @fahrenheit]
  (reset! celsius 25)
  [before @fahrenheit])
;; => [349/5 77]
```

In a task, `track` reads the current value once and subscribes to nothing.

## Async sequences

`(aseq [state initial] body…)` makes a pull sequence. Each step may use
effects and returns `[value next-state]`, or nil to end:

```clojure
@(sp/into [] (aseq [n 0]
               (when (< n 3)
                 (sleep 1)
                 [n (inc n)])))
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
  @result)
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
| mailbox (FIFO) | `(sp/put! m v)` in a task, or `(post! m v)` for one attempt | `(take! m)` takes one message |
| semaphore | `(semaphore n)`; `(release-permit! s)` returns a permit | `(acquire! s)` takes a permit |

```clojure
(let [ready (deferred)
      inbox (mailbox {:capacity 2})
      consumer (task [(await ready) (take! inbox) (take! inbox)])]
  (post! inbox :first)
  (post! inbox :second)
  (deliver! ready :go)
  @consumer)
;; => [:go :first :second]
```

The receiver waits for `ready`, so both posts need space in the buffer.
With a default mailbox, each post would be refused. A deferred can be
awaited by any number of bodies. Each mailbox message goes to one taker.

Use `(sp/put! m v)` in a task to wait for room in a bounded mailbox.
`sp/select!` chooses one take or put atomically. A direct `append!` in a
task can likewise wait for stream capacity. See [Backpressure](backpressure.md)
for host writes, receipts and examples.

## Bound work at ingress

`org.replikativ.spindel.work` admits jobs into a pool of owned tasks. An
accepted job counts against `:max-outstanding` until it joins or is
discarded before starting. `:concurrency` limits running jobs. `:max-bytes` with a `:size-of`
function optionally bounds the total estimated size of queued and running
jobs. The processor belongs to its creating scope and world.

Choose how to handle arrivals while a job runs.

| Goal | Options for `work/start!` | When another job arrives |
| --- | --- | --- |
| Process in order | `{:max-outstanding 8}` | Queue up to the limit, then return `:full`. |
| Limit parallelism | `{:concurrency 2 :max-outstanding 8}` | Start in FIFO order. Completion order can differ. |
| Skip while busy | `{:max-outstanding 1}` | Return `:full`. The caller can drop the value. |
| Refresh a result | `{:policy :latest :max-outstanding 2}` | Keep only the newest pending job and request cancellation of the running one. |

The default policy is `:fifo`. Use `:latest` with concurrency one and
at least two slots. Even with a larger limit, only one job can wait.
An offer that fits after subtracting the pending job's bytes replaces it
atomically and increments `:discarded`. A refusal leaves both jobs alone.
The running job retains its slot and byte charge until it physically
joins. Cancellation is cooperative, so a slow cleanup delays the next
start. Use this for replaceable results such as a search preview. Writes
that must all finish belong in FIFO order.

On an inline world, waking the dispatcher can run work on the caller's
thread. For a socket callback that should return without running jobs, create
the processor in a world with `(sp/world {:inline? false})`.

With a world selected, this JVM example offloads jobs to the world's executor:

```clojure
(require '[org.replikativ.spindel.work :as work])

(let [p (work/start! {:concurrency 2 :max-outstanding 8}
                     (fn [job] (sp/task (sp/offload #(inc job)))))]
  (work/offer! p 41)
  (work/close! p)
  @(work/completion p)
  (select-keys (work/snapshot p) [:phase :completed :failed]))
;; => {:phase :closed, :completed 1, :failed 0}
```

On `:full` the producer still owns the job. A producer that can pause can
wait with `(sp/await-op (work/writable-op p))` in a body, then try `offer!`
again on `:ready`. Pass a byte weight to `writable-op` for a byte-capped
processor. Another producer may claim the available slot first. `:too-large`
means an item exceeds the configured byte cap by itself. Use `snapshot` to
inspect queue depth, running jobs, charged bytes, and the age of the oldest
queued job. A failed job counts as `:failed`, and the dispatcher continues
processing. `cancel!` discards
queued jobs and requests cancellation of running jobs. Use `on-joined` or
`await-joined` when you need to wait for physical cleanup after cancellation.
Join callbacks update the controller's counters. A JVM `await-joined` can
return before those updates are visible in `snapshot`.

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

On the JVM, `@h` blocks just like `(value h)`. For a timeout use
`(sp/value h timeout-ms fallback)`.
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
