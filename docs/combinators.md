# Combinators

Combinators build the common shapes of concurrent work from tasks,
computations and timers: run things side by side, take the first result,
give up after a deadline, turn an error into a value. They are in
`org.replikativ.spindel.core` with the rest of the API.

## Set up

```clojure
(ns combinators
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world!
                     spin task await sleep value signal write!
                     parallel race timer timeout never attempt absolve
                     swap-await! semaphore acquire! release-permit!]]))

(def w (world))
(set-default-world! w)
```

## Side by side, first one wins, deadlines

| Function | Result |
|---|---|
| `(parallel h1 h2 …)` | a computation of all values, in input order; fails on the first error |
| `(race h1 h2 …)` | a task with the first completion, an error included; ready ties go by input order |
| `(timer ms v)` | a computation that returns `v` (default nil) after `ms` |
| `(timeout h ms fallback)` | a race between `h` and a timer that returns `fallback` |
| `(never)` | a deferred that is never delivered |

```clojure
[(value (parallel (spin (+ 1 2)) (timer 5 :ready)))
 (value (race (task (sleep 50) :slow) (task (sleep 5) :fast)))
 (value (timeout (never) 5 :timed-out))]
;; => [[3 :ready] :fast :timed-out]
```

`parallel` is a computation, so it is reactive: if one of its inputs changes,
it produces new values. `race` and `timeout` are one-shot tasks. A race stops
asking the losers for their results; a loser that someone else still wants
keeps running, and a task passed to a race keeps its owner. Create the race
inside the task or scope whose cancellation should cancel it.

To pick reactively among computations, use `(spin (await-any hs))`. To wait
inside a body, use `(sleep ms)`.

## Errors as values

`(attempt h)` turns a result into a function that returns it or throws its
error, so a failure can travel as a value. `(absolve h)` turns it back:

```clojure
(let [failing (task (throw (ex-info "boom" {})))
      safe    (attempt failing)
      f       (value safe)]
  [(try (f) (catch Exception e (ex-message e)))
   (try (value (absolve safe)) (catch Exception e (ex-message e)))])
;; => ["boom" "boom"]
```

Ordinary `try`, `catch` and `finally` work in bodies too.

## Limiting concurrency

A semaphore caps how many bodies do something at once. Acquire a permit in a
body and give it back in `finally`:

```clojure
(let [permits (semaphore 2)
      running (atom 0)
      peak    (atom 0)
      job     (fn [i]
                (task (acquire! permits)
                      (try
                        (swap! peak max (swap! running inc))
                        (sleep 10)
                        (swap! running dec)
                        i
                        (finally (release-permit! permits)))))]
  [(value (task (await (apply parallel (mapv job (range 6))))))
   @peak])
;; => [[0 1 2 3 4 5] 2]
```

## Updating a signal with asynchronous work

`(swap-await! s f & args)` is `swap!` for an update that has to wait for
something: `f` returns a task or computation, and the signal gets its result.
If the signal was written while `f` ran, `f` runs again against the new
value, so no write is lost:

```clojure
(let [total (signal 10)]
  [(value (swap-await! total (fn [v] (task (sleep 5) (* v 2)))))
   @total])
;; => [20 20]
```

## Holding demand, accumulating, blocking work

- `(sp/demand! h {:on-success f :on-error g})` keeps `h` wanted until it
  settles and calls one of the callbacks; it returns a function that
  withdraws the demand. Useful to start a computation from host code without
  blocking.
- `(sp/accumulate s merge-fn)` is a computation that folds every
  [interval](incremental.md#intervals) it reads from `s` into one
  accumulator, for example with `iv/merge-intervals`. Its first read has no
  baseline, so with `iv/merge-intervals` the result has the current value as
  `:new` but no old endpoint and unknown deltas for its whole life: a
  consumer recomputes from `:new`.
- `(sp/blocking f {:pool executor})` runs a blocking host function off the
  world as a computation. In a task body, prefer the `offload` effect,
  `(sp/offload f)`: the task then owns the work and waits for it when it
  finishes.

```clojure
(release-world! w)
(set-default-world! nil)
```

See [Effects](effects.md) for `await`, `track`, streams and the hand-off
primitives.
