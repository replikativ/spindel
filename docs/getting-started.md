# Getting started

You'll create a counter, watch a computation follow it, and then fork the
world to change the counter in two branches independently. For one example
that runs unchanged on the JVM and Node, see
[Writing portable spins](portable-spins.md).

Start a JVM REPL with `clojure -M` from a checkout of Spindel and evaluate
the examples in order.

## Set up

```clojure
(ns getting-started
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! fork! in-world
                     signal spin track value observe!]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def parent (world))
(set-default-world! parent)
```

A world holds signals, computations and tasks. Your program has one, so make
it the default: everything you create at top level lands in it. `await` is
Spindel's, so the namespace leaves out `clojure.core/await`.

## A signal and a spin

A signal holds an input. A spin computes a value from inputs and caches it:

```clojure
(def counter (signal 3))
(def doubled (spin (* 2 (iv/get-new (track counter)))))

(value doubled)
;; => 6
```

`track` reads the signal and records that `doubled` depends on it. It
returns an interval: the old and the new value, plus the edits between them
when they are known. `iv/get-new` takes the new value. `value` asks for the
result and waits for it (on the JVM; ClojureScript is below).

The handles `counter` and `doubled` remember their world, so you can use them
anywhere afterwards.

## Keep the result under observation

`value` asks once. `observe!` keeps asking: the spin stays live, and the
callback receives each new result.

```clojure
(let [results (atom [])
      both    (promise)
      stop!   (observe! doubled
                        (fn [v error?]
                          (let [rs (swap! results conj (if error? [:error v] v))]
                            (when (= 2 (count rs)) (deliver both rs)))))]
  (try
    (reset! counter 4)
    (deref both 5000 :timeout)
    (finally (stop!))))
;; => [6 8]
```

The first callback gets the current result. The write invalidates the cached
result; because the observation keeps the spin in demand, it recomputes and
the callback receives `8`. When writes come faster than delivery, an
observer gets the newest result rather than every intermediate one.

Use `reset!` on a signal to set its value, or `swap!` to update it from its
current value. `reset!` returns the supplied value, even when the write is
queued. Use `sp/write!` when you need the [command status](api-reference.md#computation-and-synchronization).

`stop!` ends the observation. The `doubled` handle stays valid, and the next
`value` asks again.

## Fork the world

A fork is a copy of the world that continues on its own. `in-world` gives you
the child's copy of a handle:

```clojure
(let [child (fork! parent)]
  (try
    (let [child-counter (in-world child counter)
          child-doubled (in-world child doubled)]
      (reset! counter 5)
      (let [at-fork (value child-doubled)]
        (reset! child-counter 7)
        [(value doubled) at-fork (value child-doubled)]))
    (finally (release-world! child))))
;; => [10 8 14]
```

The child starts from the counter's value at the fork, `4`. Its first read of
`child-doubled` sees that value even though the parent has already written
`5`. Writing `7` in the child changes only the child's result. Releasing the
child ends everything it still runs.

When you are done, release the parent too:

```clojure
(release-world! parent)
(set-default-world! nil)
```

`on-complete` tells you when a world's shutdown and cleanup have finished.

## In ClojureScript

ClojureScript has no blocking `value`. Ask for a result with `value-async`.
Its callback takes the value and an error flag, like `observe!`'s:

```clojure
(ns counter-demo
  (:require [org.replikativ.spindel.core
             :refer [world set-default-world! release-world!
                     signal spin track value-async]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def w (world))
(set-default-world! w)

(let [counter (signal 3)
      doubled (spin (* 2 (iv/get-new (track counter))))]
  (value-async doubled
               (fn [v error?]
                 (if error? (js/console.error v) (println v))
                 (release-world! w))))
;; prints 6
```

The function `value-async` returns withdraws the request. For continuing
updates, `observe!` works the same way on both hosts.

## Where to go next

- [Concepts](concepts.md) follows the counter through the dependency graph.
- [Effects](effects.md) introduces tasks, `await` and streams.
- [Forking](forking.md) covers fork ownership, merging and savepoints.
- [API reference](api-reference.md) lists every operation.
