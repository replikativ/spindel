# Porting from 0.1

0.2 replaces the execution-context runtime of 0.1.x with worlds and handles.
Most programs keep their shape: signals, spins, `track` and `await` work as
before. What changes is how you set up the runtime, how you read results, and
how you let go of work. This guide walks through the changes a typical 0.1
application meets, each with the 0.1 code and its 0.2 form. The
[changelog](../CHANGELOG.md#upgrading-from-01x) has the complete mapping of
names, including what has no 0.2 equivalent.

The 0.1 snippets are marked `0.1` and use the 0.1 namespaces. Everything else
runs on 0.2; evaluate the blocks in order.

## Set up

```clojure
(ns porting
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! with-world
                     signal write! spin task track await value release!]]
            [org.replikativ.spindel.incremental.interval :as iv]))
```

## The context becomes a world

In 0.1 you created an execution context and bound it around your code:

```clojure
;; no-check: 0.1
(def rt (ctx/create-execution-context))
(binding [ec/*execution-context* rt]
  (def counter (signal 0)))
;; or (s/with-context rt ...)
```

In 0.2 you create a world. A program with one world makes it the default, so
nothing needs a binding:

```clojure
(def w (world))
(set-default-world! w)

(def counter (signal 3))
(def doubled (spin (* 2 (iv/get-new (track counter)))))
(value doubled)
;; => 6
```

With several worlds, `(with-world w2 ...)` selects one for the code inside it,
as `with-context` did. A handle remembers its world, so you call
`(write! counter 4)` without a binding wherever the handle goes. When a world
is no longer needed, `(release-world! w)` replaces `close-context!` and
`stop-context!`.

## Reading a result

0.1 read a spin with `deref`, and a read right after a write needed a barrier
so the background drain had caught up:

```clojure
;; no-check: 0.1
(swap! counter inc)
(simple/await-drain-complete! rt :timeout-ms 5000)
(deref doubled 5000 ::timeout)
```

In 0.2 `value` demands the result and waits for it. There is no background
drain to wait for: a read after a write sees the write.

```clojure
(write! counter 5)
(value doubled)
;; => 10
```

`value` takes the same timeout and default as `deref`:
`(value h 5000 ::timeout)`. On the JVM `@h` still works outside bodies; on
ClojureScript use `sp/value-async` or `sp/observe!`. Inside a body, read with
`await` (a spin or task) or `track` (a signal), as in 0.1.

## Spawning work

`spawn!` ran a spin once and forgot it. In 0.2 eager one-shot work is a
`task`. A task started at top level belongs to the world; one started inside
another task belongs to that task and is cancelled with it.

```clojure
;; no-check: 0.1
(spawn! (spin (send-report!)))
```

```clojure
(def report (task (str "report for " (await doubled))))
(value report)
;; => "report for 10"
```

A spin is still the cached, reactive computation. Use a task for side effects
and for loops that run once; use a spin for a value that should follow its
inputs.

## Letting go of a computation

0.1 freed a spin you no longer needed with `spin-core/cleanup-spin!`. In 0.2
you `release!` its handle. In a default world, dropping the last reference is
not enough for a computation, task, deferred or mailbox: only `release!` of
every handle to it lets the engine reclaim it (see
[Guarantees](guarantees.md)).

```clojure
(def tripled (spin (* 3 (iv/get-new (track counter)))))
(value tripled)
;; => 15
```

```clojure
(release! tripled)
(try (value tripled) (catch Exception e (:type (ex-data e))))
;; => :org.replikativ.spindel.core/released
```

A typical case is replacing a formula: create the new computation, store its
handle, and release the old one.

## Signals by name

0.1 interned signals by id, so `(->SignalRef "val:A1" v)` returned the same
signal for the same name, together with its old value. 0.2 has no interning:
`signal` always creates a new source and returns its handle. Keep the
handles in your own map, keyed by whatever name you used as the id:

```clojure
(def cells (atom {}))

(defn set-cell! [addr v]
  (if-let [h (get @cells addr)]
    (write! h v)
    (swap! cells assoc addr (signal v))))

(set-cell! "A1" 1)
(set-cell! "A1" 2)
(value (spin (iv/get-new (track (get @cells "A1")))))
;; => 2
```

## Context metadata

0.1 contexts carried a metadata map (`:metadata` at creation, `get-metadata`
from code running in the context). In 0.2 each world has an application state
map for this: `get-in-world`, `assoc-in-world!`, `update-in-world!`,
`swap-world!` and `world-state`. It can hold host values such as atoms, but
not handles (store `(sp/world-ref h)` instead). A fork starts with a copy of
its parent's map.

```clojure
;; no-check: 0.1
(ctx/create-execution-context {:metadata {:registry registry}})
(-> (ec/current-execution-context) ctx/get-metadata :registry)
```

```clojure
(sp/assoc-in-world! w [:registry] (atom {:x 41}))
(value (spin (inc (:x @(sp/get-in-world w [:registry])))))
;; => 42
```

Reading the state map does not subscribe. If a change should make
computations run again, keep that value in a signal.

## Awaiting the same computation twice

0.1 could fail when one body awaited the same spin twice in a run, and code
worked around it with a fresh constant spin for the second read. 0.2 needs no
workaround:

```clojure
(value (spin (+ (await doubled) (await doubled))))
;; => 20
```

## Forks

`fork-context` becomes `fork!`. A fork is a world of its own: address a
handle's copy in it with `in-world`, and release the fork when you are done.

```clojure
;; no-check: 0.1
(def f (s/fork-context rt))
(s/with-context f (swap! counter inc) @doubled)
```

```clojure
(def child (sp/fork! w))
(write! (sp/in-world child counter) 7)
[(value doubled) (value (sp/in-world child doubled))]
;; => [10 14]
```

```clojure
(release-world! child)
```

A fork created with `{:mergeable? true}` can hand its signal writes back to
the parent with `sp/merge!`; see [Forking](forking.md). Snapshots, restore
and serialization of a context have no 0.2 equivalent.

## Sequences

`gen-aseq` with `yield` becomes `aseq`, which takes the generator's state as a
value: the body receives the state and returns `[element next-state]`, or nil
at the end. The body may await.

```clojure
;; no-check: 0.1
(gen-aseq (loop [i 0] (when (< i 3) (yield i) (recur (inc i)))))
```

```clojure
(value (sp/into [] (sp/aseq [i 0] (when (< i 3) [i (inc i)]))))
;; => [0 1 2]
```

A position in a sequence is a value that any number of readers can share, so
`mult` and `tap` are not needed. Push streams are `sp/stream`, `sp/append!`
and `sp/close!`, and `sp/pub` routes by topic. [Effects](effects.md) and
[Pub/sub](pubsub.md) show both.

## Formulas and scripts in SCI

Code that compiled user formulas into spins through SCI uses
`org.replikativ.spindel.sci`: `install!` gives an SCI context the body
macros and effects, and `eval-string` runs a script in a world. A
non-terminating formula can be bounded with the slice budget
(`:slice-budget-ms` with SCI's `:interrupt-fn`), so it fails instead of
holding the world. See [SCI integration](sci-integration.md).

## What has no equivalent

Some 0.1 features are not in 0.2: context snapshots and serialization,
simulation contexts with virtual time, `debounce`, `throttle`, `sample`,
`relieve`, supervisors and the work functions, `distributed.*`,
`search.mcts` and the DOM router. The
[changelog](../CHANGELOG.md#upgrading-from-01x) lists them with the closest
replacement where there is one.

```clojure
(release-world! w)
(set-default-world! nil)
```
