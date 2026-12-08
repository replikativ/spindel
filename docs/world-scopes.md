# World scopes and search

Every task has an owner. A task started from host code or from another task
is cancelled when its owner finishes; a task started from a spin belongs to
that computation and is cancelled when a later run of it no longer starts it.
That is what keeps background work from leaking: a task cannot outlive its
owner unless you hand it to a longer-lived scope (`sp/detach!`).

## Set up

```clojure
(ns world-scopes
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! fork!
                     task sleep value with-scope
                     assoc-in-world! update-in-world! get-in-world]]))

(def root (world))
(set-default-world! root)
```

## Scopes

A world has a root scope; tasks created from host code belong to it. A task
created in a body belongs to the body's active scope, and `with-scope` opens
a new one lexically. Leaving the scope, by returning, throwing or being
cancelled, cancels every task it still owns:

```clojure
(let [started (promise)
      outer   (task (with-scope
                      (deliver started (task (sleep 10000) :late))
                      :done))]
  [(value outer)
   (try (value @started)
        (catch Exception e (:type (ex-data e))))])
;; => [:done :org.replikativ.spindel.core/cancelled]
```

A handle can still be shared with other readers; only its lifetime is tied to
the owner.

## Owned child worlds

Worlds have owners too. A host `(fork! parent)` belongs to the parent's root
scope; `{:owner w}` names another world of the same family. In a task body,
the `(sp/fork)` effect belongs to the active scope and continues with
`[:parent child-world]` in the parent and `[:child nil]` in the child.
Savepoint sessions own the worlds they create.

`release-world!` starts releasing a world you own. When you need to know that
shutdown has physically finished, an ancestor can request
`(sp/close-world! origin child)` and watch it with `sp/observe-close!`; in a
body, `sp/await-finalization` waits for it. See [Forking](forking.md) and
[Savepoints](savepoints.md).

## Bounded search

A search scores candidates in child worlds and releases each one after
scoring it. Here two candidate updates of the same state are scored
independently; the root stays untouched:

```clojure
(assoc-in-world! root [:score] 10)

(let [scores (mapv (fn [delta]
                     (let [child (fork! root)]
                       (try
                         (update-in-world! child [:score] + delta)
                         (get-in-world child [:score])
                         (finally (release-world! child)))))
                   [-2 3])]
  [scores (get-in-world root [:score])])
;; => [[8 13] 10]
```

Isolation covers the data the world manages; a mutable host object captured
by a body is shared. A search that keeps several candidate worlds should keep
their ownership with the driver and release them when it prunes or finishes.
[Foerster](https://github.com/replikativ/foerster) uses the same branching
for probabilistic inference, through [savepoints](savepoints.md).

For interpreted programs, pair each child world with a forked SCI interpreter
and a resolver that picks the interpreter for that world; see
[SCI integration](sci-integration.md#interpreter-selection-across-worlds).

```clojure
(release-world! root)
(set-default-world! nil)
```
