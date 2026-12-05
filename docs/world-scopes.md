# World scopes and search

A world has a root scope. Tasks created by the host belong to that root. Tasks created in a body belong to its active scope, and `sp/with-scope` creates an explicit lexical scope. Normal return, exceptions, and cancellation all close the scope and cancel its tasks. A handle can be shared with other consumers while its lifetime remains tied to its owner.

## Owned child worlds

A host `(sp/fork! parent)` belongs to the parent's root scope. A task-body `(sp/fork)` belongs to its active scope and continues with `[:parent child-world]` in the parent and `[:child nil]` in the child. Host forks can set `{:owner owner-world}` to select a different owner in the same world family. Savepoint sessions use the session root's ownership for worlds they instantiate.

Use `sp/release-world!` to begin releasing a world you own. When physical completion matters, an ancestor owner can request `(sp/close-world! origin child)` and observe the result with `sp/observe-close!`. In a body, use `sp/await-finalization` on the cleanup operation. See [Forking](forking.md) and [Savepoints](savepoints.md).

## Bounded search

A host can score candidate states in independent child worlds and release each after evaluation. This example evaluates two independent updates to the same world-state map.

```clojure
(require '[org.replikativ.spindel.core :as sp])

(let [root (sp/world)]
  (try
    (sp/assoc-in-world! root [:score] 10)
    (let [scores (mapv (fn [delta]
                         (let [child (sp/fork! root)]
                           (try
                             (sp/update-in-world! child [:score] + delta)
                             (sp/get-in-world child [:score])
                             (finally (sp/release-world! child)))))
                       [-2 3])]
      [scores (sp/get-in-world root [:score])])
    (finally (sp/release-world! root))))
;; => [[8 13] 10] (JVM)
```

Use world-managed immutable data to isolate hypothetical changes. Captured mutable host objects are shared. If a search stores multiple candidate worlds, keep ownership with the driver and release candidates when it prunes or finishes. [Foerster](https://github.com/replikativ/foerster) uses world branching for probabilistic inference.

For interpreted programs, the host can pair each child world with a forked SCI interpreter and supply a resolver that picks the interpreter for that world. See [SCI integration](sci-integration.md#interpreter-selection-across-worlds).
