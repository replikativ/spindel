# Forking worlds

Suppose the counter from [Getting started](getting-started.md) is at three. You want to try five and see the doubled result, while someone else keeps editing the original. A fork gives the experiment a starting point and an owner who can discard it. You can run each example below in a JVM REPL.

## Read and write a fork

```clojure
(require '[org.replikativ.spindel.core :as sp :refer [spin track]]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [parent (sp/world)]
  (try
    (sp/with-world parent
      (let [counter (sp/signal 3)
            doubled (spin (* 2 (iv/get-new (track counter))))
            child (sp/fork! parent)]
        (try
          (let [child-counter (sp/in-world child counter)
                child-doubled (sp/in-world child doubled)]
            (sp/write! counter 4)
            (let [inherited (sp/value child-doubled)]
              (sp/write! child-counter 5)
              [(sp/value doubled) inherited (sp/value child-doubled)]))
          (finally (sp/release-world! child)))))
    (finally (sp/release-world! parent))))
;; => [8 6 10]
```

Read the result from left to right. The parent sees four, so its spin returns eight. The child first demands the spin **after** that edit. Its counter still reads three, so it gets six. Setting the child's counter to five produces ten there. The parent stays at four.

## What does a fork share?

| At the moment of the fork | Later in the child |
|---|---|
| The parent's committed engine rows and their values | The child can read the inherited values. Its first write makes a private change. A row created later in the parent is outside the child's cut. |
| A signal or spin that already exists | From host code, use `(sp/in-world child handle)` to address the inherited row. A host subscription continues to observe the world where you registered it. |
| Fork-safe atoms and the application state map | Each world can update its own values. A mutable Java or JS object inside a value can still be shared by ordinary reference. See [Atoms](atoms.md). |
| Work owned by the parent | Fork-local tasks retire in the child. A fork with live work has admission, cancellation, and completion rules of its own. See the [fork contract](engine-spec.md#81-forks). |

A fork can share storage while preserving old values. When a parent write would overwrite a value that a child can still read, the MVCC representation keeps the version needed at the child's cut. If application data needs to refer to a signal in whichever world reads it, store a `world-ref` and call `resolve-ref` in that world. The [memory guide](engine-memory.md) follows those versions through release.

## Adopt signal writes

Create a fork with `{:mergeable? true}` to retain a basis for merging inherited signal writes into its parent. Seal the child once you are done with host updates. The seal prevents further host admissions and changes, while the world's existing bodies can continue. Merge requires the child to be quiescent, including retirement of pending runs, cleanup and resources.

```clojure
(let [parent (sp/world)]
  (try
    (let [quantity (sp/signal parent 3)
          child (sp/fork! parent {:mergeable? true})]
      (try
        (sp/write! (sp/in-world child quantity) 5)
        (sp/seal! child)
        [(first (vals (sp/diff child)))
         (sp/merge! parent child)
         (sp/value quantity)]
        (finally (sp/release-world! child))))
    (finally (sp/release-world! parent))))
;; => [{:base 3, :value 5} true 5]
```

If the parent also wrote an inherited signal, `merge!` refuses the conflict by default. Provide `{:resolve f}` to decide conflicts. The resolver receives `[ref base parent-value child-value]` and returns the replacement value or `:org.replikativ.spindel.core/refuse`; a throw also refuses. `ref` is the source as a bound `world-ref`: it is `=` to `(world-ref h)` for any handle of that source, so use it to identify the source (compare or look it up in a map). The resolver must be pure: calling `resolve-ref` or another world operation from it is unsupported. A refused merge returns false and applies none of the writes. A successful merge writes the accepted signal values into the parent and requests the child's release. Child-created sources and application world state stay outside the merge.

## Own and close a fork

By default the parent owns the fork. You can designate a different owner in the same family with `{:owner world}`. Ownership controls who is responsible for the child's shutdown. Lineage determines which state the child inherited. Use `release-world!` to request release of a fork or a root world. When you need to observe physical world completion, use `on-complete`. A body joining an owned child's close can use `close-world!` with `await-finalization`.

If a host owns an external store, it needs to know when it can free it. Request engine release first, then wait for world completion. A managed Yggdrasil fork also has store cleanup and final hooks. Its owner can await settlement and check `:acknowledged?` before reusing the external resources. [Historical workspaces](historical-workspaces.md) walks through that second boundary.

## What if the write races the fork?

In the example above, program order puts the fork first. If another caller submits the write concurrently, either commit can come first. Write first gives the child four. Fork first gives it three. Delaying the child's first read leaves the selected value unchanged.

There are two [kernel-checked theorems](../formal/README.md#runtime-linearizability) behind this example. One covers the physical read of one row at the fork cut. The other gives the two semantic outcomes for a root-owned signal created in an otherwise empty world, for any old and new values. A [JVM history test](../formal/test/spindel/oracle/fork_write.clj) compares the actual child's first read with the executable MVCC model in six schedules. The broader proof obligation includes arbitrary histories of overlapping operations, refusals, and callbacks.

## Branch a suspended body

The `fork` effect branches from inside a task body. It resumes the parent with `[:parent child-world]` and the branch with `[:child nil]`. For a named suspension whose continuation can be resumed later or instantiated more than once, use a savepoint. See the [savepoint guide](savepoints.md).
