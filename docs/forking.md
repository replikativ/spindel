# Forking worlds

Use `fork!` from the host to branch a world's current committed state. The parent and child proceed independently from that cut. Use `in-world` to address a signal or computation inherited at the cut.

## Read and write a fork

```clojure
(require '[org.replikativ.spindel.core :as s :refer [spin track]]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [parent (s/world)]
  (try
    (binding [s/*world* parent]
      (let [counter (s/signal 3)
            doubled (spin (* 2 (iv/get-new (track counter))))
            child (s/fork! parent)]
        (try
          (let [child-counter (s/in-world child counter)
                child-doubled (s/in-world child doubled)]
            (s/write! counter 4)
            (let [inherited (s/value child-doubled)]
              (s/write! child-counter 5)
              [(s/value doubled) inherited (s/value child-doubled)]))
          (finally (s/discard! child)))))
    (finally (s/release-world! parent))))
;; => [8 6 10]
```

Even though the child first reads after the parent write, it starts with the signal's value at the cut. Rows created after that cut are outside the child's lineage. For an engine reference stored in forked application data, put a `world-ref` in the data and call `resolve-ref` in the intended world.

Worlds share inherited storage through copy-on-write. The values you store can still refer to ordinary mutable host objects, which remain ordinary shared objects. Use Spindel signals, fork-safe atoms or immutable values in world state for application state that should diverge. A fork also inherits engine state, with rules for what can continue. For example, host subscriptions stay with the host world where they were registered, and tasks declared with `task-with {:fork-local true}` retire in the fork. See the [fork and savepoint contract](engine-spec.md#8-layer-2-forks-and-savepoints).

## Adopt signal writes

Create a fork with `{:mergeable? true}` to retain a basis for merging inherited signal writes into its parent. Seal the child once you are done with host updates. The seal prevents further host admissions and changes, while the world's existing bodies can continue. Merge requires the child to be quiescent, including retirement of pending runs, cleanup and resources.

```clojure
(let [parent (s/world)]
  (try
    (let [quantity (s/signal parent 3)
          child (s/fork! parent {:mergeable? true})]
      (try
        (s/write! (s/in-world child quantity) 5)
        (s/seal! child)
        [(first (vals (s/diff child)))
         (s/merge! parent child)
         (s/value quantity)]
        (finally (s/discard! child))))
    (finally (s/release-world! parent))))
;; => [{:base 3, :value 5} true 5]
```

If the parent also wrote an inherited signal, `merge!` refuses the conflict by default. Provide `{:resolve f}` to decide conflicts. The resolver receives `[ident base parent-value child-value]` and returns the replacement value or `:org.replikativ.spindel.core/refuse`. A refused merge returns false and applies none of the writes. A successful merge writes the accepted signal values into the parent and requests the child's release. Child-created sources and application world state stay outside the merge.

## Own and close a fork

By default the parent owns the fork. You can designate a different owner in the same family with `{:owner world}`. Ownership controls who is responsible for the child's shutdown. Lineage determines which state the child inherited. Use `discard!` to request release of a fork and `release-world!` for a root world. When you need to observe physical world completion, use `on-complete`. A body joining an owned child's close can use `close-world!` with `await-finalization`.

## Branch a suspended body

The `fork` effect branches from inside a task body. It resumes the parent with `[:parent child-world]` and the branch with `[:child nil]`. For a named suspension whose continuation can be resumed later or instantiated more than once, use a savepoint. See the [savepoint guide](savepoints.md).
