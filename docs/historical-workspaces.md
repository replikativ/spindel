# Historical workspaces

Use the JVM `org.replikativ.spindel.yggdrasil` adapter when a speculative world needs its own writable version of a registered store. A plain engine fork captures engine state. The adapter also records which store versions the new workspace should see.

## Select a base

Call `ygg/fork!` from host code with the managed parent world and an options map. The returned fork handle contains the child at `:world`. By default, each registered store starts at the parent handle's snapshot, or at the parent's recorded base if it has no handle yet. To select an older revision, pass `{:bases {sid {:snapshot id}}}`. For a store with a checkpoint origin, use `{:bases {sid {:checkpoint origin}}}`.

Creating the fork records those bases. The first `ygg/system` call for a store opens an owned writable overlay at its recorded base. Further calls in that world reuse the overlay. To read a snapshot-backed store without opening an overlay, use `ygg/view`. An unbranched checkpoint base has no read-only view. See [the adapter and its public docstrings](../src/org/replikativ/spindel/yggdrasil.cljc) and [store integration tests](../test/org/replikativ/spindel/tests/yggdrasil_test.clj).

A fork has the stores that its parent had when it was made. If the parent registers another one later, `(ygg/inherit! world id)` gives it to an open fork, with the parent's snapshot at that moment or the base passed as a third argument.

## Settle the workspace

Pass the fork handle and an options map to `ygg/merge!` or `ygg/discard!`. A merge into the immediate parent journals its plan and records progress per store. If a later store fails after an earlier store has merged, the status is `:incomplete`; `ygg/recover!` can continue the plan. Callers that need physical completion can use `ygg/await-settlement!` with a deadline in milliseconds and inspect `:acknowledged?` in the returned status. A missed close deadline can leave cleanup pending. See the [settlement contract](engine-spec.md#9-settlement-interface) and [acknowledgement tests](../test/org/replikativ/spindel/tests/yggdrasil_acknowledgement_test.clj).

## What a historical base captures

A snapshot identifies the state its backend committed. For a Geschichte worktree, the commit ID alone omits dirty index or worktree changes. An embedding that needs those changes must capture them explicitly. It must also define how it captures conversation history and external effects. A set of store versions alone cannot guarantee a coherent capture across stores or atomic publication to all of them. [Savepoints](savepoints.md) describes the engine's separate continuation contract.
