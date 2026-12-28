# Historical workspaces

Use the JVM `org.replikativ.spindel.yggdrasil` adapter when a speculative world needs its own writable version of a registered store. A plain engine fork captures engine state. The adapter also records which store versions the new workspace should see.

## Select a base

Call `ygg/fork!` from host code with the managed parent world and an options map. The returned fork handle contains the child at `:world`. By default, each registered store starts at the parent handle's snapshot, or at the parent's recorded base if it has no handle yet. To select an older revision, pass `{:bases {sid {:snapshot id}}}`. For a store with a checkpoint origin, use `{:bases {sid {:checkpoint origin}}}`.

Creating the fork records those bases. The first `ygg/system` call for a store opens an owned writable overlay at its recorded base. Further calls in that world reuse the overlay. To read a snapshot-backed store without opening an overlay, use `ygg/view`. An unbranched checkpoint base has no read-only view. See [the adapter and its public docstrings](../src/org/replikativ/spindel/yggdrasil.cljc) and [store integration tests](../test/org/replikativ/spindel/tests/yggdrasil_test.clj).

A fork has the stores that its parent had when it was made. If the parent registers another one later, `(ygg/inherit! world id)` gives it to an open fork, with the parent's snapshot at that moment or the base passed as a third argument.

## Engine forks and savepoint copies

A plain `core/fork!`, and a savepoint instance or copy, also sees the stores. It reads each one at the version its parent recorded, with `ygg/view`. To record a version, write through `ygg/write!`, which calls `(f handle)` and then records where the handle is. After writing directly on a handle, call `ygg/sync-heads!`. These are host operations. A body uses `ygg/offload-write!` and `ygg/offload-view` instead: the body reads and records the version in its own state at its site, and only the store's I/O runs in the offload, which calls no world (engine spec §5.0). Of two recorded versions, the one read later wins.

An engine fork's first write (`ygg/system`, `ygg/write!`) opens its own overlay at the inherited version. That makes the world managed under its *anchor*: the nearest ancestor that a `ygg/fork!` made or that registered the store. A fork that only reads creates nothing. The overlay settles by discard only, when the anchor ends or is discarded, or through `ygg/discard!` on `(ygg/fork-of w)`. To scope the overlays of many short-lived forks, such as one inference's particles, call `ygg/scope!` on the world they derive from: when it completes, the lazy overlays made in its forks are discarded. `ygg/scope!` is not a host operation.

A Geschichte store needs the `:head` policy at registration, returning `{:checkpoint origin}`. Its logical commits are local to one workspace, so a fork of a fork could not open at them. See [the lazy fork tests](../test/org/replikativ/spindel/tests/yggdrasil_lazy_test.clj).

## Settle the workspace

Pass the fork handle and an options map to `ygg/merge!` or `ygg/discard!`. A merge into the immediate parent journals its plan and records progress per store. If a later store fails after an earlier store has merged, the status is `:incomplete`; `ygg/recover!` can continue the plan. Callers that need physical completion can use `ygg/await-settlement!` with a deadline in milliseconds and inspect `:acknowledged?` in the returned status. A missed close deadline can leave cleanup pending. See the [settlement contract](engine-spec.md#9-settlement-interface) and [acknowledgement tests](../test/org/replikativ/spindel/tests/yggdrasil_acknowledgement_test.clj).

## What a historical base captures

A snapshot identifies the state its backend committed. For a Geschichte worktree, the commit ID alone omits dirty index or worktree changes. An embedding that needs those changes must capture them explicitly. It must also define how it captures conversation history and external effects. A set of store versions alone cannot guarantee a coherent capture across stores or atomic publication to all of them. [Savepoints](savepoints.md) describes the engine's separate continuation contract.
