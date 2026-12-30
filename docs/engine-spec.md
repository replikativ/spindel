# Spindel engine: specification

> If you use Spindel and want to know what you can rely on, start with
> [What Spindel guarantees](guarantees.md), which links back to these rules.

A world holds the signals, computations and tasks that can affect one another.
The engine advances a world by committing one item at a time. An item might
write a signal, register an observer, or resume a suspended run. Other callers
can submit work while an item is running. To predict an observation, first
identify the world in which each change commits.

## Which value does a fork inherit?

Suppose a signal in a parent world holds `10`. One host caller writes `20`
while another forks the parent. Later, a reader uses `in-world` to address
that signal in the child. Assume both worlds stay live and nobody else writes
the signal. Can the reader tell which operation happened first?

The fork takes one snapshot, called the *cut*, in the source world. The
parent's accepted signal write (T2) and the cut have an order in that world.
There are three places the write can fall relative to the fork and the read.

| Order of events | First child read | Why |
|---|---:|---|
| Parent write commits, fork takes its cut, child reads | 20 | The cut includes the write. |
| Fork takes its cut, parent write commits, child reads | 10 | The parent has already changed when the reader looks. The child still reads the value at the cut. |
| Fork takes its cut, child reads, parent write commits | 10 | The child reads the original value before either world changes it. |

From the child's value alone a reader can distinguish the first history from
the other two. `reset!` returns the supplied value even if the write is
queued. `write!` reports the command status. The event in the table is the
write's **commit**. [Host ingress](#what-a-caller-can-observe)
specifies what each operation acknowledges, including observation and close.

The same signal handle can address an inherited row because the signal
existed at the cut. [Forks (§8.1)](#81-forks) defines which rows a child
inherits, how it treats fork-local work, and which scope owns the child.
The [formal walkthrough](../formal/README.md#from-a-forked-signal-to-a-proof)
follows the two possible inherited values through the models and the JVM test.

Within one world, a different question arises when a reader leaves and later
returns. [What happens when the observer comes back?](#what-happens-when-the-observer-comes-back)
follows a signal through two computations and shows when the engine can reuse
their results.

## Structure

Sections 1–7 describe one world. The state tables name what a step can read
and change. The transition rules describe when an operation is admitted,
what it changes in the same commit, and how it can be refused. The
invariants and temporal laws state what must hold across those steps.
Section 8 extends this account to a family of worlds. Section 9 defines
settlement across that boundary.

Rule names are stable across the specification and model. `D` introduces a
definition, `H` a host-ingress rule, `T` a transition, and `B` a body
rule. `I` names an invariant, `L` a temporal law, `F` a fork rule, `S` a
savepoint rule, and `V` a rule for the versions of external stores (§9). The `G` identifiers in §0 describe release gates.
Sections 10 and 11 describe implementation and verification.
Review tags such as `Z#66` identify changes in the
[design history](history/engine-design-history.md). The numbered rules below state
the current contract.

The algebraic and composition laws in Parts 1–3 of the [earlier
formalism](history/engine-formalism.md) carry over wherever this specification
does not give a different rule. This specification supersedes its Part 4
and the earlier memory design. In particular, re-entry in forks and savepoints
preserves the effect ordering of `track` and `await` given in §3.4 of that formalism.
The [memory guide](engine-memory.md)
describes the runtime representation.


---

## 0. Workloads, goals, non-goals, gates

**Primary workloads.**
- **Probabilistic programming** (foerster):
  - SMC particles run as frozen forks of savepoints;
  - MCMC and other inference re-execute incrementally from a changed choice
    site;
  - replay depends on deterministic addressing.
- **Incremental updates** in data and UI pipelines.
- **Agent processes** (dvergr): long-lived tasks whose IO goes through
  deferreds.

Cheap forks, multi-shot savepoints and re-entry at an effect site are
first-class.

**G1 – memory.**
- Every retained row is reachable from an outstanding obligation (I11a).
- Each obligation's fan-out is bounded by its current content, never by
  history (I11b).
- A row loses its retention in the commit that removes its last reason. There
  is no deferred sweep.
- Host reachability (GC of handles) decides only about *own* rows (rows the
  world created) that have *no* engine reason:
  - idle caches, which may be recomputed;
  - unreferenced sources, which can no longer be written;
  - completed results and publications held by the host.
  An inherited row's retention ends when its world's admission ends (T21);
  its storage when the world finishes (F5).
- **Fork = snapshot (2026-12-03).** Handle collection reclaims only own
  rows. A derived world never drops, removes or hides an inherited row; it
  keeps its copies until it finishes (F5). `release!` is local to the
  handle object; no grant, hidden row or revocation crosses worlds.
- The collected carrier of a signal's or cell's generation ends it (T19) in
  every mode.
- Known mode difference (own rows): production keeps no row registry, so a
  computation's, task's, deferred's or mailbox's generation is its own
  carrier, reachable from its row: collection never ends it (only the
  explicit release of every alias that joined it does), and a `Ref` that
  reaches the row can join it. T21 cannot find a computation that is
  already idle and held only by handles, own or inherited. Such a
  computation is not removed (§3.3 step 2), so the rows it still owns are
  not detached and its surviving sources are not closed. Verify mode does
  both. Computations demoted at or after T21 are removed in both modes:
  once the wind-down starts, neither handles nor inheritance keep a
  computation.

**G2 – resources.**
- Every run and resource has exactly one owner.
- Cancelling an owner reaches everything it owns.
- A run is retired exactly when these conditions hold together (T13, Z#66):
  - it is logically done;
  - its slice has exited;
  - its finalizers have exited, including any active boundary;
  - it has no cleanup waiter;
  - it has no outstanding resources.

**G3 – forks.**
- A fork costs O(1) at creation, plus O(touched pages) for later writes, plus
  O(inherited armed resources + inherited cleanup waits) when activated.
- A terminally closed fork pins nothing; a release request may retain
  outstanding cleanup until acknowledgement.
- Lineage is held as ids.

**G4 – performance.**
- Hard gate: median ≤ 10× missionary `m/cp` on JVM and Node, measured at
  steady state (on the JVM after at least 100,000 warmup updates per arm,
  so that the optimizing compiler has run). Timings after a short warmup
  (10,000 updates) are reported as cold-start figures and do not gate.
- Goal: ≤ 1×. The hot-path spike measured 0.03–0.44× (§10).
- Allocation per update ≤ 20× missionary.
- Fork/savepoint resume is reported, not gated, against missionary, whose
  arm models no isolation, cleanup or ownership. Its gate is set against a
  baseline that keeps explicit immutable state and cleanup per branch.

**G5 – verification.**
- Safety is a proof gate in ansatz over opaque continuations (§7, §11).
  `formal/STATUS.md` records the status of every item. The gate covers the
  transitions modelled as `Item`s of the one-world step and the layer-2
  operations of `SysReach`: every world reachable by them satisfies the
  model's invariant `inv`, and every reachable system satisfies `sysinv`.
  The layer-2 results assume the premises of `SysReach`, which differential
  testing checks.
  - Proved for every world reachable by `Item`s (`WorldReach`): I5, I9,
    I10, I14, I12's rank order, I13 as guard theorems of T9 and T12, L4
    and the safety half of L5 as §6 states it; I4's first half and L1
    through `reach-i4` and `reach-l1`, and L3's one-slice bound through
    `reach-d0`. In layer 2, every live world and live publication basis of
    a reachable system satisfies `inv` (`sys-reach-inv`); `sysinv` carries
    only `inv`, so I4's first half and L1 are proved for layer-1 worlds
    only.
  - I8 is proved for a model that refuses a creation in a closed current
    scope (`cur-closed`). That this refusal never fires (P10) is open; the
    oracle checks it at every commit.
  - Partial: I1, whose model predicate allows parent 0 for every scope
    kind (§6 exempts only a computation run's scope and the run scope of a
    computation-owned task) and accepts owner 0 for every task without
    stating that a detached task only finishes its cleanup; I2, I6 and I7;
    I11a's lexical boundary and world-close parts (its Item steps,
    roots 5 and 6 included, are proved, and so is I3); I12's raise
    budget and its `::cycle` correspondence; I15 (certified traces, not part of `inv`) and I16
    (LOC1's run half and LOC3). I11b is a census gate (§0 G1), not a proof.
  - Outside both inductions: the lexical cleanup transitions T23–T26,
    which have separate per-transition proofs (§11.3). The rerun write
    T27 is an `Item`, and the allocator skips the oracle's family replay
    applies between items (ids taken by sibling worlds) are steps of
    `WorldReach` and `SysReach`, under which `inv` is proved stable
    (`inv-bump`).
- Join progress (L2) requires the finite, acyclic, acknowledging cleanup
  assumptions below. Extending the per-run measure lemma for Z#66 is pending.
- The engine is checked against the ansatz-compiled model by differential
  testing.

**Non-goals for spindel:**
- settlement capabilities and custody;
- durable records and recovery;
- coordinated cuts;
- choosing merge policies (the engine applies a caller-supplied resolver,
  Z#74).

These belong to the layers above, such as dvergr, which build on §9. What §9 says about
world stores binds a layer over the engine, not the engine.

**Gates:**

| Gate | Check |
|---|---|
| census | Check I11 at each quiescent point and compare counts by kind with the warmed baseline over 10⁵ iterations on JVM and Node. Use the verification registry without journals and bound the wait for weak-finalizer cleanup before comparing counts. Workloads cover a dvergr-style task loop creating fresh computations, deferreds and timers, render/unmount churn, fork churn, savepoint publish/abandon churn, and signal churn. The gate measures the constant `k` of the row bound. |
| perf | The paired driver (≥ 5 interleaved trials) covers: fanout 100, chain 50, diamond, fanin 50, switch, switch-reactive, child per run, task lifecycle, task await, fork plus savepoint resume. |
| proofs | As in G5. |
| oracle | 10k generated programs with no divergence at any commit. |
| api | The existing public suites pass. The changes in §13 are approved. |

---

## 1. Vocabulary

- **World** `W`: an isolated state space. Its commits are linearizable ([§5.0](#what-a-caller-can-observe)).
- **Slice:** a maximal stretch of one run's body between two effects: from
  the run's start or a resume up to the next suspension, return or throw.
- **D0 – serial world (decided 2026-11-04).**
  - A world executes **at most one slice at a time**. The active slice holds
    the world's gate.
  - Every transition is a step of the world's single execution:
    - an effect of the active slice;
    - a completion;
    - a scheduling choice: T9 resumes a parked run in the item that
      resolves its activation. Selecting the next slice of a runnable run,
      including its first slice, is a separate choice (`schedule r`, Z#34).
      A host cancellation targeting the task run that currently holds the
      slice is refused;
    - an ingress item processed between slices (H1).
  - Different worlds run in parallel. CPU parallelism inside one world's work
    comes from `offload` (§4.3) or from separate worlds (forks, instantiated
    savepoints).
  - Consequences:
    - no slice observes another slice's partial state;
    - a fork or savepoint boundary is the active slice itself;
    - user code inside a slice may run while the gate is held. This includes
      bodies, result equality and `swap!` functions.
- **Scope** `S`: a lifetime container. Scopes form a tree from the world root.
  Every run has a *run scope*, and explicit scopes come from `with-scope`.
  A task run's scope has the task's owner scope as its parent; a
  computation run's scope has no parent, because computations are retained
  by demand only. A task owned by a computation (a computation
  body's spawn, §5.2) has no owner scope, so its run scope has no parent
  either.
- **Computation** `C` (`spin`):
  - a body with a deterministic id, captured inputs and a cached result;
  - reactive: `track`, and `await` on non-final debtors, are *dependencies*.
- **Task** `K`:
  - an uncached body, used for processes, loops, agent turns and pumps;
  - created by `task` or `task-with`; it subsumes the legacy runtime's
    `spawn!` and work-admission `task` (§13);
  - every `await` in a task is a one-shot *wait*.
- **Fork-local**: a task created with the fork-local option, or owned
  by a fork-local scope; a scope is fork-local when its parent chain reaches
  the run scope of a fork-local task. The mark is fixed at creation.
  Computations and the tasks they own are never fork-local.
- **Run** `R`: one execution of a body. Its stamp `R.stamp` is fresh from the
  family allocator (§2) and never reused.
- **Source** `X`: signal, cell, deferred, mailbox or semaphore. Each kind has
  its operation contract (§4.3).
- **Edge** `E`: a subscription from a creditor to a debtor, with its own
  identity.
  - A `dep` edge is a computation's standing dependency. Its creditor is the
    computation, never a run.
  - A `wait` edge is consumed once. Its creditor is an activation.
- **Activation** `A`: one suspended `await` of a run. It holds the run's
  continuation, its mode (`one`, `all` or `any`), its member edges and their
  result slots. It references edges and does not own `dep` edges (V#4,
  W#2).
- **Resource** `Z`: a physical obligation owned by a run:
  - a timer;
  - an external wait;
  - an `offload` operation;
  - a native operation.
- **Finalizer** `F`: a lexical `finally` region that is open in a run; its
  boundary remains open until its body returns or throws, including while waiting.
- **Cleanup operation** `O` (Z#66, slice 1): an opaque one-shot capability for
  an explicitly declared, already-owned resource close/join. It is not a Spin,
  Task, deferred, mailbox, signal or arbitrary CPS function. Its adapter has
  finite nonblocking registration; physical close belongs to the operation,
  independently of its subscribers. Its **observation origin** (the world
  permitted to await it) is distinct from its **target** (the resource/world
  being closed). Origin checks compare the awaiting world with that observation
  origin, not with the target's world (§9). This is not a user-extensible scheduler.
- **Cleanup waiter** `Q` (Z#66, slice 1): one run's observation of `O`, holding
  a sealed finalizer continuation rather than an ordinary activation or edge.
- **Handle** `H`: a host object, for example `Spin`, a signal, a fork
  handle or a savepoint publication. Handles are weak and are never liveness
  reasons (§3.4), except that an armed publication's handles make it a root
  (§3.1, Z#4). A body's reference to an entity it created, held in its
  continuation, is such a handle.
- **Ownership** is *cancellation and cleanup responsibility*. **Retention** is
  *reachability* (§3). These are deliberately separate.

---

## 2. State (layer 1)

Continuations are opaque values `k`. Layer 1 does not model body
trees.

```
Family = { stamp : Nat }                         ; fresh-id allocator shared by related worlds

World  = { scopes  : S ↦ {parent: S?, kind: root|run|explicit, open: Bool}
           comps   : C ↦ {owner: S|C|⊥, inputs, body, run: R?,
                          epoch: Nat,                          ; increments when a rerun is required
                          done-epoch: Nat?,                    ; epoch of the run that set the result
                          pending: Nat,                        ; marked in-edges from dirty computations
                          rank: Nat,                           ; A#6
                          version: Nat, result: none | ok v | err e,
                          idle: Bool, validity: [(debtor, version)],    ; idle only
                          basis: {(C ∪ X ∪ K) × at},           ; creations of the last run
                          adoption: {basis, baselines: (site, X) ↦ baseline}?,   ; T11
                          handles: Nat}
           tasks   : K ↦ {owner: S|C, run: R?, result: none | ok v | err e, handles: Nat,
                          local: Bool}                         ; Z#77; scope locality is derived (§1)
           runs    : R ↦ {of: C|K, stamp, epoch: Nat, scope: S,
                          act: active | parked | done,
                          mode: normal | unwinding,
                          slice: Bool,
                          effect-index: Nat,                   ; Z#12: +1 per body effect; an effect's `at` is the index before it
                          finalizers: [(F, at, refs)],         ; open regions, innermost first; refs ⊆ sources
                          finalizer: {F, pending-outcome, k, ek}?, ; active boundary and outer unwind, Z#66
                          cleanup-wait: {origin, generation, sequence, F, operation,
                                         phase: registering|waiting|ready,
                                         k, ek, control}?,     ; sealed continuation, at most one, Z#66
                          cleanup-failures: [(region, release, error)], ; current report, Z#66
                          resources: {Z}}                      ; outstanding only
           sources : X ↦ {owner: S|C|⊥, kind, state, version: Nat, open: Bool, handles: Nat}   ; Z#13: created with version 0, open, handles 1
           edges   : E ↦ {kind: wait|dep|observe|savepoint,
                          creditor: C|A|host, debtor: C|K|X|Z, ; savepoint: creditor A, debtor its publication's entity; Z: wait edges only
                          cont: k | restart, at: Nat,          ; dep: re-entry point
                          phase: armed | fired, marked: Bool,  ; marked: counted in creditor.pending
                          seen: Nat?,                          ; observe: last delivered version, none until the first delivery
                          baseline: (value, version)?}         ; track edges (§4.4)
           acts    : A ↦ {run: R, mode: one|all|any,
                          members: [(E, i)],                   ; unfilled members only, with slot index i
                          slots: [result?], remaining: Nat, cont: k}
           res     : Z ↦ {owner: R, kind, at: Nat, phase: armed|fired|cancelling}
           cleanup : R ↦ {rows: [row]}                         ; A#2: rows R must clean up
           pubs    : P ↦ {edge: E, basis, handles: Nat}
           pins    : (C ∪ X) ↦ Nat                          ; Z#16: a count; a row is pinned while its count is > 0
           forks   : M ↦ {child: world-id, owner: S}
           pending-activation : E?
           ingress : [item]
           released: Bool
           close: {pending-local, pending-children, failures,
                   subscribers, outcome}? }                 ; Z#66 slice 2: fresh world-local state
```

**Ids (R#5; formal/docs/readings.md L2-1b).** Row ids, run stamps and world
ids come from the family allocator. An id is fresh: it was never allocated
before in the family, so it differs from every id that any world of the family
holds, and it is never reused. The public `world-id` names a world within
its family. An item that takes several ids takes them as
one contiguous block, in the order its transition states (T4: task, run, run
scope; T17: resource, activation, wait edge; a fork effect: the child's
resource, activation and wait edge, then the child world). Between items the
allocator may jump: the worlds of a family draw from one counter, so a world's
next item may start above its previous item's last id (the model's `skip`).
Per-item contiguity is relied on: a task's completion consults its run scope
at k + 2 (Z#70, `spindel.ledger`), and T17's own publication names its wait
edge as z + 2. The order of the ids one world holds is used by T11's tie-break
by least edge id and Z#59's same-site cut, by the first armed waiter of a
source (§4.3), by the innermost open explicit scope, and by the stable run
order of close failures (§5.1). A renaming of ids does not stand in for
contiguity: a sibling's id allocated inside an item can later be held by the
world (a transferred child), between two of the item's ids.
**Engine correspondence, open (L2-1b).** Multi-id items reserve their
exact block with one update of the family counter. Fixed-size items reserve
up front. T6, T8 and T22 stage their edges under the world gate and stamp
them after the count is known. Applying the model's results to an engine run
also requires the same count, roles and assignment order. Strict T8 replay
checks these details when an observer restores a chain and when a later
stale read invalidates its caller (§3.4, L2-1b). General correspondence
across engine executions remains open.

**Finalizer state.** A boundary records the pending body
outcome separately from the entity's published result. Entry marks an already
registered region active; only exit removes it, on either success or exception.
Generated exit bookkeeping is not another finally region. A normally entered
finalizer may wait with `mode = normal`; cancellation converts its admission to
cleanup without replacing or restarting the boundary. A waiter is reachable only
through its run. It cannot grant demand, make a computation current/hot, or
install a normal activation/savepoint. Its origin is immutable world identity,
not the mutable copy-on-write owner epoch. Mutable boundary/waiter containers
must be copied before child edits; physical controls and callback authority must
never be copied (§8.1).

**Derived status of a computation.**
- `fresh`: `done-epoch = none`.
- `live`: `¬idle ∧ done-epoch = epoch ∧ pending = 0`. Its result is
  available.
- `dirty`: `¬idle ∧ ¬live ∧ ¬fresh`. Its result is unavailable.
- `needs-run`: `done-epoch ≠ epoch`, and `C.run` is none or not current
 .

**`C.run` is the latest run.** It is none or an existing run of `C`.
Only T5 and T11 create runs of `C`, and both set `C.run`. Hence `C` has at
most one current run, and if it has one, it is `C.run`. Retiring `C.run`
(T13) sets `C.run := none`.

A run `R` of `C` is **current** iff `R.epoch = C.epoch`, and **stale**
otherwise.

**`pending` is exact:** `C.pending` is always the number of existing
in-edges of `C` with `marked = true`.
- Marking an already marked edge is a no-op.
- Removing a marked edge decrements its creditor's `pending` in the same
  edit, and so does unmarking one.

**Re-entrant sites:** when a computation run registers a `dep`
edge at site `at`, the edge's `cont` is the run's continuation only if all
of these hold:
- the run then holds no finalizer: no open `finally` region and no running
  finally clause;
- it holds no outstanding resource;
- the await has mode `one`.

Otherwise `cont` is `restart`. A continuation after an `all`/`any` group
expects the whole group's result, so a single member's value cannot resume
it.

**Validity tokens.** Every operation carries the token of what it acts
for:
- **A body effect or completion** carries `R.stamp`. It is valid iff `R`
  exists, `R.slice` holds, and one of:
  - `R.mode = normal`;
  - `R.mode = unwinding` and the slice executes `R`'s head finalizer.
  The second case means `mode = unwinding ∧ finalizers ≠ []`: an unwinding
  run's slice is always its head finalizer's cleanup slice.
- **A fire** carries the edge id. It is valid iff the edge exists and is
  `armed`.
- **A resource fire** carries the resource id. It is valid iff the resource
  row exists and is `armed`; a `cancelling` resource does not fire.
- **A resource acknowledgement** carries the resource id. It is valid iff
  the resource row exists and no edge has it as debtor.

Z#66 does not broaden ordinary run validity or ordinary resume guards. A
separate finalizer capability admits only B8 effects while a boundary executes,
on normal return, failure and cancellation alike. Cleanup completion validates
its origin, generation, sequence and boundary before invoking only the sealed
continuation (T25); it grants no ordinary body authority. Hidden helper calls,
custom effects and direct creation helpers must obey the same runtime check.

An invalid operation is a refusal: it is reported as not accepted and
changes nothing (L4, Z#10).

**Creation handles.** Every creation (T1, T3, T4) starts with
`handles = 1`, including inside a body, where the handle is the body's
reference. Adopting an existing computation in T3 adds one handle.

**Effect index.** `effect-index` starts at 0 for a run started from
the body. A run that resumes `E.cont` in T11 starts at `E.at + 1`, so its
suffix sites get the same `at` as in the predecessor.

---

## 3. Retention

### What happens when the observer comes back?

Suppose an open signal `S` holds `7`. A computation `D` tracks `S` and
returns its value. Another computation `C` awaits `D` and adds one. A host
observes `C` and receives `8`. What must the world remember to deliver
the next update? What can it forget when the observer leaves?

The observation (T8) is a root. Starting from it, the engine can follow
three edges. The host observes `C`, `C` depends on `D`, and `D` depends
on `S`. Each dependency names a creditor that consumed a value and a
debtor that supplied it. A write travels in the other direction. The
engine finds the dependencies on `S`, marks affected computations, and
can deliver a new coherent value to the observer under §4.5.

Now withdraw the observer. Assume both runs have finished, their host
handles remain in scope, and there are no other observers, waiters or pins.
Rule R removes the active dependency edges as the computations go idle.
In this example their caches remain available. Each cache records its
result and the versions its body consumed. A write to `S` during this
interval causes neither body to run. A host handle lets the caller ask
for a value again. Keeping that handle creates no subscription.

**Observe again with the inputs unchanged.** T8 registers the new observer,
then validates `C`. To check the recorded version of `D`, the engine first
checks `D` against `S`. It restores the dependency from `D` to `S`, then
the dependency from `C` to `D`. The observer receives `8` a second time.
Neither body reruns. A later change to `S` can again reach the observer.

**Observe again after one input changed.** Give `C` a second input, a signal
`T` initially holding `1`, and let it return the sum of `T` and `D`.
The first observation is still `8`. After withdrawal, write `2` to `T`.
In the recorded example the validation walk reaches `D` first and restores
its edge to `S`. Then it finds the changed version of `T`. The old result
of `C` is stale. Its next run returns `9`. The edge already allocated while
checking `D` counts even if Rule R removes it in the same commit. This is
why §3.4 specifies the order of the walk as well as its Boolean result.

**Pin an intermediate computation.** In a third example `C` awaits `D`
only when `T` is zero, and otherwise returns `9`. After withdrawal, pin
the idle `D`, change `T` to `1`, and observe `C` again. The walk restores
`D`'s edge before `C` discovers the change and takes its other branch.
The pin now keeps `D` and its restored edge in the graph. Writing `8` to
`S` leaves `D` dirty. Its body has still run only once. A pin supplies a
retention root (T20). An observer or waiter supplies demand for a result.
Cleanup storage has a third purpose. A finalizer can retain a source it
must release without subscribing to changes in that source (§3.2).

The JVM [witness generator](../formal/test/spindel/oracle/gen/samples-allocation.clj)
records these three histories as `restore-valid`, `restore-stale` and
`restore-pinned`. The [replay tests](../formal/test/spindel/oracle_test.clj)
compare the model and runtime at the second observation, including the
edge identities and the next available ID. The [model readings](../formal/docs/readings.md)
explain the scope and current results of that comparison.

### 3.1 Roots

1. the world root scope, also after the world is released: it is never
   removed, and T21 revokes the host's roots instead;
2. pins;
3. `observe` edges;
4. explicit scopes that are open (after T21, only the scopes of runs that
   were already in cleanup when it committed: they own no running task);
5. `pending-activation`, until it is activated or abandoned;
6. publications with `handles > 0` whose edge is armed (S7, Z#4);
7. pending host waits: `wait` edges whose creditor is the host (T22, Z#27).

### 3.2 Retention edges

`live(W)` is the **least** set that contains the roots and is closed under
these edges:

| From (live) | To |
|---|---|
| scope `S` | its parent scope; the task runs it owns; the fork markers it owns; the routers whose close obligation it registers (`S.oblig`) |
| run `R` (`act ≠ done`) | its run scope; its body entity; its activations; its resources; its `savepoint` edges |
| activation `A` | its member edges |
| computation `C`, not idle | `C.run` if it is current, or if `C` is `needs-run` and `C.run` is not done (the re-entry predecessor of T11); its `dep` edges; its `basis` (including candidates until release); its `adoption` basis; the debtors of its adoption baselines |
| task `K` | its run; its router, while `K` is the router's worker and the obligation is registered |
| router `R` | its control stream, its topic streams and its pending replies, until its transition; its terminal link `T`, until `R` is removed |
| edge `E` | its debtor |
| publication `P` | its edge |

- **No downward scope edges.** A scope does not keep its child scopes
  alive. A run scope is reachable only from its run. Open explicit scopes are
  roots.
- An edge on a computation, a `basis` membership of a live computation,
  or a pin can keep that computation in `live(W)`. Its owner scope
  supplies no such retention. A pin alone schedules no rerun. A task is
  retained by its owner scope while it runs.
- **Routers (§4.3).** `W.routers` (id → `R`) is a lookup index, not a
  root. A router is kept by its registered obligation (its scope's
  `oblig`, its worker) and by the `Router` values that hold an allowance
  in its generation (§3.4, T19). A terminal `R` holds `T` without keeping
  it alive on the host (a weak reference where the host has one); each
  `Router` value holds `T` instead, so a payload of `T` that contains a
  `Router` never keeps `R`'s allowance alive from the world. An admitted
  `sub` keeps its `Router` reachable until its item has decided. At zero
  with no obligation, Rule R removes `R`: it leaves `routers`, then drops
  `R → T`.
- **Creations.** A run keeps no extra reason for what it created.
  Running tasks are kept by their owner scope, and demanded computations
  by their edges. The body's reference to a creation is a handle, so a
  completed task or an undemanded computation it has not awaited yet is
  kept by §3.4 while that handle exists.

**Storage.** `storage(W)` is the set of `refs` of the finalizers
of runs in `live(W)`. Refs are sources only: B8 lets a finalizer write,
deliver, post, release and close. Z#66 additionally retains an active boundary,
its pending outcome and its optional waiter/operation capability as cleanup
storage, including a normally entered finalizer parked before result publication.
An operation retains only its current close/join payload and subscriptions;
it is not a reactive debtor. Storage rows are kept but not expanded, and grant
no demand. A ref whose owner is removed is detached and closed like any other source (§3.3).

**Cleanup table.** Every run with `act = done` that is not
retired has an entry `cleanup[R]`, kept outside `live`:
- **The rows it retains as storage:**
  - its run row;
  - its run scope and that scope's subtree. Even if an ancestor closes and
    the subtree empties, the run scope stays until T13;
  - the current ancestor chain of its run scope, followed through the
    scopes' parent fields at each Rule R pass, not stored with the entry,
    so it follows a `detach`;
  - its outstanding resources;
  - its finalizers, active boundary, pending outcome and optional cleanup waiter;
  - its body entity as a **tombstone** when the entity has no other reason.
    A computation's tombstone is kept until its last unretired run retires
    (T13): idle if the demotion found a result or `handles > 0` (§3.4),
    otherwise not idle, with no edges and no validity (§3.3 step 1.3). A
    completed task leaves its owner scope when its run retires. Until then
    the cleanup entry keeps the task and its owner chain;
  - the rows it owns that have no other reason.
- **What its finalizers may touch:** these rows, plus the `refs` recorded
  with each finalizer at registration. `cleanup[R]` retains those refs
  as storage. They grant no demand, so a shared semaphore can still be
  released.
- **What it may not do:** start runs or grant demand.
- **When it goes:** with the run, at retirement (T13).

Z#66 makes normally entered pending finalizers obligations too: cancellation or
stale replacement moves their existing boundary/waiter to cleanup retention,
without dropping queued readiness or adding a second subscription. Callback,
continuation and detachable-control references clear when consumed or withdrawn.
A held callback after terminal claim contains no world/run reference. A held
terminal operation contains only its outcome, not a world, release closures,
child controllers or subscriber list. Pending diagnostics describe current
obligations, never an append-only event history. A nonacknowledging operation
remains pending and observable; a timeout cannot certify retirement.

### 3.3 Rule R (A#3, X#10)

As the last part of every transition, before it commits (§5.1):

1. **Normalize, to a fixpoint.** Repeat until nothing changes:
   1. recompute `live(W)` using the post-transition basis and edges. At a replacing T11 or current T12 the skipped entries inherited by the ending run have already been released. Other retention reasons still apply;
   2. cancel (T14) every `active` or `parked` run that is not in `live`;
   3. demote every non-idle computation that is not in `live` and has not
      already been demoted to a tombstone:
      - its current and stale runs are cancelled. When demotion cancels the
        current run it advances the computation's epoch. A run still in
        cleanup is therefore stale;
      - its `dep` edges are removed and its prefix candidate sets are cleared;
      - the tasks in its `basis` are cancelled;
      - if it has a result or is `held` (§3.4), it becomes `idle`. Only a
        result for the current epoch can be validated from the removed
        edges' `(debtor, version)`, where `version` is the debtor version
        the edge last consumed. A dirty result, including one re-demoted
        after failed validation, records `invalid`. If any edge never consumed
        a version, the entire record is `invalid`; validation visits no
        debtors. Otherwise the entries are recorded in descending effect-site
        order. Within one site, the most recently allocated edge comes first. A computation without
        a result stays `fresh`; it can record the removed edges' validity
        but has no result to reuse;
      - otherwise, if a run of it still has a cleanup entry, it stays as
        that entry's tombstone (§3.2): not idle, with no edges and no
        validity, until its last unretired run retires (T13);
      - otherwise it is removed.

   4. detach (step 2) every source or task whose owner was removed in this
      round. Closing a detached source can finalize it, and T10 cascades
      inside the loop.

   Cancelling can retire runs and close scopes (T13, T16), which shrinks
   `live`; that is why this step loops. It terminates, because each round
   that changes something decreases the number of non-done runs plus
   non-idle computations that are not tombstones.
2. **Detach**, applied inside step 1 and once more after step 3
  : every source or task that survives and whose owner is removed
   gets `owner := ⊥`, and so does every computation, without being
   cancelled. A detached source is
   closed. A detached task has already been cancelled by its owner's
   demotion or scope closure, so it only finishes its cleanup.
3. **Remove:** every row that is not in the final `live`, not in
   `storage`, not in `cleanup`, and not admitted by §3.4.

**Proof shape:** normalization is proved separately, as terminating and
establishing "no non-done run, and no non-idle computation other than a
tombstone, outside `live`". The
filter in step 3 then gives I3, and L1 follows.

### 3.4 Rows without engine reason

**Inherited rows (2026-12-03).** In a derived world `W` (a fork, a basis or
an instance), a computation, task or source `x` is *inherited* iff `W` did
not create it (its creator is an ancestor and it was visible at `W`'s cut);
every other row is `W`'s *own*. `held_W(x) := (own ∧ handles(x) > 0) ∨
(inherited ∧ T21 has not started in W)`; it replaces `handles > 0` below. An
inherited row is admitted until T21, even with `refs = handles = 0`; its
`handles` is frozen at the cut, never read or written in `W`. A row removed
before the cut was not visible at it and stays removed. Deactivation is not
removal: an inherited computation outside `live` is demoted (§3.3 step 1.3)
and becomes idle, never removed, until T21. Scopes, runs, edges,
activations and resources keep their lifecycle.

In the creating world, a row's `handles` count is 0 or 1. A
generation starts at `handle-new` after the previous generation has ended.
Aliases that join it share a carrier. Collection of that carrier, or
explicit release of every alias in the generation, ends it once (T19).
G1 records which carriers production can collect.

- **An idle computation** keeps only `{result, version, validity, inputs,
  body}`. A fresh one has no result and is kept for its handle.
  - Eviction of an otherwise eligible idle cached result is implementation policy. The default has no capacity limit.
  - It *must* be dropped when it is not `held`, unless it is the tombstone of
    a run in cleanup (§3.2), which keeps it until its last unretired run
    retires.
- **A source** that is `held` is admitted. A source reached from a root
  also belongs to `live(W)`. For an own source, the end of its last handle
  generation (T19) removes handle-based admission. Rule R removes the
  row once all its retention reasons have ended. A source cannot be
  recomputed, so it is never dropped by cache eviction.
- **A completed, `held` task** keeps only its result.
- **A publication with `handles > 0`** keeps its basis pages (§8.2). While
  its edge is armed it is a root (§3.1); once the edge is gone it keeps
  only its basis.

**Validation.** Demand on an idle computation `C`, by `await`,
`observe`, `dep` or adoption, first validates it by walking its stored
`validity` entries in order:
1. An idle computation debtor is validated recursively when its entry is
   reached. A debtor that is dirty, or has a run in progress, counts as
   **changed**. Validation therefore never waits.
2. `C` is valid iff every debtor still exists with the recorded version.
   Existence is the validating world's: the debtor is not removed there
   (own rows by Rule R; inherited rows only before the cut). A validity
   entry holds its debtor, so a cut keeps every debtor of every idle
   computation it can see. It is read without copying, so a fork never
   copies a removed debtor to find it gone, and checking stops at the
   first debtor that fails.
3. **Valid, and the demand is reactive** (`observe` or `dep`):
   - `C` is reactivated: `idle := false` and `done-epoch := epoch`;
   - it gets `dep` edges on its `validity` debtors whose `cont` is
     **restart**, with the recorded effect sites and baselines. The edge ids
     follow the validity entry order, after the recursive checks and any
     debtor restorations. A debtor that is final gets no edge;
   - restoring an edge to a computation raises the creditor's rank as in
     T6. If the raise would introduce a cycle, that edge is omitted;
   - a later change re-runs `C` from the beginning.
4. **Invalid:** `C` is re-run (T11). Debtors successfully restored earlier
   in the walk have already taken their edge ids. Rule R can demote those
   debtors again in the same item.

Each idle computation is validated at most once per demand: validating
it clears its idle flag, so every later path reaches it as non-idle and
only compares versions. The number of validation jobs is linear in the computations
and recorded reads visited. The kernel proves that the model's ordered worklist
drains within `2 + #computations + 3 × #validity entries` jobs on any input.
This bound counts jobs and excludes the work of table lookups and rank raises.
On reachable worlds the validation traversal follows an acyclic graph: its entries
are recorded from `dep` edges, which are acyclic (I12), and an idle
computation's entries are frozen until it is validated. Ranks do not bound
it: they are maintained for live `dep` edges only (Z#60, I14).

Reactivation and validation take place in the demanding transition
(Z#33). When a body needs to run, T5 starts a fresh computation and T11
dispatches a replacement under their respective guards.

`version` increments on each completion whose result differs from the
previous one. The comparison is `=`, evaluated inside the completing slice
(D0), before the run is marked done. For values without value equality it
falls back to `identical?`. The cutoff assumes a finite, side-effect-free
`=`; comparing infinite sequences stays unsupported (B9: a slice
terminates). A comparison that throws is a failed cutoff: the new result
publishes as changed (`version += 1`, delivered once), the computation
completes normally in that one transition, and the journal records the
outcome `:changed` (§11.4).

---

## 4. Effects, finality, sources

### 4.1 Finality

**D1 – final.** `d` is final when its value can never change:
- a task that has completed;
- a deferred that has been delivered;
- a closed source (T16);
- an unkeyed source with `handles = 0` and no live writer.

**Correspondence of the last case.** For an open source the model's
`deb-final` and the runtime's `final?` test delivery of a once-readable
value. Neither predicate tests for the absence of handles and writers.
Equivalence to the last D1 clause would require showing that such a source
has already closed or disappeared before a finality check can observe it.

**Rerun sources.** Explicit re-execution (`rerun!`, `trace/update`,
`what-if`, a public invalidation) is a write to a computation's implicit
*rerun source*. A computation that admits re-execution holds a `dep` edge on
its rerun source. Every layer-1 computation admits replacement by T3,
including one whose last run read no dependencies. Consequently computations
remain nonfinal and T10 never finalizes a dependency on one.

Ordinary cancellation makes a task final with `err ::cancelled`.
Its waiters and current activation members receive that result, other armed
dependencies are invalidated, and observers see the final result. T10 then
removes armed dependency edges. T14 gives the separate rule for cancelling
a computation's run.

**D2 – consumption.**
- A `wait` edge is removed when its activation is resumed or removed.
- When a `dep` edge's debtor becomes final, the edge is removed after its
  current delivery (T10).

### 4.2 Edge phases

- **`dep` edges** stay registered across deliveries.
  - A fire moves an edge to `fired` and invalidates or delivers (T9).
  - A delivered `dep` edge returns to `armed` with its new baseline in the
    same commit, unless its debtor is final; then it is removed.
- **`observe` edges** are persistent.
  - A fire delivers `(value, version)` to the host callback and sets
    `seen := version`.
  - A fire whose version is ≤ `seen` is a no-op, which rejects delayed
    duplicates.

### 4.3 Source kinds and host operations

Consuming operations always create `wait` edges, even inside computations.
They are never dependencies. All operations are atomic commits (D0).

| Kind | Operations |
|---|---|
| signal, cell | `write(X, v)` (T2), `track` (dep edge) |
| deferred | `deliver(X, v)` once: fires all `wait` edges and finalizes the deferred; `await` in a computation is a dep edge that is consumed at once if the deferred is final |
| mailbox | The default is rendezvous (zero buffered messages). `post(X, v)` attempts one delivery or enqueue (see [bounded communication](#bounded-communication)). `take(X)` is a wait edge; FIFO, each message is delivered to exactly one waiter atomically; cancelling a waiter removes it from the queue order; on a closed, empty mailbox `take` fails at once with `err ::closed` |
| semaphore | `semaphore(n)` starts with `n` permits and has maximum `n`. A successful `acquire(X)` consumes a permit and delivers `:acquired`. `release(X)` at maximum is refused. Otherwise it serves the first armed waiter or increments the permit count; cancelling a waiter removes it; on a closed semaphore without permits `acquire` fails at once with `err ::closed` |
| link | A once-cell of an async sequence (C0), owned by the root scope. Final once realized: with `[v next]` (`next` the next link's handle), `end` (nil) or a memoized error. Awaited like a deferred, never tracked. Created by `create-link` (a pull head: `[:create-link R L]` in a run, `[:create-link-top root L]` on the host; in a computation run a creation in its basis, adopted on re-entry with equal captures and initial state, the item then naming the adopted link). A pull link carries a realizer `[f s]`: demand on it while unrealized and without a realizer (T6, T22) creates and starts its realizer task in the root scope in one item `[:link-demand L K]`; at most one unfinished realizer per link. The realizer's completion (its T12 item) is followed by one item `[:link-realize L tag v N]`: `tag 1` creates the next pull link `N` with `[f s']` and realizes `L` with `[v N]`, `tag 0` realizes the end, `tag 2` memoizes the error `v` (`N = 0` for both). **Bounded retry (B3, 0.2):** once per link and world, a realizer that ends with the very `::forked` instance its own world injected into its run at that world's first turn (§8.1 dormant activation, recorded on the world's image of the run) realizes nothing: the link stays unrealized, the retry is marked with the world's id on that world's copy of the link, and, if `L` is demanded, a new `link-demand` follows in the same item, else at the next demand. The decision is taken at the realizer's T12 from the completing run before it retires, on the error path only. Every other error, including a `::forked` that was wrapped, forged, fork-local, inherited from another world's injection, or that of a fresh attempt, and a second injected one in the same world, is memoized with `tag 2`. A cancelled realizer (T21) realizes nothing (no item). A link that nothing reaches any more (no handle, no edge) is not realized. A push link has no realizer and is realized by its stream. **The end of `nil` (Q7):** coercing `nil` creates a fresh link of the current world realized as the end in its creation operation: `[:create-link R L]` (or `[:create-link-top root L]`) followed by `[:link-realize L 0 nil 0]`; no realizer ever starts (no T12). |
| stream | A producer with a tail link and optional capacity and read progress, owned per §5.2; its creation item also creates the first tail (ID = the stream's + 1). `append(X, v)` is one item `[:append X v T]`: it creates the new tail `T` and realizes the old one with `[v T]`; on a closed stream, or once the root scope is closed (a released world's cleanup finalizers), it is refused; no root-owned link is created after release. `close(X)` / `close(X, err)` is one item `[:close X tag v]` (tag 0 end, 2 error: any non-nil `err`, `false` included) that realizes the tail and closes `X`; on a closed stream it is refused. T16 (the owner's scope closes, Z#18) and, for a stream in a computation's basis, the computation's demotion (§3.3) realize the tail as `end` and close `X` inside that item. Not awaitable: readers hold positions (links). |
| router | `pub`'s row (§4.3 Routers): a control stream, topic streams made on demand, a FIFO of pending replies, a terminal push link `T`, and a worker task that owns the close obligation. Not awaitable and has no handle: the host holds `Router` values. `sub` returns a reply, a deferred only the router settles |

#### Bounded communication

**Mailbox.** Capacity is a nonnegative integer (default zero) or `:unbounded`.
A send serves a waiting receiver or enters the FIFO buffer if space
permits. Capacity zero permits only a direct handoff. With neither
possibility a task `put!` waits. A take consumes the oldest message,
admitting the next waiting sender if possible, or meets a sender directly.
A pending put returns `true` on admission and `false` on close. Close
leaves buffered messages available for takes. Cancelled waits leave the
queue without transferring a message.

**Selection.** A task `select!` supplies a nonempty vector of mailbox
takes and puts. The first ready arm in input order wins at registration.
Otherwise the arms wait together. A choice cannot rendezvous with itself.
Committing a winner claims that choice once and withdraws its siblings
atomically. The result is the zero-based arm index paired with the take
payload or put boolean. A selected closed, empty take raises `::closed`
with `:arm-index`. Cancellation withdraws the whole pending choice.

**Push stream.** Capacity is a positive integer (default 32) or `:unbounded`.
For the default `:backpressure :any` let `n` count accepted appends and `r` count the
furthest prefix read, both initially zero. An append needs `n - r < capacity`.
When full, a direct task `append!` waits. An accepted append returns
`true`. Closing refuses waiting appenders with `false`. A successful read
of element `i` (zero-based) sets `r = max(r, i + 1)` and admits waiting
appenders in order as space permits. Earlier links remain readable.
Progress and waits follow the world's fork cut.

With `:backpressure :subscribers` capacity must be finite. Keep a
high-water mark `h` and a read prefix `r_j` per active subscription.
Use `r = min(h, r_1, …, r_k)` in the admission rule. A join sets `h`
and the new prefix to `n`. Each successful delivery advances `h` by
maximum and, for a live subscription, its own prefix by maximum.
Replaying a retired subscription has no effect. A passive `position`
does not join. A subscriber and a passive reader at the same index share
a portable position name but have distinct links.

Retirement ends the subscriber's tail and removes its prefix. Scope
closure closes owned sources first. Refill follows the transition so
cancelled sibling writes cannot win. Membership follows the fork cut.
The executable credit model checks these prefixes separately. Full
World replay currently covers single-tail streams only.

The read counts at await-slot fill or enqueue of host delivery. Only
the winning `await-any` slot counts. Each `await-all` fill counts even if
the group fails later. Merely acquiring a position, end and error do not
advance the prefix. A derived reader's own successful source reads count.

**Host admission.** A host `post!` or `append!` attempts once. Full is a
refusal. The usual command statuses apply. `offer!` instead reports
`:accepted` or the refusal reason such as `:full` or `:closed`. When it
cannot decide immediately it returns `:busy` without submitting work.
`submit!` schedules one attempt and returns a host-local receipt. Deref
polls it (`:pending` or the outcome, rethrowing unexpected errors).
`on-receipt` calls its callback once outside the gate with the outcome
and a failure flag for unexpected errors. Forking does not copy a receipt
subscription. See [Backpressure](backpressure.md) for usage examples.

#### Routers (`pub`, `sub`)

`pub(src, topic-fn, {:multi?})` is an ordinary creation (H1; Rule 1 of
§5.0). `src` is `nil` (an empty source, which ends at once) or a position:
a handle operand checked, waited for and kind-checked after binding
(§5.0), anything else `::invalid :pub` at the call, as a `topic-fn` that
is not callable (`ifn?`: a keyword is accepted). In a body it runs inline in the slice's item; on the
host it is one item of the effective world `H` (its home), its seal
checked at the call (`::sealed`). Its value is an opaque `Router`: the
family, `H`'s clearable anchor, `H`'s ID and a cell `[state id carrier
t]`, `:pending` until the creation item moves it once, to `:published`
(R's ID, an allowance in R's generation, and R's `T`) or `:refused`.

- **Creation item** `[:router-create run R ctl T K S :running]`: the
  router row `R`; its control stream `ctl` and its topic streams, owned
  by `R` (in no scope's sources: no scope close ends them; §5.2); its
  terminal push link `T`, a root-scope link without a handle; its worker
  task `K`, whose private cursor is `ctl`'s head. `K` is owned by the
  current scope `S` (a task run, or the root scope on the host), with the
  obligation registered on `K` and in `S.oblig`; in a computation run by
  the computation (its basis, no scope entry): the worker is bound to that
  run, never adopted, and T11's cut cancels it (`:cancelled`), whether its
  creation lies in the suffix or in the retained prefix; every run makes
  its own router. Queued behind T21 the item is refused
  (`[:router-create 0 0 0 0 0 S :running]`, the `Router` `:refused`);
  behind a seal `R` is created terminal, `[:failed ::sealed]`, `T` settled
  with tag 2, no worker and no obligation (`[:router-create 0 R 0 T 0 S
  [:sealed o]]`; the model inserts `R`'s row before `T`'s, as in the
  ordinary creation).
- **`sub(Router, topic)`**, a constructing composite on its `Router`
  (§5.0): the lexical finalizer domain (B8), then a `Router`
  (`::invalid :sub`); its family against the effective world `E`
  (`:lineage`); a `:refused` one `::released`; pending: `:unbound` in a
  body, `E ≠ H` `:lineage`, a gate B7, a free caller waits (JVM; CLJS
  `::released` for a released `H`, else `:not-synchronous`); published:
  `R` must be inherited by `E` (`:lineage`). Then `E` admits it
  (`::released`, `::sealed`). The reply is a deferred of `E`, returned at
  once, a **read capability**: `deliver!` on it is refused `::invalid
  :reply` at the call (also while its item is queued), and an item that
  meets one refuses `:kind`; only the router settles it. The item
  `[:router-sub st R d decision]` (`st` the subscribing run's stamp, 0 on
  the host) decides on its own: `R` running, `[:enqueue e]` appends
  `e = [topic d]` to `ctl` and `d` to the pending FIFO; `R` terminal,
  `[:late a]` delivers a fresh alias `a` of `T`; behind a seal,
  `[:router-sub 0 R d [:sealed L o a]]` binds the reply to a fresh link `L`
  settled `o = ::sealed`, through its alias `a`; behind T21, or with `R`
  gone from `E.routers`, `[:router-sub 0 R 0 :refused]` refuses the reply. An admitted `sub` keeps its `Router`
  reachable until the item has decided.
- **Serving.** The worker reads `ctl` and the source in one `await-any`.
  A control element `[topic d]` is served FIFO (`d` must be the pending
  head) in one item `[:router-serve R d s p fresh?]`: the topic's stream
  `s` (made on its first `sub`, `fresh?`), a fresh position `p` at its
  tail delivered to `d`. The topic's key methods (user code) run before
  anything is made or written; a `sub` they made on the same router (the
  gate's own thread) is detected at the commit and fails the serve
  `::invalid :reentrant-sub`, which fails the router. A source element
  `v` is routed to the existing streams of `(topic-fn v)` (with
  `:multi?`, each topic of the returned collection), one `[:append]` each,
  so a routing that fails part-way keeps what it routed.
- **Outcome.** The worker's tagged catch stages `[:ended]` at the
  source's end and `[:failed o]` on a source error or a `topic-fn` throw
  (a `nil` or `false` throw included), read by its T12. The staging is one
  item `[:router-stage R tag o]` (tag 0 or 2); after the transition it
  does nothing.
- **The close obligation**, once per world copy, inside the transition
  that triggers it (no item of its own): (a) the worker's T12; (b) its
  T14 (`:cancelled`, also T11's cut and the cancellation of a kept owner
  by T21); (c) T16 of its scope, after the scope's tasks were cancelled,
  for an id still in `oblig` (ascending ID). In order: the state; the
  **tagged internal close** of `ctl`, then of the topic streams in
  ascending ID (`[0 nil]` or `[2 o]`; the tag is never inferred from `o`,
  so a CLJS `nil` throw stays a failure, unlike the public `close!`,
  which reads `nil` as the end); `T` realized with tag 0 or 2; in phase
  `:live`, a fresh alias of `T` to each pending reply, in FIFO order, and
  nothing in phase `:release` (T21's wind-down); the unregistration
  (`oblig`, the worker); then `R` keeps only its state and `T`. In every
  committed state (at item boundaries; inside a transition the worker's
  run may end before its obligation runs), while `R`'s obligation is
  registered its worker has a run that is not done, unless the world is
  unborn and the obligation is owed (below). An instance discarded by E4
  is excluded: its owed obligations are dropped unexecuted and its routers
  keep no worker run. Each router's worker is the task its creation
  allocates, so two routers with registered obligations have distinct
  workers (`formal/docs/readings.md` R-RT-9).
  **An unborn world executes no router obligation:** one raised while it is
  unborn by any trigger (T28 retiring a fork-local worker, T14 of a host
  `cancel-task!` on an owner rebound into the instance, T12, T16) is
  *owed*: `R` stays `:running` with its ID in the world's owed set. At
  the activation (S4) the owed obligations run first, `:cancelled` in
  phase `:live` in ascending router ID, before the pending savepoint
  fires; at the discard (E4) they are dropped unexecuted (no settle, no
  alias, no supply; T21's sweep does not run there). A `release-world`
  of an unborn instance is always its E4 discard, never T21. An
  activation whose pending savepoint is no longer armed (the run that
  took it was cancelled) is refused (`:missing`): the instance stays
  unborn and keeps what it owes. After the E4 commit the engine
  reclaims the discarded world's router graph physically (F3): its run
  rows, the scopes' obligation registrations and the router index are
  dropped, each worker it created leaves its owner scope's tasks and
  drops its body, and each `Router` of the world loses its strong path
  to `T`, the worker and the scope (its cell's pin on `T` included). A
  held `Router`, reply or world reaches none of that work; a `sub` on
  such a `Router` stays refused with `::released`, and a pending reply
  reads `::released` like any deferred of a released world. A T19 that
  reaches the released world afterwards is refused inside its item. Verify journals record each
  executed obligation as **supply** on the outermost item that contains
  its trigger (`{R {:tag :outcome :aliases}}`): T28's `[:retire-local]`,
  T21's `[:release-world]` and an activation's `[:resource-fire]` carry
  those they run.
- **Lifetime.** A `Router` has no `release!`; dropping the last one ends
  `R`'s generation (T19, a collection action queued in `H`). A late `sub`
  on a held terminal `Router` is served through `W.routers` with an alias
  of `T`, which outlives `R`. A fork copies `routers` by value and each
  world resolves its own copy of `R` (its own worker, streams and
  pending replies); a live descendant of a released `H` keeps serving its
  copy. T21 revokes the world's count on the generation, and the world's
  finish clears its `routers`.

**Operation by kind.** Awaiting a signal or cell
reads its current value in T6. A computation records a dependency. A task
takes a snapshot and its transient wait member goes away on resume.
Delivering a deferred fires its waiters and finalizes it. No computation
could have consumed its undelivered value, so delivery starts no marking
pass. Writing a closed signal or cell, posting to a closed mailbox, and
releasing a permit on a closed semaphore are refused, as are a second
delivery (`:final`), a release at the maximum (`:over-release`) and an
append to or close of a closed stream (`:closed`).

`track` applies to signals and cells only. Tracking a closed signal or cell
in a current computation delivers its final value once and consumes its dep
edge in the same commit.
`await` on a mailbox is `take`. `await` on a semaphore, `await-all` or
`await-any` with a mailbox or semaphore member, and `track` on any other
kind fail the effect with `err` (no commit). The host read of a mailbox or
semaphore (T22) is refused.

An empty `await-any` has no possible winner and fails the effect. Pinning
admits a computation, task or source. A host operation on the wrong kind
throws at the call when the handle is bound. If the handle's creation is
still queued, its kind is checked when the item runs.

**Handle admission.** Every operation on a handle checks, in this order,
before it reads the handle's mutable cell: the operand is a handle; then
its family, fixed data read without the gate, against the family of the
world the operation acts on (the running body's world; the world
`in-world` names; for kind inspection, the current world; outside a body
an operation acts on the handle's own world); then the cell. This holds
for commands and invocation (`(d v)`, `(mb v)`), IAtom interop, host
reads and callbacks, body effects (`await`, `track`, `take!`,
`acquire!`), `world-ref`, `in-world`, `release!`, pins and watches. A
handle of another family fails `::invalid :lineage`, live or released,
whatever its kind. Within its family the cell decides: a released handle
fails `::released` (a second `release!` does nothing, also after its world
completed), then the kind of a bound row. The fork-cut relation within
one family is decided by the operation (for a command, in its item).

**Commands.** `write!`, `post!`, `deliver!`, `append!`, `close!`, `rerun!`,
`release-permit!`, `activate!` and `detach!` are commands: one host item
each. Admission (handle admission above, a released world, a sealed world,
the B7 domain) is checked at the call and throws; nothing was submitted.
The decision is made under the gate, and the call returns what it
observed of it:
- `true`: the item committed during this call;
- `false`: it was refused during this call, with no state change and a
  refused journal entry carrying its reason;
- `nil`: submitted, but this call observed no decision. Another drainer may
  already have decided it, or the caller's bounded turn ended on older
  work. A caller never resubmits because it saw `nil`: two racing
  `deliver!` calls may both see `nil`, and exactly one delivery commits.

A command issued while its thread holds the target world's gate runs
inline, ahead of every queued item (including items that thread queued
earlier), and always returns `true` or `false`, unless its operand is
pending (§5.0, unbound handles): it is then appended behind the creation
and returns its queued value. A caller that needs the
outcome chooses confirmation at submission: it submits the command once
from an item of the target world (`send-world!`, addressing the handle with
`in-world`), where it decides inline. `host-call!` gives the same on a JVM
host thread and on an inline CLJS world without a backlog. Handle interop
keeps its contracts: `(d v)` returns `deliver!`'s status; `reset!`/`swap!`
return the value. `reset!` does not wait for its decision: a refusal
decided during the call throws the condition of its reason (`::released`,
`::sealed`, `::closed`, or `::invalid` with the reason), and a queued
`reset!` returns the value and is decided as `write!` is (journaled only).
On the JVM `swap!` returns the new value, so its caller waits for the
decision (as `host-call!`): it throws any refusal, decided inline or by
another drainer while it waits, and that refusal is journaled once. On
CLJS `swap!` needs a synchronous answer: on a world that is not inline it
is refused before submission (`::invalid :not-synchronous`). A probe
refusal or a closed source is decided before the updater runs; after it,
the write is decided on the probe's operand against the world as the
updater left it (an updater that sealed or released the world refuses the
write). An updater that throws aborts the command: no commit, no refusal.
`compare-and-set!` returns false on any refusal.

**Conditional writes.** JVM `compare-and-set!` and `swap-await!`'s
versioned write are one host item each: the probe and refusal order below,
the open check, then a comparison on the probe's read-only view of the
validated row (`identical?` to the expected value; equal to the
snapshot's version), which acquires no alias and makes no copy-on-write
image, and T2 on the validated row only on success. A failed comparison
changes no version, deltas, observers or watches. It is journaled as the
projected diagnostic `[:cas-stale s v]`, the row and the version the
comparison read, with the probe's fields: neither accepted nor refused,
skipped by replay without re-syncing. A refusal follows the two replay
classes below. At every lifecycle boundary a conditional write decides
the world-shut check as the unconditional write it stands in for
(`write!`, `reset!`, `swap!`): from the host a seal landing between
admission and decision refuses it, so `compare-and-set!` (identity
semantics, true only when it committed) gives false although the expected
object still matches; in a run's own slice a seal does not refuse it
(§9), and after T21 the cleanup exception applies (Z#40).
CLJS handles implement no `compare-and-set!`. `swap-await!` reads a
`[value version]` snapshot of its source inline in its task's slice (no
effect, dependency edge or reply cell), after the kind check at the call
and `swap!`'s preflight under the gate (the probe and the open check), so
`f` never runs on a wrong kind or a closed source. It awaits `f`, then
writes if the version is unchanged: a stale attempt reruns `f`, a refusal
(a close during the await: `::closed`; a released handle or a row outside
the lineage) fails the task with its condition and never reruns `f`. A
seal during the await does not refuse the write: it is the task's own. A task copied into a fork compares against the
fork's version.

*The probe.* The item examines its operand once, without side effects: no
alias, no copy, no throw. It reads the cell's row pointer and released slot
together under the cell's monitor (the monitor `release!` takes for its
flip), then, under the gate, resolves lineage and the row through the
world's read-only view. The snapshot is the command's linearization point
against `release!`: a flip before it refuses the command, a flip after it
does not. An accepted command materializes the validated row and commits;
it never consults the handle again and acquires no alias. The first
failing check is the reason:
1. world shut: `:released` (T21 landed while the item was queued) or
   `:sealed`, skipped in a run's own cleanup slice after T21 (Z#40) for
   `write!` (including its interop and conditional forms `reset!`,
   `swap!`, `compare-and-set!` and `swap-await!`'s write), `post!`,
   `deliver!`, `close!` and `release-permit!` only;
2. `:released-handle`: the handle was released;
3. `:unbound`: the handle's creation was refused or has not committed in
   this world;
4. `:lineage`: the row is not in this world's lineage;
5. `:removed`: Rule R removed the row;
6. `:kind`: a handle pending at admission bound to a row of another kind;
7. the command's own state: `write!`/`post!` on a closed source
   (`:closed`), `deliver!` on a final deferred (`:final`), `append!` and
   `close!` on a closed stream (`:closed`), `release-permit!` on a closed
   semaphore (`:closed`) or at its maximum (`:over-release`), `detach!` of
   a done task, into a closed scope, into a cycle or against the
   fork-local rule (`:done`, `:scope`, `:closed`, `:owner`, `:cycle`,
   `:fork-local`), `activate!` of a world that is not unborn, was released
   or lost its pending resource (`:born`, `:released`, `:missing`). `rerun!`
   has no own-state refusal and commits even when an invalidation is
   pending.

Reasons 2 to 4 are handle-local: the row model would accept the operation,
so they are journaled as diagnostics `[:refused-local item reason hid stamp
evidence]` that replay skips without re-syncing. With verification on,
every handle has an identity, the flip and the snapshot take a stamp from
one per-family counter inside the cell monitor, the flip records
`[:h-release hid stamp]`, a binding records `[:h-bind hid stamp creator
row]`, and an accepted command carries `:probe [hid stamp [creator row]]`
on its entry. The records belong to the handle's family, not its world,
so one written by another thread after the world completed is kept. The
oracle checks these in a separate pass: no commit after its handle's
flip, a `:released-handle` refusal above a flip, an `:unbound` refusal
before the probed handle's own binding (an alias is bound after its
creation's handle), a `:lineage` refusal of a row the
fork cuts do not inherit. The other reasons are ordinary refused items
checked by the model.

**Callbacks.** A registration (`value-async`, `demand!`, `observe!`,
`on-complete`, `on-joined`, `observe-close!`, `on-revision`) has a claim
flag. Every delivery path claims it immediately before invoking the
callback, and the claim is the start point; withdrawal clears it at once.
After a withdrawal returns no new claim succeeds; a claim won before it
(the in-flight winner) may still run its callback. One-shot registrations
deliver at most once, exactly once when never withdrawn and the outcome
occurs; `observe!` coalesces to the newest pending value per delivery. A
release racing a registration is decided at the calling-thread boundary:
if the calling thread itself observes the release during the call (at
admission, or running its own item), the call throws `::released` and no
callback runs; otherwise the call returns normally and the callback gets
`(cb ::released true)`. `demand!` routes it to `:on-error`.

**Draining a closed source.** A current run can still take a
remaining message or acquire a remaining permit. Once the closed source is
empty, the committed take item delivers `err ::closed` and leaves no wait edge.

**Links and forks (C0).** A link is a row: a fork copies it with the
world, so an element is realized at most once per world. A realizer that
was running at the fork continues in both worlds, and in the fork it gets
`::forked` where its run waited on a physical resource (then it restarts
once, as above; the step re-executes from its start, so effects it issued
before its park repeat: a step must be replay-safe up to its first
resource park). Where the cut falls relative to the injection decides the
outcome: a fork cut while the resource is still armed makes its own
injection (eligible there); one cut after the parent world fired it but
before the step completed inherits that world's queued delivery, whose
record names the other world: terminal there. A derived reader awaiting a
link whose `::forked` became terminal sees that error and memoizes it.
Links are not part of a mergeable fork's basis (L12); a stream
the fork appended to is, so such a merge is refused (stream merge: C2). A
link carries `[stream-id index]` for portable positions (C3): an explicit
`:id` as given, else an opaque automatic id of a reserved type (the
family's number and the head's row id; refused as an explicit `:id`).

**Offload.** `offload(f)` arms a resource `Z` that runs the plain function
`f` on a host executor, outside every world, and parks the run on a `wait`
edge.
- When `f` returns or throws, an ingress item fires the edge.
- Cancelling the run interrupts `f` on a best-effort basis.
- `Z` is joined when `f` has actually returned.
- `f` must not call into the world synchronously. It may enqueue ingress.

**External operations.** Arming `external(f)` parks the run. After
the commit the engine calls `f` under the gate with a one-shot completion
callback. Registration must be finite and nonblocking. The callback accepts
a value or error, fires the resource and acknowledges it, including after
world release. If registration supplies a cancel function, cancellation
calls it under the gate. A reply of `:joined` acknowledges physical exit
immediately. Otherwise acknowledgement waits for completion and the
cancelled run drops the value. Only the registering world owns this physical
controller. A child inherits a dormant descriptor (§8.1).

**`await-op` (C1).** `(await-op op)` runs a partial-cps op `(fn [resolve
reject])` as a resource of kind `op`, started on the world's executor after
the gate, with the run's bindings (B10) and the originating world.
- Start and cancel are arbitrated atomically: cancelled before it started, it
  never starts and is acknowledged at once.
- During start the op registers cancel hooks (`on-cancel!`); a registration
  after cancellation runs at once. Cancel runs each committed hook once, on the
  executor, or on the dispatching thread when its submission fails (§5.0).
- The first `resolve`/`reject` fires the resource (T18). It is acknowledged
  (T15) only when start has returned, every committed hook has returned and the
  op settled. Adapter precondition: settle only after the op's own host work
  has finished.
- Acknowledgement and cancellation contend on the op's controller. Once the
  op is physically done (start returned, every committed hook returned, the op
  settled), the acknowledgement is claimed and a later cancellation commits no
  hook. A cancellation that commits its hooks first holds the claim back until
  they return. An adapter's hook therefore never starts after the claim.
- With `{:join-before-resume? true}`, settlement records the first result.
  Once the operation physically joins, a single engine item fires T18 and
  acknowledges T15 before the continuation runs. Cancellation still wins
  against an armed wait. Store views and writes use this mode so an
  immediate savepoint can be consumed under S6, even when an operation
  resolved synchronously during start.
- `{:detach? true}`: cancel acknowledges at once and later results are dropped.

**`idle?` (C1).** A host snapshot: nothing runnable, no cleanup queued, no
outstanding resource in any phase, nothing dormant, no queued ingress. Parked
runs may remain; idle is not completion.

**Joining a task.** A task completes when it has a result,
its run has retired, and its run scope has been removed or never
materialized. Scope completion follows removal of the scope. This includes
the counted forks of the task's scopes (§8.1 F2). Computations created by
the task, and work those computations own, are joined at world completion.
`on-joined` takes a task handle in its target world and invokes the callback
once after the gate when the task completes, or when its world completes
(including an abandoned unborn instance). The target world is read once at
the call; its item answers a completed world before resolving the handle,
so a join queued behind the world's release is delivered even when the
task's creation was refused. A join whose task creation was refused (T21
ahead of the creating item), queued or called afterwards, is delivered at
the world's completion; a join on a pending handle from a holder of the
home world's gate is appended behind the creation (§5.0). The caller may
withdraw.
`await-joined` is the blocking JVM host form. These joins are admitted after
release, allocate no engine row, edge, handle or id, and do not travel to
the child at a fork.

### 4.4 Track intervals (R#22, W#12)

Each `track` *site* in a run (identified by `at`) has its own edge, with
`baseline = (value, version)`: the state its creditor last observed there.

- **First track at a site:** the edge is created with the current state as
  baseline. The creditor receives a shallow `Interval` with no old endpoint,
  `new = value` and `deltas = nil`. A task snapshot likewise has no baseline.
  The accessor returns nil for an absent old endpoint. Presence is independent
  of the endpoint, so an observed nil remains a baseline.
- **Delivery after a fire:** the creditor receives
  `⟨old = baseline.value, new = current value, deltas⟩`. The baseline is then
  advanced.
- **Re-entry (T11):** T11 moves the baselines of removed suffix edges into
  `C.adoption.baselines`, which keep retaining their debtors, so a
  suffix debtor stays cached until the new run awaits it again or
  completes without it. A suffix site that the new run tracks again
  consumes its entry; otherwise it is a first track. The map is discarded
  together with the adoption basis. It is bounded by the number of suffix
  edges.
- **Interval baseline:** a delivered interval has an old endpoint exactly
  when its site has received an earlier state of the source. A `dep` member
  that was wired but never delivered (a read in a stale run, which T7 wires
  as T6; a losing member of `any`) records the source's state as its edge
  baseline, but its site has not received it: a T11 resume at that edge, or
  a read that consumes its adoption entry, delivers no old endpoint and
  unknown deltas, as a first track. A re-awaited site keeps the state it
  last received.
- **Deltas:** `deltas` concatenates the recorded shallow operations in source
  version order, from the last observed version through this read. A first
  read, a gap due to truncation, or a replacement without recorded operations
  yields unknown deltas (`nil`). An empty vector certifies no change only
  when both endpoints are equal and the baseline is present.
- **Explicit updates:** `swap-deltas!` requires a two-element vector
  `[new ops]` with `ops` nil or a vector. Operations are opaque to the
  engine: it checks only this shape. Supplying them promises the shape
  premise below: `(reduce apply-delta old ops)` yields `new` itself, up to
  the collection types later deltas address, not merely a value `=` to
  `new`. `swap-deltas!` and `swap-changed!` run `swap!`'s preflight
  (§4.3) before the updater: on a closed source they throw `::closed` and
  the updater never runs; a write refused after it throws its condition.
  An invalid result leaves the outer write's value, version and log
  intact; writes the updater made itself stay committed. The
  updater runs inline in the world; if it writes the same source itself,
  its operations describe a value the update does not replace, so the
  update records unknown deltas (and, as `swap!`, replaces the nested
  write's value).
- **Shallow vocabulary:** `apply-delta` applies `:add`, `:remove`,
  `:update` and `:replace` and a top-level vector `:move`. Paths are
  vectors and apply at the parent `(get-in coll (pop path))`. A vector
  parent takes `:add` at an integer `k >= 0` (`k >= count` appends) and
  `:remove`/`:update` at `0 <= k < count`; a map parent takes any key; a set
  parent takes `:add` and `:remove` of the element. The empty path adds to
  a vector or set, empties a collection that has an empty value (a record
  or map entry refuses), or replaces the value. `:add`, `:update` and
  `:replace` require `:value` (nil is a value). A longer
  path needs every intermediate key present (a map containing it, a vector
  index in range); the single-level rule then applies at the parent.
  Anything else throws `::sp/invalid {:reason :delta :op op}` before any
  change. A wrapper applies through its own operations.
- **Advisory intervals:** deltas are claims. Shallow deltas from
  `swap-deltas!` and in manual intervals can be false even on an interval
  `track` delivered; an equality check after application catches wrong
  values, not wrong shapes, and typed deltas are verified the same way
  (application, then equality). Transforms give `TypedInterval` values
  describing the supplied endpoints, without provenance. Before using a
  shortcut, a consumer must have seen the old endpoint, match its version
  when supplied, match the algebra and check that the delta is valid. If a
  check fails, recompute from the new endpoint and update the consumer's
  baseline.
- **Junctions:** an `Interval` that `track` delivers to a computation
  carries a private token, the delivering world's `[family source world]`,
  excluded from equality, lookup and printing; `commit` keeps it. A task's
  `track` snapshot has no baseline, version or token. `merge-intervals` and the
  shortcut of `as-interval-with-old` carry known deltas across a junction
  only if the tokens agree (both absent, or equal) and the junction is
  either identical (`identical?` endpoints) or authoritative (one token,
  both versions known and equal). Within one world a source's history is
  linear, so one token and one version denote one row state; a fork has its
  own world id. Otherwise `merge-intervals` yields unknown deltas (with the
  first baseline, the last endpoint and version and the second leg's
  token; unknown is absorbing) and `as-interval-with-old` diffs or
  replaces, without a token (a typed fallback is a scalar replace, or
  unknown deltas under another algebra, so that its deltas replay to the
  new endpoint itself). A track edge's old endpoint is the value it
  delivered last, so successive deliveries meet identically.
- **Delta log:** a source keeps its log back to the oldest armed baseline,
  truncated at a constant bound `B`. A truncated range yields `nil`.

### 4.5 Coherence and scheduling (R#6, V#1, V#2, W#1, W#7)

1. **Mark.** In the same commit as a write to `X`:
   - every `dep` edge on `X` fires (T9), and every `observe` edge on `X`
     delivers (§4.2, Z#9);
   - for every computation whose `dep` edge on `X` fires (it was armed),
     and every computation reachable from those through `dep` edges, each
     in-edge from a computation that is being marked is set
     `marked := true`. Each such edge increments its creditor's `pending`.
     A fired (unarmed) edge on `X` starts no marking.
2. **Settle.** When a computation `D` settles, each marked out-edge of `D`
   is unmarked and decrements its creditor's `pending`. `D` settles when it
   becomes `live` or idle, or is removed. The formal model settles on
   coherent results and omits settlement on demotion and removal. Whether
   those transitions produce equivalent observable behavior is open
   ([model reading B5](../formal/docs/readings.md)).
   - **Version check:** before unmarking an armed `dep` out-edge,
     compare the version it last consumed with `D.version`. Fire the edge
     (T9) if the versions differ or it has never consumed a version.
     Observers receive the new version according to §4.2.
   - **Delivery:** regardless of version, an out-edge that is an unfilled
     member of an activation of its creditor's current run is delivered
     (T9), since that run is waiting for `D`'s coherent result. It is not an
     invalidation.
   - **Unchanged:** `D` reached `pending = 0` with `done-epoch = epoch`.
     A current run that has not completed does not count. It becomes `live`
     again without running. The same version check applies. For example,
     `D` may have completed with a changed value while pending, and only
     now be able to deliver that version to a creditor.
3. **Invalidation is an epoch step.** A `dep` fire into `C` that is not a
   delivery (T9) sets `C.epoch += 1`. This happens per fire, so two sites
   fired in one commit add 2. Epochs are only compared for equality, and
   T3's epoch step is this same step for the rerun-source fire, not a
   second one. This makes `C`'s current run stale and
   `C` `needs-run`. A delivery into an activation of a current run does not
   change the epoch.
4. **Stale runs cannot consume or publish (W#1, I13).**
   - Currency is checked at delivery, including a settled member at wiring. A stale run parks with its slots unfilled. Each armed, settled dep member fires once as an invalidation and remains available for T11. A consuming read leaves the value or permit available.
   - A completion by a stale run does not set the result. The run is
     retired (T12).
   - A stale run is cancelled when its replacement starts (T11).
   - A replacement publishes only if it is still current at completion, including after cut-induced invalidations.
5. **Dirty results are unavailable.** A computation's result is consumed
   only when it is `live`. Awaiting a computation that is not `live` parks
   the creditor's activation, and the T6 fast path does not apply.
6. **Blocked.** *Blocked* is the least predicate, an inductive
   `Reach`, such that an entity `D` (a computation or a task) is blocked when
   its current run is parked, and every member edge of its activation has
   one of these debtors:
   - a source;
   - a resource, offload or external wait;
   - a blocked computation or task.

   Because it is a least fixpoint, a cyclic wait among tasks is a user
   deadlock, not "blocked". No rank is needed. The predicate and its
   propagation have no depth bound. The engine switches to an exact
   iterative walk at depth 64.
7. **Eligibility (Q11).** A `needs-run` computation `C` is *eligible* when
   every dirty computation debtor of `C` is either settled or blocked.
   - When every dirty debtor is settled, this is topological order, and no
     run is wasted.
   - With a blocked debtor, `C` runs its coherent prefix. It then parks at
     its first await of a dirty debtor (rule 5).
   - A parked run is not re-admitted until one of its activation's edges
     fires, so an unchanged prefix never repeats.

---

## 5. Host ingress and transitions (layer 1)

### 5.0 Host ingress (D0)

- **H1 – enqueue.** Every host operation is an ingress item on the world's
  MPSC queue. This covers `write`, `deliver`, `post`, `spawn`, `observe`,
  handle drops, resource fires and acknowledgements, and cross-world
  deliveries. Enqueueing never waits for the world.
  - **Nested same-world operations.** A host operation of `W` issued from
    inside a host item of `W` runs in that item (the held-gate path). A
    host `fork!` of `W` from inside a host item of `W` thus commits in that
    item: the fork's world cut and the item's host work before it lie at one
    point of `W`'s slice history. With the default owner, the child is
    handed off after `W`'s gate is released, never under it (§8.1 F7); a
    fork with another owner keeps its caller-side handoff.
  - **`send-world!` always enqueues,** also to the world being processed:
    issued from inside an item, callback or slice of `W`, its function runs
    later as an ingress item of `W`, never in the current one (the DOM
    mount's flush relies on this).
  - **Unbound handles.** A creation's handle is unbound only while its
    item is queued in its home world's ingress or being processed: a
    top-level creation runs its item before it returns or appends it at the
    call; only the drain is deferred. Nothing on such a handle runs inline.
    Its binding state is read from the handle's own cell: *bound* (a row),
    *pending* (no row, the creation not refused; including an alias whose
    registry is published but whose cell is not filled yet: its creating
    item is still binding it), *refused* (the creation was refused, only by T21:
    for good). Operations are checked in this order, before any probe,
    journal entry or allocation: a handle, its family (`:lineage`), the
    handle object not let go (`::released`), the creation not refused
    (`::released`; `resolve-ref` and `in-world` follow their own order,
    below; a command keeps its probe path and is refused in its
    item with the `:unbound` reason and the creation's `:refused`
    evidence; `on-joined` joins at the world's completion), then, pending:
    - a running body or slice is refused `::invalid` with reason
      `:unbound` (the creating item cannot run before the slice yields),
      except the blocking reads `value`, `deref` and `await-joined`, which
      keep their B7;
    - an operation whose world is not the handle's home (a creation or
      composite in another world, an explicit-world derivation) is
      `:lineage`: that world can never inherit the row;
    - a **command** (`write!`, `reset!`, `deliver!`, `post!`,
      `release-permit!`, `append!`, `close!`, an invocation, `rerun!`,
      `cancel-task!`, `detach-to!`, `unpin!`) or a **callback
      registration** (`value-async`, `observe!`, `pin!`, `on-joined`,
      `render!`) from a holder of the home world's gate (an item or a
      callback) is appended to that world's ingress, behind the creation,
      and returns what it returns without inline turns (H2); from any other
      thread it already queues behind the creation. An invocation of an
      alias whose kind is not known yet is one command whose item delivers
      or posts by the bound row's kind. A registration resolves its
      operand once, in its item: refused or let go meanwhile, its callback
      gets `::released` once (thrown instead to a caller whose own call
      runs the item); a queued `pin!` is then dropped, `unpin!` and
      `cancel-task!` do nothing. A registration withdrawn before its item
      runs installs nothing: no edge, no join subscription, none under the
      world's completion;
    - a **synchronous value** (`value`, `deref`, `position`, `ready?`,
      `position-id`, `permits`, `fork-local?`, `owned-task?`, `swap!`, `swap-deltas!`,
      `swap-changed!`, `compareAndSet`, the watches; unary `sequence` of an
      alias whose kind is not known yet; `dom.router/start!`) or a
      **constructing composite** (the sequence functions, `parallel`,
      `race`, `timeout`, `attempt`, `absolve`, `accumulate`, `swap-await!`,
      `pub`, `sub`, and the internal rate operators `debounce`, `throttle`,
      `sample` and `relieve`, `^:no-doc` in `combinators` and not public in
      0.2) needs the creating item now: a
      thread holding any gate is refused B7 (`::invalid :host-call`); a
      free thread waits, on the JVM, for a host item of the home queued
      behind the creation (work that waits so is subject to the capacity
      contract below; an offload function must not), and on CLJS gets
      `::released` for a released home, else `:not-synchronous` for a world
      that is not inline or a turn that misses the item, nothing allocated.
      A composite checks every user operand, then waits, then checks their
      kinds, before it converts, tags or allocates anything; what it makes
      itself (a timer, a tagged or lockstep position) is made in its world
      ahead of the work that reads it, inline or earlier in that world's
      item order. A collection given as one sequence source is data.
    `render!` is a registration: its root is checked against the requested
    world, and that world admitted for an observation (`::sealed`,
    `::released` also from its own cleanup slice), before anything is
    allocated, and its observation is registered in that world. `start!`
    checks its signal in the order above at entry, decides its initial
    write in one item of the signal's home, and installs its listener only
    after that write. `world-ref`, `in-world`, `resolve-ref`, `release!` and
    unary `sequence` of a position (queued or not: the position itself)
    take a pending handle without waiting; `release!` lets go of a refused
    one too, also after its home completed. `resolve-ref` and `in-world`
    are derivations with a fixed order of their own: the family
    (`:lineage`); for `in-world`, the handle object not let go
    (`::released`); the lineage (`:lineage`: a bound row must be one the
    destination created or inherited, and a pending creation resolves only
    in its creating world); the destination's liveness (`::released`, except
    in a run's own slice of the destination: a finalizer in its own released
    world still derives while the world's metadata is open, Z#40); then the
    creation not refused (`::released`). So `in-world` of a refused
    handle, or `resolve-ref` of its ref, from a world other than the
    creating one is `:lineage`, and in the released creating world it is
    `::released` (`engine_followups_test/a-pending-ref-resolves-in-a-fixed-order`). A queued item whose operand's creation
    was refused, or whose handle was let go, before it ran is decided in
    its item as above; no composite is ever queued on a pending operand.
- **Effective world.** An operation that does not name its world acts in
  `current-world`: the slice's world inside a body, else the bound
  `*world*`, else the world whose gate the thread holds (a host item or a
  callback), else the process-wide default world set with
  `set-default-world!` (held until replaced or cleared with nil; releasing
  it is the caller's). The default comes last, so a callback of another world
  still creates in that world, and `(with-world nil …)` does not opt out of
  it. Operations on a handle that fall back to the handle's own world when
  the caller selected none (kind inspection, unary `sequence`, `sub`'s
  admission) keep that fallback: the default never replaces it. A composite that
  creates in the default world checks its operands against that world. This covers `signal`, `mailbox`, `semaphore`, `deferred`,
  `stream` (whose one-argument form takes a world or the options, decided
  by `world?`), `spin`, `task`, the host path of `aseq` and of `(sequence
  nil)`, `atom`, `pub`, and the origin of `close-world!`. A creation is an
  item of the selected world (H1), never a synchronous call into it, so a
  callback under one world's gate can create in another; `pub` included
  (its `Router` is pending until its item runs, §4.3). The refusal of a missing or wrong world and
  the B7 refusal of a synchronous call name the target (else the bound,
  else, when no world is processed, the default) world's id as `:world` and, when it differs, the processed world's id as
  `:processing`.
- **H2 – bounded combining.** After enqueueing, the host thread
  *tries* to take the gate.
  - **It wins:** it processes work from the head of the queue, at most a
    constant budget of it, counting both ingress items and slices.
    With nothing queued, its own item runs first. With older items queued,
    its item is appended behind them: the budget starts at the queue head,
    and the caller's own item can remain queued after its turn; it then runs
    with queued-result semantics (its throw is reported, Z#78). Host
    callbacks (H3) count against the same budget, one unit each, so a
    callback that writes a source it observes still lets the turn end. Each
    slice is finite by B9. A turn may also end early, after a time slice,
    checked between units, callbacks included. A batch of callbacks is thus
    split at a callback boundary when the budget or the time slice runs
    out: its rest runs in order, before any later callback, but the next
    turn's items and slices may commit first. If work remains, it schedules
    the world's drainer on the world's executor and releases the gate.
  - **Service within a world.** Queued host items keep FIFO order. When
    a queued item competes with pending internal work and no reservation
    exists, the gate holder reserves one unit at the tail of the queue
    before running that item. Later arrivals queue behind the reservation,
    which survives a turn boundary.
    At that position the drainer checks eligibility again. It may run
    one internal step or spend the unit on an empty check. The reservation
    belongs to the world. A fork or savepoint instance starts without it.
    - For example, a queued cancellation ahead of that position can
      suppress a pending start. One behind it can arrive before the body
      runs and still take effect after the body. The cancellation commits
      at T14. The same ordering applies to writes, forks and release.
      H1's held-gate operations, first entry (T28), activation (E4) and
      callback delivery (H3) retain their own rules.
    - Given continued service of ordinary units and finite steps, every
      continuously pending internal queue gets service. Each reservation
      has finitely many items ahead of it. Inherited waits form a finite
      prefix, then the implementation rotates across cleanup, task starts,
      resumptions and ready computations. Applications may rely on progress,
      but the order among eligible internal queues is unspecified. This
      gives no latency bound or guarantee of convergence (L2, L5).
    - To see progress, fix a continuously nonempty queue. At ordinary
      selections, count inherited waits, cyclic distance from the cursor
      to that queue, whether a reservation is missing (1 or 0), and items
      ahead of the reservation (0 if absent). Before service this tuple
      decreases lexicographically. A competing host item installs the
      reservation or shortens its prefix. An internal step consumes a
      wait or advances the cursor without skipping the chosen queue.
      New arrivals cannot extend an existing prefix.
  - **Inline is optional,** per world and per JVM host thread. A
    world created with `:inline? false` runs no user slice on host threads;
    it suits UI threads. A JVM thread inside `without-inline-turns` that
    holds no gate does the same for its own operations.
    Such an operation is enqueued, handed to the world's drainer and returns
    without waiting for its item: it has queued-result semantics, the ones
    of a non-inline world.
    - **Condition:** this keeps turns off the caller because the world's
      executor runs handoffs asynchronously (the executor contract, Handoff
      below); an executor that refuses them gets the fallback runner.
    - **A thread inside a gate** (a slice, an item or a callback) ignores the
      setting: H1's held-gate path, H3's callback delivery, H4's
      cross-world routing and B7 are unchanged. The setting is the thread's,
      not a dynamic binding, so it never reaches a slice (B10).
    - **Return and commit are independent.** The call returns without
      waiting for the item. The item may commit before the call returns (an
      asynchronous drainer, or an inline caller of the same world, processes
      it) or after.
    - **What an opted-in caller observes:**
      - a bare `gated`/`host!` item returns no value and throws nothing to
        its caller; its throw is reported by the processing thread;
      - commands (`write!`, `reset!`, `deliver!`, `post!`, `cancel-task!`,
        `release!`) return as on a non-inline world without waiting for the
        item. `reset!` returns the supplied value and `write!` returns `nil`;
      - `value-async` and `observe!` return their withdrawal fn without
        waiting for the registration; a withdrawal queues after it (FIFO);
      - a creation (`task`, `task-with`, a source) returns a handle that stays
        unbound until its item commits;
      - `release-world!` returns nil without waiting for the release;
      - a `host-call!` client (`swap!`, `get-in-world`, `fork!`, `consume!`,
        ...) waits for the reply as before, but an interrupt now ends the
        wait also for an uncontended item; that item still runs later and
        may succeed or fail, unreported to the caller. A host fork schedules
        the child's inherited work from its own item, so an abandoned reply
        does not strand it;
      - a moved host item function (a `swap!` fn, a `send-world!` fn) runs
        under the drainer's dynamic bindings, not the caller's; bodies are
        unaffected, since creation captures the caller's frame (B10).
    - **Release (T21) and queued items.** Ingress checks the release when it
      admits an operation: once T21 has committed, a host operation is
      refused at the call with `::released` (internal items, such as
      acknowledgements and terminal subscriptions, are still accepted). An
      item admitted before T21 commits but processed after it is not refused
      by ingress; each operation decides when its item runs:
      - source changes (`write!`, `deliver!`, `post!`, `release!`,
        `append!`) and creations are refused in the item: no state
        change, a refused log entry, a creation's handle stays unbound;
      - a pin or observation creates no root. A refusal still in its
        caller's frame throws to that caller. An observation revoked on
        another thread or after return delivers `::released` to its
        callback, and a revoked pin is dropped. Neither revocation logs
        an item. A queued `value-async` delivers `::released` to
        its callback;
      - a queued registration, `unpin!` or `cancel-task!` whose operand's
        creation was refused, or whose handle object was let go, before
        the item ran resolves it once in the item (§5.0): a registration's
        callback gets `::released` once (thrown to a caller whose own call
        runs the item), a pin is dropped, `unpin!` and `cancel-task!` do
        nothing, and `on-joined` is delivered at the world's completion;
      - world-state operations (`swap-world!`, `assoc-in-world!`, ...) and
        the functions of bare `host!`/`host-call!`/`send-world!` items run.
      An opted-in caller reaches this case more often, because its items
      wait in the queue.
    - Inline callers of the same world may still process an opted-in
      caller's items in their budget. No transition changes: an opted-in
      operation can only choose another legal commit order (the drainer's
      instead of the caller's).
  - **Collection actions never drain a world.** A host collection callback
    (a JVM Cleaner action, a JS FinalizationRegistry callback) never runs a
    world turn, user code or an application executor. It may perform
    bounded internal metadata mutation (the exception below); any other work
    it requests as an ingress action, and the item keeps its own admission
    rules: T19 is a host item, refused after release; S7's item is reserved
    and submits and journals nothing once T21 was published; an owner's
    acknowledgement of a collected child is internal, admitted after
    release. JVM: the callback only submits that work to the engine's own
    executor (never an application's), before any generation claim,
    acknowledgement or admission; that worker enqueues by the ordinary
    reservation and queue protocol. JS: the callback enqueues and hands the
    world off as a macrotask. Work on user values (the savepoint layer's
    fork-count eviction, keyed by a user's address, whose equality a
    dissociation may call) also runs off the collector.
    - **Metadata exception.** These internal metadata updates and walks
      stay on the collector:
      - a collected watch owner or capsule updates the lifetime index under
        the lifetime monitor (it forgets the owner's memberships, or removes
        the capsule's entry);
      - a world's collection action clears its capsule index (a walk of the
        index and of each capsule's owners, under the lifetime monitor),
        then may wait for the family ownership monitor that a close holds
        briefly, to drop the world's join targets;
      - a collected atom walks the family's worlds (snapshotted under the
        lifetime monitor) and requests a sweep in each;
      - a collected fork token marks its cell dead, then requests its
        pruning as a metadata job;
      - the savepoint layer's seed-count eviction (keyed by world id) and
        the DOM hoisted-constant cache eviction (`placed-constants`),
        `swap!`s on internal maps;
      - submissions to the metadata executor (source T19, token pruning,
        atom sweeps).
      None of them runs a world turn, user code or an application executor.
  - **Two-world items (2026-12-03).** `merge!` and `transfer!` decide under
    the gates of two worlds of one family. Gates are totally ordered by
    (family creation sequence, world id). The item is issued on the world
    first in that order and, run at top level (its thread holds no other
    gate), waits for the second gate. The first gate of a merge is the
    parent's, of a transfer's move the first of old owner and child. A
    thread in a nested entry (a turn run by a host operation from inside
    another world's gate) never waits for a gate: a two-world item it
    reaches is queued on its world again once the thread's outermost gate is
    left, so it runs at top level. Code running under both gates of a merge
    (its resolver or a watch fired by an adopted write) also counts as
    nested. If a nested merge or transfer reaches its second gate, it
    tries that gate and refuses the operation if the gate is unavailable.
    Metadata jobs and census also only try or hold no other gate. MVCC
    version pruning, handle-token drops and atom sweeps are metadata jobs.
    They try the gate, retry later if needed, and hand off. They create no
    ingress item or runnable work and do not invalidate quiescence.
  - **What H2 guarantees:** no deadlock, in the sense of no cycle of
    waits. A thread waits for a gate only inside a top-level two-world item,
    holding exactly one gate that comes before the awaited one, so every
    wait goes up the total order and no cycle of waits can form. Host
    callers waiting for a reply hold no gate, leaf monitors are never held
    across a gate wait, and B7 refuses `host-call!` under a gate, so no other
    wait closes a cycle. Each holder that is not itself waiting releases its
    gate after a bounded turn (B9, the budget). Starvation freedom is not
    guaranteed: the JVM gate is a non-fair lock, so under repeated
    contention a waiting two-world item can be overtaken indefinitely; it
    acquires the gate eventually only under a fairness assumption on the
    lock. It does not promise latency: an inline caller spends at most
    the budget of finite slices.
  - **Limits of executor fairness.** The budget limits work per turn.
    Even eventual execution of every submitted drainer cannot establish
    L2 or L5 by itself. For example, a policy giving ingress absolute
    priority could let a single item posting its successor indefinitely
    delay task starts or demanded computations.
    A queued fork copies pending work at its cut (F7). Where that cut
    replaces a store entry (V9), the child must invalidate its inherited
    reads before an inherited start can use them. Cancellation (T14) and
    release (T21) take effect at their transitions. Submitting a request
    alone does not revoke a slice.
  - **It loses:** it returns at once.
  - **Handoff:** after releasing the gate, a thread re-checks the queue. If
    the queue is non-empty and no drainer is scheduled, it schedules one.
    Queued work is therefore never stranded.
    - The scheduling claim belongs to that submission until its drainer
      starts, once. If the executor refuses the submission (it throws: a
      rejection, a shutdown, or a run followed by a throw), the drainer runs
      on a fresh platform thread (JVM) instead. The caller sees no error,
      already-accepted work makes progress, a failed handoff after a gate
      skips none of the others, and a submission never clears a later
      submission's claim.
    - A holder hands off after releasing the gate also when its own item
      throws: a drainer that lost the gate meanwhile relies on it.
    - A turn hands off before it starts its after-gate actions (completion
      callbacks, offload and op-start submissions), so a drain is scheduled
      for the ingress they enqueue.
    - **After-gate lanes.** The work a gate leaves for after its unlock runs
      in two lanes, each in its order. The engine lane comes first:
      handoffs of worlds, two-world items queued again after a nested
      entry, a closed world's terminal publication and owner
      acknowledgement, the close joins of the built-in close adapter
      (enqueued on the finalizer's world, then handed off), and the
      deliveries to `await-complete` and `await-joined`. This work never
      blocks and never runs a turn or user code on the unlocking thread:
      another world's turn is always scheduled through a handoff. The
      action lane comes second: user callbacks and observers, and starts
      that run user code (offload and `await-op` starts, `on-cancel!` hooks,
      a cleanup operation's `:register`). Under an enclosing gate, both
      lanes are passed on to that gate in order.
    - **Invariant (dispatch order at an unlock).** A user callback runs on
      the unlocking thread after all engine-lane work of that unlock has
      been dispatched. A parking user callback can delay only later user
      actions of the same unlock: it never holds back the dispatch of
      engine work, and that work never needs the parked callback.
      Executor capacity is a separate matter. A callback that blocks on
      work needing the executor it occupies can still starve that
      executor (the capacity contract below), as with any thread pool.
      `await-complete` and `await-joined` register without inline turns,
      so their thread never runs other work's user actions, and they
      register nothing when the outcome is already announced: a world
      whose completion is announced (`await-complete`, which reads the
      announcement below), or a task of a completed world
      (`await-joined`).
    - **Callback threads (contract).** Callbacks delivered under a gate
      (H3: `observe!`, `value-async`) run while the world is processing
      and must not block (B7). After-gate actions are dispatched after the
      unlock of the gate where they became due, on the thread that unlocks
      it: a drainer, or a host thread whose operation combined inline there
      (`host!`, `value`, `host-call!`, the two-world calls; H1). A
      registration queued as an item (`on-complete`; `on-joined` of a live
      world's task) follows its target's gate, possibly after the
      registration returns. A registration delivered at once (`on-joined`
      of a task whose world completed, `observe-close!` of a published
      report, `on-cancel!` on a cancelled op) runs, on a thread holding a
      gate, as an after-gate action of the innermost enclosing gate;
      otherwise synchronously on the registering thread. Cancellation
      hooks, offload functions and `await-op` starts are submitted to an
      executor and run on its worker, each once. A failed submission
      (whatever the executor throws) runs the cancellation hook on the
      dispatching thread, and fails the offload or `await-op` start. An after-gate action must
      not wait for any host thread to make progress, since it may be
      running on that thread. It may wait for engine progress (a reply, a
      completion), subject to the capacity contract. An engine-dispatched
      callback is not a synchronous caller: a thread is in dispatch while
      it holds a gate or runs user code the engine invoked (an after-gate
      action, an `await-op` start, a cancellation hook, a cleanup's
      withdrawal), including code running synchronously inside it. An
      offload function is host code, in dispatch only when its executor
      runs it on such a stack. `await-complete` and
      `await-joined` register without inline turns, so a thread waiting
      there runs no callbacks.
    - **Contract (completion is announced only after the terminal
      publication).** A world's complete mark is set under its gate once
      its runs, cleanup and owned worlds have retired, and on its own it
      announces nothing. Every completion notification is delivered from
      the publication step of the world's terminal close. The announcement
      is one atomic transition of the world's completion registrations,
      from the pending list to "announced". It happens in the engine lane
      after the report and the verify commit, and before the owner
      acknowledgement: an owner's completion is announced only after its
      owned worlds' completions (structured completion). It takes the
      pending list in the same step. `await-complete` and
      the engine's other completion waits taken are delivered right there,
      in the engine lane. The public `on-complete` callbacks taken run in
      the action lane, after the close observers. A registration that
      finds "announced" is delivered after its own gate, never by the
      publisher. One that finds the world complete but not yet announced
      joins the pending list, whichever drainer handles it. So by the time
      a completion is announced, `observe-close!` finds the report. The
      public `complete?` and `await-complete`'s fast path read the same
      transition: true only once completion has been announced, never on
      the complete mark alone (engine layers read the mark itself). The one exception
      is a discarded unborn instance (E4, §5.1). Its discard makes the same
      transition under its gate, so it satisfies `complete?`,
      `on-complete` and `await-complete` at once, and it abandons its host joins (`on-joined`, `await-joined` of its
      copied tasks). Its physical close, and so `observe-close!`'s report,
      still waits for its accepted child acknowledgements.
    - **Executor contract.** The world's executor runs each submission (a
      drainer, a default offload, an op start) asynchronously: `execute`
      neither runs it on the calling thread's stack nor waits for it. A
      drainer run inside `execute` would hold the caller's after-gate
      actions behind its own turns, and a turn there may wait for one of
      them. JVM: a drainer started on the submitting thread inside
      `execute` is detected; it runs on a fresh platform thread instead, and
      the submission throws `::invalid :executor`. A pool with a
      `CallerRunsPolicy` is refused at world creation. That is the whole
      runtime check: it covers the drainer submission only. A default
      offload or an op start submitted to an executor that runs it inside
      `execute`, and an executor that runs a submission on another thread
      and waits for it, are not detected. An executor must eventually run
      what it accepted: a manual (test) executor keeps pumping, or the
      world's queued work, collection items included, waits. A completed
      world with nothing due (no queued work, no deferred finish whose
      reservations all left) takes back a drainer that has not started (its
      claim, and with it the runnable's only reference to the world), so an
      executor that no longer runs it does not keep the completed world. Both
      orders of a racing producer are covered: a producer that installs its
      drainer after the completion reads it there and takes the drainer back
      before submitting it; a retraction that races a reservation leaving
      reads the due finish after taking the drainer back and hands it off
      again, so lineage finish (SF2) is never stranded. JVM memory model:
      completion is a release store and the drainer decisions read it with
      acquire, so a producer whose install follows any retraction (its slot
      write) also sees the completion the retraction read; the due check
      reads the gate's state first, so the gate-owned work lists are those
      of its last release (a holder releasing later reads the slot after its
      release and hands off itself).
    - **Optional JVM dispatch policy.** A host can open one
      `org.replikativ.spindel.dispatch/dispatcher` and supply an
      `(account dispatcher)` as the `:executor` of one or more worlds.
      Each call creates a separate account. Forks inherit the executor.
      The dispatcher rotates nonempty accounts and selects the oldest
      submission in each. It waits for entry into the worker wrapper
      before the next selection, never for the submitted function to
      return. The same policy covers drainers, default offloads and op
      starts. Inline turns bypass it. The host closes the dispatcher
      after its worlds complete. Close rejects new submissions and lets
      accepted work drain asynchronously.

      For a queued submission the pair (older submissions in its
      account, accounts ahead of it) is unchanged by arrivals. Every
      selection before its own strictly decreases this pair in
      lexicographic order. Given continued selections this entails
      eventual selection (Ansatz `dispatch-eventually-selected`).
      A selected drainer may have been retracted or may lose the gate.
      This argument gives no CPU or latency bound.
    - **Capacity contract (work that waits for a world).** After-gate
      actions run on the thread that released the gate, which may be a
      worker of the world's executor, after the next drain is scheduled
      there. An offload's function runs on a worker of the executor it is
      submitted to: the world's (default), or its `:pool`; a `:pool` that
      runs its submission inside `execute` (a direct executor) runs it on
      the after-gate thread itself. Such work must not wait for the progress
      of any world whose drains need the executor it occupies (its own
      world, or another world sharing that executor: an item it enqueued, a
      delivery or a completion from that world, a blocking wait that
      registers there) while it occupies one of that executor's workers,
      unless the executor has capacity for one drain beyond all such
      waiting work: the scheduled drain may need the very worker the
      waiting work holds. A free thread's wait for a pending handle's
      creating item (§5.0) is such a wait. A
      single-worker executor (a one-thread fixed pool, a `ForkJoinPool` of
      parallelism 1) satisfies the executor contract above; with it, work
      that waits for its world strands the drain until the wait ends (a
      bounded wait returns without the result). The default JVM executor
      (a virtual thread per submission) always has that capacity. An
      offload `:pool` other than the world's executor, which runs the
      function on its own threads, keeps the function off the world's
      workers. This is a contract, not a check: the engine dispatches
      after-gate work on the releasing thread at no extra cost and does not
      detect a violation.
  - No host thread blocks on a world except a top-level two-world item
    waiting for its second gate (above; no wait cycle, no fairness).
  - **Throws belong to their caller.** An item that its own caller
    processes inline throws to that caller. A queued item processed by
    another thread (an inline caller's budget, or the drainer) is that
    item's caller's: its throw is reported and the turn continues; it never
    reaches the thread that drives the turn.
- **H3 – results.** A host operation that has a result (`swap!`, host
  `deref`) returns a host promise. A blocking host read waits on that promise
  outside the gate, never inside a slice. Host callbacks (`observe`,
  `value-async`, and the like) run between items, each isolated: a throw is
  reported, the other callbacks still run, and it never reaches the thread
  that drives the turn. Each observe registration retains only its
  newest pending delivery, at its original place in the callback queue.
  With callbacks pending, the last budget unit is available for delivery
  even while internal work remains. If the time slice or a single-unit
  budget ends before any callback runs, the next turn serves one first.
- **H4 – cross-world delivery.** A continuation or callback belonging to
  another world is delivered as an ingress item of that world. This replaces
  `in-callers-world`, which ran caller-world code inline on another world's
  thread.
- **`swap!`** is an ingress item whose pure function runs in the world
  between slices.

#### What a caller can observe

Each world's committed operations must admit a sequential history consistent with
their results and with real time. If one operation reports its commit before another
is invoked on that world, the first precedes the second. Overlapping operations can
take either order allowed by the transition rules. For asynchronous APIs, distinguish
the operation that submits work from the operation that performs it.

| Operation | Where the effect becomes visible | What the caller can rely on |
|---|---|---|
| `send-world! W f` | Submission places an item in `W`'s ingress. Its body runs when `W` processes that item (H1). | A normal return acknowledges submission. The body may still be pending. |
| Host command (`write!`, `deliver!`, …, §4.3) | The command's item commits or is refused under the gate. Its decision is linearized at the probe's snapshot of the handle. | `true`: committed during the call; `false`: refused during the call, with no state change; `nil`: submitted, decided later or by another thread. A thread holding the target's gate decides inline. `nil` is never a reason to resubmit. |
| `host-call! W f` | `f` runs as one item of `W`, inline when the caller holds or wins the gate. | `f`'s value, or its throw rethrown, `nil` and `false` included. On CLJS a released world throws `::released` first; then a world that is not inline, or a turn whose backlog misses the item, throws `:not-synchronous` and `f` never runs: the item is withdrawn before submission or skipped. |
| Host `fork! W` | The fork takes one cut of the source world in its host item (§8.1). | The returned child's inherited view comes from that cut. Its later reads and writes use its own world. Ownership determines who closes it. |
| `observe!` | T8 registers the edge in the debtor's world. H3 delivers pending results between items. | The caller receives a withdrawal function. A callback sees the newest pending result for its registration, so several commits can produce one delivery. |
| Successful `merge!` | One parent item adopts the batch and requests the child's close while holding both gates (§9). | On `true`, every adopted write has committed. Synchronous parent watches run after the batch and the close request, even when a watch re-enters the engine. |
| `close-world!` | The request is recorded for the target. T21 runs at target ingress. | The returned operation can be observed for the terminal report. That report acknowledges physical completion, including required cleanup and child acknowledgements. |

The [forked signal example](#which-value-does-a-fork-inherit) follows a write
from host submission to the child's first read.

**Open proof obligation.** Show that the concurrent engine's observable histories
satisfy this contract, including nested callbacks and operations involving two
worlds. The formal model supplies atomic transitions. Relating queue and gate
execution to those transitions is a separate proof obligation.
[Formal proof agenda](../formal/README.md#runtime-linearizability)

### 5.1 Transitions

Every transition:
- refuses with no state change, or commits atomically;
- applies Rule R before it commits;
- is a step of the world's single execution (D0).

Transitions are built from a small set of primitive table edits (§11).

| # | Transition | Effect (before Rule R) |
|---|---|---|
| T1 | `create-source(kind, v)` | Owner is the current scope; inside a computation run, the computation (§5.2). |
| T2 | `write(X, v)` | `version += 1`; deltas are logged; mark, fire `dep` edges and deliver to `observe` edges per §4.5.1. |
| T3 | `create-comp(id, inputs, body)` | **Absent id:** a `fresh` computation is created. **Present, equal inputs** (the conservative capture comparison, formalism §1.6): it is adopted. **Present, different inputs:** body and inputs are replaced at the same id, and the change is handled exactly like a write to `C`'s rerun source. Marking (§4.5.1) dirties `C`'s transitive dependents. `C.epoch += 1`, and the replacement run starts from the body (restart). An idle entry is replaced by a `fresh` one. In every case the creator records `C` (§5.2) before Rule R. |
| T4 | `spawn(body, local)` | Creates task `K` owned per §5.2 and starts its run (fresh stamp, run scope with parent `K.owner` when the owner is a scope; a task owned by a computation gets a run scope without parent, Z#26). `K.local := local ∨ local(K.owner)`. Refused (`::fork-local`) when `local` and the creator is a computation run. |
| T5 | `start(C)` | **Applies to:** first demand of a fresh computation in its creation epoch, with no predecessor, dep edges or adoption state. A computation records whether it has ever started, including across demotion and fork. A subsequent demand that needs a run uses T11 even if its first run retired without a result at the creation epoch. The new run starts from the body, with a fresh stamp and `R.epoch := C.epoch`. |
| T6 | `await(R, ds, mode)` | **Admission:** the await operands must be public awaitable handles. T17 installs the sole waiter on its private resource. **Activation:** an activation `A = {run R, mode, slots, remaining = |ds|, cont}` is created. Its id is always allocated, even when the fast path fills every slot in the same commit and `A` is removed at once. **Member edges:** repeated occurrences of a debtor share one member edge and retain their own slot indices. This also applies to a transient task wait member for a snapshot signal read or a ready deferred. The member takes one id per distinct debtor, and the commit retains no edge for it. Wiring a reused dep edge for an accepted await clears its delivered read (`seen := nil`). Only a delivery to this run sets it again. An undelivered member stays wired for invalidation and keeps its interval baseline (value and version, §4.4). In a computation, each debtor's `dep` edge at this site (`at`) is reused or created, with `C` as creditor; in a task, and for consuming operations, a `wait` edge is created with `A` as creditor. **Demand:** debtors that are not running are demanded (T5, or T11 if `needs-run`). The awaiting slice ends here, and the demanded debtor's first slice is the next step; running that slice on the host stack implements this suspend–run–resume sequence (I10). **Fast path:** a member whose debtor is `live` or final fills its slot in the same commit, but only while `A` is unresolved and its run is current (§4.5.4). Once a fill resolves `A` (any fill of an `any`, the first `err` of an `all`, the last fill of a `one`/`all`), a later ready member fills nothing. In a computation, its `dep` edge stays with `C` as a loser's does, and it does not invalidate `C`. **Baseline:** a `dep` member on a signal or cell records the debtor's current value and version at the site when its edge is created. A re-await at the same site re-arms the edge and keeps that baseline. **`one`/`all`:** the run resumes when `remaining = 0`; an `all` activation also resumes at its first `err` slot, with that error, and its unfilled members are treated as `any` losers (fail-fast, Z#61). **`any`:** the first filled slot resumes it; loser `wait` edges are removed, and loser tasks created by `R` for this await that have no other creditor are cancelled (T14). Loser computations keep `C`'s `dep` edges, because they are dependencies of `C`. Filling slot `i` removes the entry `(E, i)` from `A.members`. On resume, `A` is removed; `wait` members are removed with it, and `dep` members stay with `C`. |
| T7 | `track(R, X)` | **Domain:** `X` is a signal or a cell; otherwise it is refused. Inside a computation: a `dep` edge per §4.4, read immediately if current. A stale track wires its source as a singleton await (T6/T9) and parks without delivering an interval. Inside a task: a snapshot read with no edge, which allocates nothing (Q1, Z#19). |
| T8 | `observe(host, d, cb)` / `unobserve` | Adds or removes an `observe` edge with `seen = none`; validates `d` if it is idle. **Initial delivery:** when `d` can be read at once, its current `(value, version)` is delivered in the same commit: a signal or cell; a deferred or link once delivered or closed (closed without a value: `err ::closed`, Z#53); a completed task; a `live` computation. Otherwise `d` is demanded (T5, or T11) and the first delivery happens when it settles changed (an open deferred or link: at its delivery). A stream is not observed: the callback gets `err` (C0). **Consuming sources** (mailbox, semaphore, Z#54) have no observer contract: observing one is not refused, the engine delivers its raw state once at registration (the queue, the permit count) and none on a post, take, acquire or release, and an observer must not rely on either. |
| T9 | `fire(E, result)` | Requires `E` to be `armed`; then `E` becomes `fired`. **`wait` edge:** coherent result delivery from a computation requires that computation to be `live`. Fill the activation's slot at the index recorded with the member; a member listed at several indices fills all of them. **`dep` edge** of `C`: if `E` is a member of an activation of `C`'s current run, fill the slot (delivery) and re-arm `E` per §4.2. Otherwise this is an invalidation (§4.5.3), and `E` stays `fired` as a re-entry point. **`savepoint` edge:** fill its activation's slot, resume the run once if it is still parked on that activation (Z#50; otherwise the fire is refused), and remove the edge; the publication keeps only its basis. **`observe` edge:** per §4.2; it stays `armed`. **Slots:** a filled activation resumes per T6, only if its run is parked on it. If its run is stale, the slot is not filled (§4.5.4). |
| T10 | `finalize(d)` | Unfilled members of an activation on `d` are filled with `d`'s final result first; a closed source without a value (a mailbox, a semaphore, an undelivered deferred) gives `err ::closed`. Then removes armed `dep` edges on `d`, and cascades: a creditor that becomes final is finalized in turn. A member edge is removed when its slot fills. |
| T11 | `dispatch(C)` | **Requires:** `C` is eligible and `needs-run`. **Predecessor:** the stale run (if any) is cancelled with `cancel(R, replace)` (T14). It unwinds its own finalizers, and its resources join through `cleanup` and T13. Nothing transfers: by the re-entrancy rule (§2), no finalizer (open region or running clause, Z#81) or resource predates `E.at`. **Expiry and selection:** unlink the predecessor's unrevisited prefix edges, then release its unrevisited prefix creations, cancelling each still-running released task. Process the resulting firings. Among surviving fired dep edges select `E` with least `at`, breaking ties by least edge id. An edge fired by expiry is an ordinary candidate for `E`. A forced restart (T3), or expiry leaving no fired edge, enters the body with an empty prefix. Fix the replacement's epoch to `C.epoch` now, before the suffix cut. **Routers:** the workers of the routers `C`'s runs made whose obligation is registered are cancelled (T14), in basis order, suffix and retained prefix alike: no run adopts a router (§4.3). **Suffix:** among the remaining edges remove those with `at > E.at` and same-site siblings with id greater than `E.id`, their baselines move to `C.adoption.baselines` (§4.4), and the predecessor's creations with `at > E.at` become `C.adoption.basis` (only the latest is kept). **New run:** fresh stamp and the epoch fixed at selection. If there is no entry continuation, it starts from the body; kept creations remain in `basis` and surviving prefix dep edges keep their baselines. They are candidates for this execution. A successful re-creation of the same identity (§5.2, including positional adoption and T3 replacement in place) revisits the creation. Wiring a dep member in T6 or reading it in T7 revisits the edge at the same effect index on the same debtor, even if a different site diverged. A refused operation revisits nothing. A revisited edge keeps its effect index. Ordering edges by effect index preserves reads captured by a resumed continuation even when a reshaped body allocated an earlier read later. An adopted creation takes its new run’s creation index. On body restart a surviving `E` keeps its old baseline until ordinary T6/T7 delivery. On continuation entry the new run resumes `E.cont` with `E`'s delivery: a track interval (§4.4) or the debtor's result. **Edge:** a surviving `E` is re-armed (with its new baseline on continuation entry), or removed if its debtor is final (§4.2). At the cut every fired edge is consumed or removed. A subsequent invalidation caused by the cut, including cancellation during Rule R, advances C.epoch beyond the installed epoch. It cannot be absorbed: the run is stale, its completion cannot publish (T12), and C needs another run. T11 selects again once C is demanded and eligible. This covers completed and parked predecessors alike. |
| T12 | `complete(R, result)` | **Requires:** a valid token (§2); `result` is `ok v` or `err e`, after all lexical finalizer boundaries have exited (T26, Z#66). `R.act := done`. **Computation, current run:** `result`, `version` and `done-epoch := R.epoch` are set; before settling, release creations left in the adoption basis and any unrevisited prefix creations, cancelling their still-running tasks (§5.2). Unlink every unrevisited candidate dep edge. Completion and replacement both end this one-run retention period. Armed resources are cancelled. Settling follows §4.5.2. **Computation, stale run:** the ordinary result is discarded and the replacement’s basis and edges are untouched; T26 collects cancellation cleanup failures for the ordered close report from the close request onward and logs earlier failures as structured world events. **Task:** children that were not awaited and not detached are cancelled (Q10); armed resources are cancelled; a router's worker runs its close obligation with its staged outcome (§4.3, trigger a); the result fires the task's `wait` creditors. **Then:** if `R` is not retirable, `cleanup[R]` is created (§3.2), then T13, then T10 if the result is final. |
| T13 | `retire?(R)` | `R` is retired iff `act = done ∧ ¬slice ∧ finalizers = [] ∧ finalizer = none ∧ cleanup-wait = none ∧ resources = ∅`. **Retiring, in order:** (1) if `R` is the entity's run (`C.run` or `K.run`), it is set to none; (2) T16 closes `R.scope`: runs owned by the subtree that are not done are cancelled (normally none, because T12/T14 already cancelled them), open explicit scopes in the subtree are closed, and sources owned by the subtree are closed; (3) the run row and `cleanup[R]` are removed; (4) `R.scope` is removed if its subtree is empty, otherwise it stays closed until its last child row is removed. Children still unwinding keep the closed scope as their owner. Retirement happens inside the transition, before Rule R; Rule R's normalization retires further runs with the same steps. It is called by every path that can make the predicate true: slice exit, finalizer exit, cleanup completion, resource join and completion. Cancellation cleanup failures after the close request enter the world report before run deletion; earlier cancellation cleanup failures emit a structured world event; neither physical resource acknowledgement alone nor a queued cleanup completion implies finalizer exit. |
| T14 | `cancel(R)`, `cancel(R, replace)` | `act := done`, `mode := unwinding`. **Removed:** `R`'s activations, their `wait` members, and its `savepoint` edges. **Resources:** told to cancel (phase `cancelling`). **Children (C1):** the runs of the tasks in `R.scope`'s subtree, explicit child scopes included, are cancelled, and the worlds the subtree's scopes own are released (their completion obligations stay); Q10 at a task run's completion does the same. Sources still close and scopes are still removed at retirement. **Cleanup:** `cleanup[R]` is created. **Finalizers:** if a boundary is executing or waiting, preserve it and its waiter, including queued completion; record cancellation for outer unwinding and schedule no duplicate entry. Otherwise schedule the head finalizer as a cleanup slice (B3, B8). Cleanup resumption continues the current finalizer once, then unwinds outer regions; no ordinary body suffix or successful result may run. Repeated cancellation does not inject another error into a cleanup wait. **Replacement:** On a task run `cancel(R, replace)` has ordinary cancellation semantics. On a computation it affects only the run itself: its activations, resources, children and finalizers. It has **no debtor-side effect**: the computation's creditors keep waiting for the replacement's coherent result. **Router:** a cancelled worker runs its router's close obligation, `:cancelled` (§4.3, trigger b), before its task fails. **Debtor side, for an ordinary cancel only:** `wait` creditors of the cancelled entity receive the cancellation notification `err ::cancelled` immediately, independently of retirement and of whether the debtor has a coherent result; later cleanup cannot amend that result; for a computation, cancelling its **current** run is an invalidation of its dependents (§4.5.3). Cancelling a stale run invalidates nothing, because the epoch step already did. Then T13. |
| T15 | `resource-ack(Z)` | **Requires:** no edge has `Z` as debtor. Its wait edge is consumed when `Z` fires, or removed with its activation on cancel. Removes `Z` from its run's resources and from `res`, then T13 within the same item. The host "offload returned" item is a fire (refused while `cancelling`) followed by an acknowledgement. |
| T16 | `open-scope` / `close-scope(S)` | **Close** cancels all work owned by `S` and its subtree, and closes the explicit child scopes in that subtree. A router obligation still in `S.oblig` after its tasks were cancelled runs then, `:cancelled`, in ascending router ID (§4.3, trigger c); `S` is not removed while `oblig` is non-empty. It closes every source they own; such sources are detached by Rule R step 3 if their owner is removed. A closed source is final and read-only, and survives only through its own reasons. Closing wakes the waiters of a source without a value with `err ::closed`. A scope row is removed once its subtree has no rows other than closed scopes. |
| T17 | `arm(R, Z)` | Adds an outstanding resource owned by `R`, with `at = R.effect-index`. A resource effect (`offload`, `sleep`) is one body effect: T17 and T6 on `Z` in one commit, allocating `Z`, its activation and its `wait` edge in that order; `effect-index` advances once. |
| T18 | `resource-fire(Z, v)` | **Requires:** `Z` is `armed`. `armed` becomes `fired`, exactly once, and every armed `wait` edge with debtor `Z` fires (T9). `Z` remains outstanding until its acknowledgement (T15). |
| T19 | `handle-drop(H)` | Ends the live generation of `H`'s own row in `H`'s world (`handles -= 1`; Rule R applies §3.4). It is no item for an inherited row or an ended generation. A publication handle reaching 0 abandons it (S7). `release!` also marks the handle object released: later operations through it fail `::released`, in every world, while other aliases work on. |
| T20 | `pin` / `unpin` | Increments or decrements the row's pin count. An `unpin` at count 0 is refused. A row is a root while its count is > 0. |
| T21 | `release-world` | At target ingress revoke admissions and begin [world release](#world-release-t21). Terminal close waits for run retirement and owned-child acknowledgements. |
| T22 | `host-await(d)` / `host-unawait(E)` | **Await:** requires a public awaitable handle. A private resource keeps its T17 activation waiter and cannot acquire a host wait. Adds a `wait` edge with creditor host on `d` (demanding it, T5/T11), and validates `d` if it is idle. A root while it exists. **Fire:** when `d` settles or becomes final, the edge is consumed and the host promise receives the result. **Unawait:** a host that stops waiting removes the edge. |
| T27 | `rerun(C)` (host) | A write to `C`'s rerun source (§4.1). **`C` idle:** its validity becomes invalid, so the next demand replaces it: T11 if `C` has started, otherwise T5 (a computation never demanded has no run to replace). **Otherwise:** the epoch step of §4.5 step 3, `restart := true` (the next run starts from the body, not at a fired edge), `C`'s creditors are marked, and `C` is scheduled if demanded. |
| T28 | `retire-local` (internal, Z#77) | **Requires:** `W.retire ≠ ⊥` (§8.1 F6), and it is the world's first item, also in an unborn instance. For each `R ∈ W.retire` (resolved in `W`): `R`'s activation (with its `wait` members), resources (with their dormant, discharge and outstanding entries), finalizers, boundary, cleanup entries and queue entries are removed without fire, acknowledgement, slice or callback. A task `K` of such a run without a result gets `err ::forked` (`:fork-local? true`) and is finalized (T10; host waits without callback, Z#45). Then each `R` retires (T13): its run scope closes without cancellation (owned sources closed, Z#18; owned computations `owner := ⊥`, Z#23), the scopes go bottom-up, Z#18 is re-checked at each unmarked owner scope, and task completion and W1 are re-checked. A router whose worker is retired runs its close obligation, `:cancelled`, in phase `:live` (its supply is on `[:retire-local]`); in an unborn instance that obligation is owed (§4.3) and runs at its activation, before the fire. `W.retire := ⊥`. After T28, the selected run IDs occur in neither `runs` nor `cleanup`, and every surviving fork-local task has a result. Cleanup for an unselected run may remain until its ordinary acknowledgement. |
| T29 | `reject(R, X)` | **Requires:** a valid token of a computation run of `C` (§2), `C` not idle, `X` in `C.basis`. A creation of `R` rejected `X` (captures, path, kind or initial state differ, §5.2): `X` leaves the prefix candidates without a revisit and moves from `basis` to the adoption basis, before the creation's own item. Nothing else changes; T12 releases it, the next T11 drops it. |

**Returning from a cleanup slice.** A run can have its result while its
cleanup still holds the slice. When that slice returns with the run
already done and the slice flag still set, the engine records
`slice-exit R`. It clears the flag and checks retirement (T13) within
the same item. An outstanding resource or cleanup wait can still keep
the run from retiring.

**Lexical cleanup transitions.**

| # | Item | Effect |
|---|---|---|
| T23 | `finalizer-enter(R, F, outcome)` | Mark the registered head region active and retain the pending body outcome plus outer unwind continuations. Entry is once per region; normal entry has the same B8 restrictions as cancellation entry. |
| T24 | `await-finalization(R, O, k, ek)` | Requires an active lexical boundary, no existing waiter, a local-origin explicit operation and an admissible owned join (§7). Install the run-owned waiter under the gate before registering with the adapter after the gate. Synchronous completion enqueues T25, never invokes a continuation from registration. Registration throw becomes error completion; the first terminal claim wins, including completion followed by throw. |
| T25 | `cleanup-complete(origin, R, generation, sequence, outcome)` | A distinct tagged ingress item, separate from cancellation entry and resource acknowledgement. Validate the exact waiter; consume its readiness/control references once and resume only its sealed finalizer `k`/`ek` in a slice. Duplicate/stale items do nothing. Release a detachable subscription exactly once, including one returned after completion raced registration return. Detach withdraws observation, never physical close. |
| T26 | `finalizer-exit(R, F, outcome)` | Runs on both return and throw; clears the active boundary and removes the region exactly once, only after its body finishes. A finalizer-local catch may recover a cleanup error. Otherwise preserve a body failure as cause with ordered cleanup failures; success plus cleanup failure fails. Cancellation stays irrevocable outside the finalizer and continues outer cancellation unwinding. On ordinary completion, all cleanup precedes result publication. Cancellation cleanup failures leave the published canceled result intact. From the close request onward, T26 collects cancellation cleanup failures for the close/join report in run and lexical unwind order. Before the request it emits a structured Trove log event after the gate with the world, run, region, release index and error. Then T13. |

Failures use stable run/region/release order, not callback timing. Operation
subscriber exceptions cannot stop delivery to other subscribers or change the
settled outcome. No generic per-task close ticket is introduced. Physical
resource acknowledgement (T15), operation completion (T25), finalizer exit
(T26) and run retirement (T13) remain distinct evidence.

#### World release (T21)

Processing the close request sets `released := true`.

**Revoking roots.** `observe` callbacks and pending host waits (T22) receive `::released` and
their edges are removed (an observe registration's `::released` replaces a value still
pending for it, at its place in the callback queue, H3), pins are dropped,
`pending-activation` is abandoned.

**Revoking host admissions.** Remaining handles become released handles, whose operations
fail with `::released`, and their rows are removed: own rows lose their counts, inherited
rows their admission (§3.4), so ordinary Rule R, with its detach and close, applies to both;
inherited rows' storage stays until the world finishes (F5).

**Work admitted after release.** The world continues to accept B8 cleanup effects,
existing/new explicit cleanup waits inside finalizers, their sealed completions, outstanding
resource acknowledgements, and resuming, abandoning or disposing of the world's own
publications, which do nothing once T21 has ended them (§8.2).

**Wind-down.** Then every run is cancelled and every open explicit scope closed, with two
exceptions for cleanup already under way when T21 starts: a run cancelled earlier (unwinding
through its finalizers) is not cancelled again (a run that completed but has not retired is
cancelled: T14 cancels its unfinished operations, C1); and the scopes of a done run, or of a
run executing a finally clause, are not closed, so their finalizers' cleanup waits and writes
(Z#56/Z#66) go on; they close at that run's retirement (T13 step 2). A run executing a
finally clause is not exempt from cancellation: T14 cancels it like any other run, keeping
its executing or waiting finalizer boundary (so the finalizer runs to completion), and
cancels the tasks of its run-scope subtree (C1 R4), as any cancellation does.

The close obligations of routers (§4.3) that run in the wind-down see phase `:release`: their tails fail with the cancellation and their pending replies get nothing (the world's readers are released). The phase is the world's own and ends with the wind-down; an item queued behind T21 sees `:live`.

In order: T16 closes the root scope, which remains the administrative allowance (I11a); then
T16 closes each remaining open explicit scope eligible for closure in ascending scope ID
(scopes in computation runs, scopes under the run scopes of tasks a computation owns); then
T14 cancels each remaining run that has not already begun unwinding, in ascending run ID
(computation runs, the tasks of computations and their children).

A run parked at a savepoint is cancelled like any other: T14 removes its savepoint edge and
its resource joins; its publication survives as a snapshot (§8.2: no longer pending, its
basis an anchor until S9). So no run outlives T21 other than cleanup, and root 6 is empty
after it. The wind-down runs in the world's gate, after `first-entry!` (§8.1 F6: a fork's
fork-local runs are retired before it), so a fork's inherited copies of its parent's parked
runs, dormant savepoints included, are cancelled with it while the parent's publications stay
pending. Request return does not certify terminal close.

**Completion.** The world is *complete* once it is released, none of its runs is unretired
(`runs`: +1 at run creation, −1 at T13, every task and computation run, cleanup included) and
every child world it owns is complete or was collected (`kids`: one exactly-once token per
accepted child, +1 at ownership (a host fork's at its creation, before the fork commits and,
for a designated owner, before its holder is dispatched, §8.1 F2 and F7), −1 when the child
completes or is collected; never inherited). After the wind-down only cleanup remains, so a released world completes once its
finalizers, resources and owned children are done.

Completion runs the host terminal subscriptions (`on-complete`, admitted after release and
never revoked) after the gate, from the terminal publication (H2's announcement contract),
and acknowledges the owner's token. A pending close or counted
scope processes its acknowledgement through owner ingress. An open owner's uncounted token is
acknowledged directly at a cut ordered with the first close request. A pending holder
publication retains its accepted token until acknowledgement. The terminal operation delivers
the ordered report (§9).

A fork copies its parent's `runs` (it inherits every unretired run) and acknowledges at its
first turn the inherited resources that were cancelling or fired but unacknowledged (they
have no counterpart in it); discard of an unborn instance runs nothing (the router obligations it owes are dropped unexecuted, §4.3) and immediately satisfies `complete?`
and `on-complete` (E4). Its physical close operation still waits for all accepted child
acknowledgements. E4 is the one exception to H2's announcement contract (completion is
announced only after the terminal publication, H2, after-gate lanes). A released marker or emptied owner list is not completion.

### 5.2 Ownership of created rows (R#9)

| Creator | Created computation | Created source | Spawned task |
|---|---|---|---|
| computation run | in `basis` with `at`; owner is the computation | in `basis` with `at`; owner is the computation | in `basis` with `at`; owner is the computation; cancelled if a later run does not re-spawn it, unless inherited by continuation re-entry (T11, T12) |
| task run | owner is the run scope; retained while running or until consumed | owner is the run scope; retained by edges and handles only | structured child of the run scope (Q10); `detach` re-owns it to a named open scope outside its own run-scope subtree |
| top level | owner is the current scope | owner is the current scope | owner is the current scope |

Detaching a running task moves both its ownership and its run scope's parent
to the named scope. A fork-local run's children are fork-local. `detach` into a fork-local
scope requires a fork-local task.

**Routers.** A router (§4.3) owns its control and topic streams (no
scope's sources list them, so no scope close ends them; its close
obligation does) and the replies pending on it. Its worker is owned like a
spawned task: by the current scope in a task run or on the host, with
the obligation registered in that scope's `oblig`; in a computation run
by the computation, in its basis but never adopted, and cancelled at the
next cut (T11). Its terminal link `T` and its replies belong to the root
scope.

The target of `detach` must belong to the task's world. Reparenting a task's
run scope under itself or one of its descendants would make the scope-parent
graph cyclic and is refused.

T21 ends body creation as well as host admission. A body that tries to
spawn a task or create a computation, source or sequence in its released
world throws `::released` before any item or state change.

**Reserved task limits.** The top-level `task-with` options are
`:fork-local?` and `:limits`. An omitted or nil `:limits` preserves existing
behavior. A non-nil `:limits` is a nonempty map whose keys are any subset of
the following. Each value is a portable nonnegative integer from 0 through
9,007,199,254,740,991 inclusive.

| Key | Reserved meaning once enforced |
|---|---|
| `:work-units` | Maximum cumulative ordinary engine work charged to the task and its owned descendants. |
| `:retained-units` | Maximum simultaneous ordinary engine retention charged to the owned subtree, in the versioned census units. |
| `:timeout-ms` | Relative elapsed duration from successful task admission, including queueing after admission and suspended time. The owning deadline clamps the duration. Zero admits no ordinary work. |

An absent subkey adds no local restriction. The parent's effective ceilings
still apply. When enforcement lands, adoption of an existing task must
preserve its effective limits. Changing that envelope requires fresh
admission. These keys reserve engine resources. External spend, credits
and capacity remain Dvergr policy.

An unknown top-level key, the old `:fork-local` among them, is refused
with ex-data `{:type ::invalid :reason :unknown-option :op :task-with :key k}`;
a key given as nil is omitted, as for every options map. A malformed
non-nil `:limits` is refused with ex-data
`{:type ::invalid :reason :task-with :limits :invalid}`. A valid non-nil
`:limits` is refused with ex-data
`{:type ::invalid :reason :task-with :limits :unavailable}`. Both refusals
occur before a task handle, row, effect cursor or T4 item is allocated.
They start no body.

**Creation keys.** Each creation in a run (T1, T3, T4, a pull sequence)
has a creation key. Outside `with-key` it is `(site, n)`: `n` counts the run's
earlier creations at `site`, and is below 2^20. Body-created sources of every
kind share one site; the settled end of `nil` (C0) has a site of its own, so
an input switching between `nil` and a collection leaves the keys of later
creations unchanged. Inside `with-key k body` the key is `(site, K, n)`: `K` is
the vector of the keys of the run's active `with-key` forms, outermost first;
`n` counts the run's earlier creations with the same `site` and `K`. Keys are
immutable values compared by value. `k` is evaluated once, before `body`.
`body` runs synchronously: an effect in it is an error (§7); computations and
tasks it creates run in their own scopes. Outside a body `with-key` runs `body`
unkeyed.

A computation run adopts the entity of its adoption basis (or, after a
restart from the body, of the prefix `basis` keeps, T11) that has the
creation key of a new creation, if it is accepted: a computation always (T3,
with W#5 and P4 for changed captures or path); a task if its captures and path
are equal (T4), else a new task is spawned; a source if its kind is equal (T1);
a pull sequence if its captures and initial state are equal (C0). Only an
accepted entity moves to (or stays in) `basis`. Creations of the same `(site, K)` in one run
are told apart by `n`, so equal keys are positional among themselves. After a
T11 resume the counts continue from the creations kept in `basis`. Each T11
replaces the adoption basis with the latest suffix; the superseded one loses
that retention, and Rule R (§3.3) cancels those of its tasks that are no longer
live. A rejected predecessor stays in the adoption basis; one from `basis` (the
prefix a restart from the body keeps, T11) moves there first (T29, Z#83).
Registered-effect occurrences are never keyed (§8.2). Creation keys decide adoption only;
ownership and retention follow the table above.

**Errors.**
- A throw completes the run with `err e` after lexical cleanup; Z#66 preserves
  the body failure as cause when cleanup also fails.
- Errors flow along edges like values.
- Cancellation reaches `wait` creditors as `err ::cancelled` (T14).

---

## 6. Invariants and temporal laws

Invariants hold after every commit. Inside a commit, a constraint may be
violated for the rows the commit is still processing, for example a cancelled
run's task before its result is written, or the live runs of a closed scope
before the cascade cancels them. No uncommitted state is observable: a commit
runs under the world's gate, and every reader goes through the gate. The
formal model calls these parts "deferred within a step" (`formal/README.md`).

| # | Invariant |
|---|---|
| I1 | **Ownership:** every non-root scope has an existing parent, except a computation run's scope and the run scope of a task owned by a computation, which have none (Z#26; `formal/docs/readings.md` R-T4-1). Every resource, non-detached task and non-detached source has an existing owner, or belongs to a cleanup entry; a router's control and topic streams (no scope's sources, §4.3) are held by its running row until its close obligation closes them, and router IDs are unique. Every run belongs to an existing entity (possibly a tombstone in a cleanup entry). A detached source is closed; a detached task only finishes its cleanup (§3.3 step 2). |
| I2 | **Referential integrity:** every edge's creditor and debtor exist. Every activation's run and its unfilled member edges exist, and its `dep` members belong to the run's computation. Every `basis` member exists or is idle. Prefix candidate status adds no retention reference. |
| I3 | **Liveness:** every row is in `live(W)`, in `storage(W)`, in a cleanup entry, or is admitted by §3.4. |
| I4 | **Work is reachable:** every run with `act ≠ done` is in `live(W)`. Every run with `act = done` that is not retired has a cleanup entry. |
| I5 | **Consumption:** no `wait` edge exists without its activation, except a pending host wait (T22), whose creditor is the host. No armed `dep` edge has a final debtor. An `observe` edge's `seen` never exceeds its debtor's version. |
| I6 | **Continuation placement:** engine continuations exist only in activations, in `dep` edges (as re-entry points), in a run's active finalizer boundary/optional sealed cleanup waiter, and in its scheduled slice. Host data (publications, §8.2) may hold immutable continuation values; B6 makes them free of engine objects. |
| I7 | **Idle shape:** an idle computation has no edges, no run, an empty `basis`, no adoption and no prefix candidates. |
| I8 | **Closed scopes:** a closed scope owns no task whose run has `act ≠ done`, and no open source. A computation the scope owns is neither retained nor cancelled by its owner scope (§3.2), so it may keep a run. |
| I9 | **Unwinding:** a run with `mode = unwinding` has no ordinary activations and no `savepoint` edges. Its ordinary resources are `cancelling` or `fired`. Its sole permitted suspension is an explicit sealed cleanup waiter, which grants no ordinary activation or demand. |
| I10 | **Runs:** a computation has at most one current run, and every other run of it is stale and retiring. A task has exactly one run until it completes. At most one run in the world has `slice = true` (D0). |
| I11a | **Retention is reachable from obligations:** every row is either part of the fixed per-world administrative allowance (the root scope and the world record), or reachable by the edges of §3.2 from an outstanding obligation, a cleanup entry or a §3.4 admission, or a finalizer ref of a reachable run. The **obligations** are: open explicit scopes; runs with `act ≠ done`; outstanding resources; open/active finalizer boundaries and pending cleanup waiters (including normal entry); pending world close and owned-child acknowledgements (Z#66 slice 2); `observe` edges; pins; host handles; `pending-activation`. |
| I11b | **Bounded fan-out:** no table is keyed by history. A derived world's inherited rows are bounded by its cut. Each row's references are bounded by its current content: <br>• a computation's edges, `basis` and adoption are bounded by its last two runs' effect indices. Each candidate lasts at most one run. T11 replacement and current T12 completion both release its unrevisited entries, bounding even a chain of interrupted runs; <br>• an activation's members by its `ds`; <br>• a run's finalizers/boundaries by lexical nesting depth, with at most one current cleanup waiter per run; <br>• an operation's subscriptions and a closing world's child obligations by currently pending observers/owned children, never past registrations; ordered failures by the current close report, cleared from runs at retirement; <br>• a source's delta log by `B`; <br>• a mailbox's queue by (posted − taken); <br>• a world's lineage (§8.1) by its fork depth: one `[ancestor, cut]` pair per fork on its path, shared with every descendant of that ancestor. This is the one bound not by current content (decision 2026-11-14). <br>Combined with I11a, retained rows are a function of the obligations' current content. The constant factor is measured by the census gate. Physical pages are bounded separately (F5). |
| I12 | **Rank:** for every `dep` edge between computations, `rank(creditor) > rank(debtor)`. **Adding an edge** that would violate this raises the creditor's rank and propagates the raise to its creditors. **A cycle:** if the propagation reaches the edge's debtor, the transition refuses with `::cycle`. The model proves the rank order. Its graph precheck for a computation creditor reports a cycle exactly when the proposed debtor reaches the creditor through computation dependencies. It follows active edges on an awake computation and saved reads on an idle computation with a cached result. A fresh computation or an explicitly invalid record contributes no saved reads. This check precedes version comparison and reactivation. The model's separate rank-raise loop has a budget of `1 + #comps × (1 + #edges)` pops after insertion. Proving that this budget suffices and relating the precheck to the engine's `::cycle` outcome remain open. |
| I13 | **Coherence as guards:** T9 delivers a coherent result from a computation only if that computation is `live`. T14 separately notifies wait creditors of cancellation. T12 sets a result only for a current run. |
| I14 | **Validity is acyclic:** the graph whose nodes are idle computations and whose edges go from each to the computation debtors in its `validity` has no cycle. Validation (§3.4) relies on it to terminate. Witness: validity entries strictly decrease in the lexicographic pair (demotion pass, rank at demotion). Demotions in one Rule R pass share their pass and are ordered by I12; a later pass is later; I12 raises happen only in allocating steps, so they never reorder entries recorded in one pass. Rank alone is not a witness: a still-live debtor can be raised after its creditor's demotion (proved in the model, together with "no dep edge has an idle debtor"). |
| I15 | **Coherence of results:** (a) a `live` computation's `dep` edges with a delivered read (`seen ≠ nil`) all have `seen` equal to their debtor's current `version`, and its result is the one its current run produced from all its reads. A delivery from a final debtor is immutable (§4.2). Its witnessed payload survives debtor collection and requires no corresponding edge or validity entry. Version coherence applies to reads whose debtor can still change. A skipped edge is absent at completion. A rewired, undelivered await member has no delivered version. A continuation inherits earlier reads in effect order; (b) an idle computation whose `validity` is not `invalid` has `done-epoch = epoch`, and each entry records the version its current result read of that debtor; (c) hence validation (§3.4) reactivates a result only when every debtor still has the version the result was computed at. In (a) and (b), the cached result equals the value produced from the witnessed reads under the completion comparison (§3.4): `=`, with `identical?` for values without value equality. A stale read is a violation of (a) or (b). |
| I16 | **Fork-local closure:** a task owned by a fork-local scope is fork-local. Every counted fork marker has a nonlocal owner scope, and admission checks this condition. A world with `retire ≠ ⊥` has processed no item. |

| # | Temporal law |
|---|---|
| L1 | **Prompt reclamation:** if transition `t` removes the last reason of a row `r`, then after `t` the row is removed, demoted, admitted by §3.4, in storage (§3.2), or in a cleanup entry. This is a corollary of I3 and Rule R. |
| L2 | **Join, conditional progress.** Each finalizer starts finitely many cleanup joins; declared ownership/join dependencies are acyclic; each physical operation eventually completes and each resource/owned child eventually acknowledges; each slice is finite and runnable slices/ingress receive fair dispatch. Under these assumptions, each wait resumes, each finalizer exits once, and each run retires when its remaining resources acknowledge. World terminal close additionally waits for its owned-child acknowledgements (slice 2). Acknowledgements, close joins of the built-in adapter and terminal publication run in the engine lane after a gate (H2, after-gate lanes), so no user callback can hold them back. B9 alone does not prove async finalizer termination: arbitrary loops or nonacknowledging adapters can stay pending forever. Such obligations remain observable, with no successful timeout-based join. The extended measure/progress proof is pending (§11). |
| L3 | **Serial execution (D0):** at most one slice of a world executes at any time, and host ingress never waits for the gate (H1, H2). |
| L4 | **No resurrection:** an operation with an invalid token (§2) changes nothing. |
| L5 | **Admission.** *Safety half (proved):* if no slice is runnable and some demanded computation is dirty, then at least one of these holds:
- its dirty cone contains an entity blocked on a non-computation debtor (§4.5.6);
- an eligible `needs-run` computation exists;
- the cone contains a parked task that is not blocked. This alternative can coexist with eligible work, for example when the task awaits a fresh computation. Deriving a cyclic wait when the first two alternatives are excluded remains open. *Liveness half:* under weak fairness of T11 selection, continuous eligibility leads to an accepted dispatch. Progress beyond repeated dispatch additionally assumes that after external changes cease, only finitely many successive cuts invalidate their installed run. This assumption concerns convergence, independently of admission fairness. In a released world L5 is vacuous: T21's wind-down leaves no run with `act ≠ done`. |

---

## 7. Body interface (the CPS contract)

Layer 1 treats continuations as opaque. Each slice is represented by
the effect it ends with, which is an ingress item of the model. Quantifying
over all items covers all bodies. The tree below defines what partial-cps
must refine:

```
Body ::= return v | throw e
       | effect op (λ result. Body)
       | finally Body Body
op   ::= await (ds, mode) | track X | create-comp | create-source | spawn | detach
       | write X v | deliver X v | post X v | take X | acquire X | release X
       | arm Z | offload f | open-scope | close-scope | savepoint addr | fork
       | await-finalization O
```

`partial-cps` is checked by property tests against a direct-style
interpreter of the same trees:
- **B1:** a slice ends in exactly one of: suspend at a registered effect,
  return, throw.
- **B2:** an engine continuation is resumed at most once per fire. T9's phase
  check rejects duplicates. Savepoint continuations are multi-shot; each
  resume belongs to its own run.
- **B3:** entered `finally` regions execute exactly once per run on
  return, throw or cancellation, innermost first. Entry retains the region
  until exit on success or exception; a cleanup wait may span slices. Cancel
  during normal-entry cleanup preserves its continuation and then unwinds
  outer regions, without restarting that finalizer or running a body suffix.
  T11 transfers no finalizer: re-entry requires a site where the run holds
  none, neither an open region nor a running finally clause (§2, Z#81). A
  `finally-leave` without a running clause is refused.
  - **Exception: hard abort past an elapsed-time budget.** The SCI
    adapter (`sci`, `:slice-budget-ms`) can hard-abort an adapter
    activation with SCI's uncatchable interrupt. The budget is an
    elapsed-time limit checked at polls (interpreted fn and loop entries):
    the first poll after it expires aborts the activation, whether or not
    the code would have terminated. It bounds B9 violations without
    deciding them, and it is not a cleanup protocol:
    - finalizers of the aborted activation may be skipped or truncated
      (SCI native `finally` blocks are attempted; partial-cps's generated
      handlers and user catches do not run);
    - effects already performed persist;
    - a resource a skipped finalizer would have returned (a semaphore
      permit, a host close) stays taken until its owner scope closes (T16);
    - the open regions still exit and leave in the model's stack order
      (an open region exits then leaves, a running clause leaves, innermost
      first), so the run retires (T13) and its world can complete;
    - the run completes through T12 with an ordinary error
      (`::budget-exceeded`, `:hard true`, no cause): creditors see that
      error, never the interrupt; a run already cancelled stays cancelled
      (T14), and no SCI code of the run runs afterwards, also when the
      activation left the run parked (its resumption fails the run).
- **B4:** effects occur only at lexically visible registered sites
  (CLAUDE.md Rule 2).
- **B5:** closures held by user code are not engine state.
- **B6:** continuations close over no engine object (world, run, context,
  edge). The engine supplies them through the activation at slice start.
  A row operation such as `write!` issued inside a slice acts immediately
  as an effect of that run. It resolves its handle in the executing world,
  subject to the lineage checks in §8.1. Thus a copied body writes its
  fork's row. Outside a slice the same call uses the handle's world and
  enters through H1.
- **B7 (D0):** code inside a slice does not block the thread: no blocking IO,
  host `deref`, sleep or lock wait. Ordinary body work goes through `offload`;
  finalizer physical close uses the declared cleanup adapter (B8, Z#66). A
  violation stalls only its own world; it cannot break an invariant. The
  engine's own lock waits outside slices follow H2's two-world rule: only a
  top-level two-world item waits, for a gate after its own.
- **B8.** Every lexical finalizer has the same restricted effect
  domain on normal return, error and cancellation. It may write, deliver, post,
  release (including publication abandonment and disposal, T19/S7/S9), close,
  and suspend only with `await-finalization` on an explicit
  cleanup operation. Reject ordinary await/track/external/sleep, ordinary offload
  (including unawaited offload), spawn/computation/source creation, fork/savepoint
  and new engine-owned finally regions. A finalizer may remove an existing watch.
  Registering a watch requires the body domain. Physical asynchronous close belongs in
  the declared cleanup adapter. Pure helper `try/finally` is legal and adds no
  engine obligation. A finalizer-local catch can recover a cleanup error, but
  cannot recover the outer canceled result. Runtime checks apply at every effect
  or creation entry, including hidden helpers; macro diagnostics alone do not
  enforce the boundary.
- **B9:** every slice terminates and adapter registration is finite
  and nonblocking. A non-terminating pure loop or blocking call violates the body
  contract. Async finalizer termination additionally needs L2's assumptions.
- **B10 (JVM):** dynamic bindings belong to the run, not to the thread of a
  slice. A run starts from its creator's binding frame (a computation's frame is
  the one of its latest creation; bindings are not inputs and cause no rerun).
  Each slice runs on the run's frame and saves it back at slice exit, so a
  `binding` spanning effects pushes and pops on the run's frame, the resuming
  thread's bindings do not reach the body and the body's do not leak out. A
  fork, `(fork)` or savepoint copies the run with the frame live at that point.
  `set!` of a binding made in another slice fails (Clojure's thread check).
  CLJS has no thread frames: the run keeps a map of the vars it binds. A
  `binding` inside a body adds to it (the body macro rewrites it); each slice
  sets those vars and restores the globals at exit, reading the values back
  (a `set!` inside the body's binding persists). A host-level `binding`
  reaches a creation only for vars declared with `convey`; others are not
  conveyed (as in core.async).

**Declared joins.** Cleanup operations describe acyclic already-owned
lifetimes. Engine bodies may join downward owned targets; a host coordinator
outside the target tree may join its targets. Reject self, current-world,
ancestor and unrelated sibling/cross-world joins before parking. A close request
without joining may target the caller's owner. Consumer activity leases are
adapter obligations: release the lease before joining. The engine does not
infer hidden host/CPS dependencies or build a global cross-world cycle detector.
Independent cross-world joins outside this ownership profile fail explicitly.

---

## 8. Layer 2: forks and savepoints

### 8.1 Forks

**D3 – fork.** `fork(W)` is an effect of the active slice. By D0 that
slice is the only one executing, so the fork boundary is the effect's commit.
The effect is refused in a computation body, in a nested slice and
in a run of a fork-local task (Z#77: the child would retire the forking run).

After an accepted task `fork`, the parent continues with `[:parent W′]`.
If the copied run resumes in the child, the fork returns `[:child nil]` there.

The child `W′` gets:
- copy-on-write views of `W`'s layer-1 tables: `W′` sees every row as it was
  at the fork (MVCC representation below);
- `lineage = {parent: id(W)}`;
- **Handle lineage:** a handle of another world reaches a row only if the
  world inherited it: the row was created by the world, or by an ancestor
  below the cut of the fork that leads to it (each row records its creator;
  each world its `[ancestor, cut]` chain). Otherwise the operation fails
  with `::invalid :lineage`. World and row IDs are unique within a family. Operations check family identity
  before comparing IDs. A handle names the creator's row,
  whichever world's image it was made from (F1), so it rebinds into every
  world that inherited the row. A row Rule R removed is refused to every
  handle operation with `::released` (a body may still hold a handle whose
  allowance T19 dropped); a released world keeps T21's rules for the
  handles it revoked (queued admissions can be refused when processed, and cleanup effects on a row
  already removed have no recipient). A handle of a row `W` inherited acts on `W`'s image until `W`
  ends. One removed before the cut fails `::released` at its first
  operation. A `Ref` is not an allowance: resolved in the row's creating
  world, its alias joins a live generation, or at its first operation
  starts one iff the row has an engine reason (`refs > 0`) and is not
  removed, else fails `::released`. Publication operations in a slice
  check the savepoint resource's lineage. A descendant that inherited the
  resource has no authority to resume, abandon, consume or dispose of the
  ancestor's publication and receives `::forked`.
- inherited `observe` edges and host waits retain their demand in the child.
  Their callbacks belong to the world where they were registered. The child
  never invokes them;
- **no** world-lifecycle rows: `forks`, `pubs`, `pending-activation` and
  `ingress` start empty. Close state, child acknowledgements and host close subscriptions are fresh. An inherited lexical waiter takes its sealed fork-error continuation;
- in `W`: a fork marker `M = {child, owner: current scope}`, retained by its
  owner scope. A host fork (between slices) is owned by `W`'s root scope, or
  by the root scope of another world of the same family named as its owner
  (2026-11-14), as for instances (S3): copies of a world then outlive it. An
  owner already released releases the fork.

**Representation (MVCC, 2026-11-15, the fork-memory design).** A row is an
identity and its owner world's current state: the owner (the world whose
epoch stamps it — its creator, or the fork that copied it) changes it in
place. A world's epoch carries an ordinal that advances at each fork it
makes; a fork at ordinal `o` receives a token for `o`, held strongly by its
lineage (and its descendants'), weakly by the owner. Before its first change
to a row after a fork, the owner saves the row's state as a version
`[k m image]` on the row (the state forks with ordinal `k..m` see) — only if
a token in that range is still reachable — and restamps it. A fork resolves
an inherited reference through its lineage `[owner cut ordinal token
copy-map]` (nearest first): an ancestor's copy as it was at the fork, or the
owner's row at the fork's ordinal (the live row, cloned, if unchanged since,
else its version), and copies what it writes into its own map. Owner and
reader synchronize per row (a monitor held for one row clone). A root world
keeps no forwarding state; a fork's own copy map is bounded by the rows it
inherited; versions live as long as a fork or anchor that can read them.

**Token end (MVCC).** A token ends when it is no longer reachable (holders:
the lineage of every world object, live or released and uncollected; a
publication's basis until `dispose`; instances through the shared basis
lineage), **or** at its fork's finish if it is unshared: the fork is released,
its metadata is closed, and it has no pending work (ingress, callbacks,
ready/resume/start/cleanup queues) and no unretired run. A cancelled
resource can still owe an acknowledgement (T15). Retiring its run (T13)
can consult inherited rows. A discarded unborn instance
abandons its copied runs (E4).
Deriving a world from a fork (a fork of it, an instance of its basis) marks the
fork's token shared; shared is sticky (conservative), so a shared token ends
only when unreachable. A finished world resolves no inherited row again:
released worlds refuse host items (T21), and finish leaves no run to retire.
When a token ends, its owner prunes the versions it listed (as a completion
item under the owner's gate). A version stays while any live token covers
its range.

**Mode (Q3, decided):** a fork is **frozen**: untouched reads see the
fork-time basis. Computations in `W′` are always local. Following forks are
deferred (user decision 2026-11-30, §8.3).

**F6 – fork-local runs.** Let `W′` be a child of `W` (a host fork, a
`(fork)` effect, a savepoint basis or one of its instances, or any other
derived world) and `L` the runs of fork-local tasks unretired in `W′`'s
source at the fork (`W′.retire`: `W`'s own, with what `W` has not retired
itself). In `W′` every run in `L` is retired by T28; no body slice,
finalizer, cleanup slice or host callback runs for it, and no resource of it
is activated, fired, acknowledged or re-armed. Normatively this holds at the
fork boundary: no operation on `W′` observes a run in `L`. T28 is `W′`'s
first item, processed at its first gate entry (the inline fast path, a
drainer turn, a host operation), before the first ingress item, the first
normalization and the first dormant activation, also in an unborn
instance (S3). An unborn world executes no router obligation: one that
T28 or the collection below raises there is owed (§4.3), runs at the
activation (S4) before the pending savepoint fires, and is dropped
unexecuted at the discard (E4): no settle, no alias, no supply. A child that is never entered is collected or completed without
it. Retiring at copy time instead would cost
`O(|L|)` under the parent's gate on every fork; no operation can observe the
difference, since every access to `W′`'s rows goes through its gate.
What `W′` inherited outside its own `live` (root 6 stays with `W`, so the
runs parked on `W`'s pending publications may be garbage in `W′`, §10.10)
is collected at the same first gate entry, after T28 and before the first
ingress item, normalization or dormant activation: `W′`'s first item never
re-roots inherited garbage, as a derivation normalized at once would
not.

**Inherited work:**
- **Fork-local runs** are not inherited as work: T28 retires them
  before anything else happens in `W′` (F6). The remaining bullets apply to
  every other run.
- Parked runs, their activations and edges are copied as values (B6).
- `R`'s copy in `W′` is parked at the `fork` effect and resumes with a
  child-side result (Q4).
- Physical resources are inherited as **dormant descriptors**. They are
  activated when `W′` is first scheduled:
  - timers re-arm with their deadline;
  - external waits, offloads and native operations fire `err ::forked` into
    their edges and are joined at once. They never had a physical
    counterpart in `W′`, so no acknowledgement is invented. Each fire is a
    fresh `::forked`, recorded as `[W′ instance]` on `W′`'s image of the
    resource's owning run before it fires: the evidence of the link retry
    (§4.3 link). Injections into inherited cleanup waits and the
    `await-finalization` lineage refusal are not recorded.
- **Inherited `savepoint` edges**, other than `W′.pending-activation`, also
  fire `err ::forked`: the child has no publication for them.
- **Inherited cleanup waits.** fork captures descriptors
  lazily, preserving O(1) creation. The child has fresh close state and inherits
  no parent physical controller, callback or host subscription authority.
  First local activation resumes each inherited pending **or already queued but
  not resumed** wait through its sealed error continuation with `::forked`
  exactly once. Remove/replace inherited cleanup-resume items; no copied parent
  success may resume the child. Parent completion still resumes only the parent.
  This is local failure of observation, not re-execution of physical close.
- An explicit operation is a world-origin capability. Using a captured parent
  operation later in a child fails `::forked` before adapter registration. Child
  owners must allocate child-local operations and resources; copying a raw
  captured external handle does not make its cleanup branch-local.
- This activation cost is the G3 term "inherited armed resources", extended by
  inherited pending cleanup wait descriptors.

**Fork rules:**
- **F1:** `W′` holds no reference to `W`'s live context: only ids, its
  lineage (tokens, copy maps); it reads `W`'s rows through
  clones and versions, never the live row. A live copy keeps its origin row
  (the creator's own row it was copied from, not its world) alive: held,
  never read, so a handle of the copy names the creator's row and every
  world that inherited the row resolves its own image from it (S1 of the
  2026-12-03 review).
- **F2:** marker `M` is removed when `W′` is released. `W′` is
  released when:
  - `M`'s owner scope closes (T21 closes every open explicit scope that does
    not belong to a run in cleanup, so their markers go with the release); or
  - `discard(W′)` is called explicitly; or
  - **idle release (Q12):** `W′` has no runs (a run parked on a consumed
    savepoint does not count, S8), no pins, no `observe` edges,
    no open explicit scopes, no `pending-activation` and no handles. Its
    administrative root scope does not count. Realized physically:
    a marker of the `fork` effect holds `W′` strongly (its owner scope
    bounds it); a marker of a host fork or an activated instance (owned by
    the root scope) holds it weakly. Such a `W′` stays reachable while
    anything can still act in it (the host, a timer, an offload, a drainer);
    once nothing can, it is collected. Its parked runs can never resume, so
    their finalizers do not run.

  Dropping the last handle of a fork that still has live work does not
  release it. Its work is owned through `M`.
  A body fork accepted in a live world with an open current scope counts
  once on that scope until the child completes or is collected. The owner
  then processes `[:owned-done scope child]`, including after release, drops
  the count, and rechecks scope removal and world completion. Host forks
  and instances contribute to their owner's world-level child obligations
  without a scope count. A host fork's obligation starts when the fork is
  created, before its `[:fork-host W′]` commit (F7: under `W`'s gate for its
  default owner; for a designated owner, before its holder is dispatched
  through that owner's ingress). An instance's obligation starts at its
  activation. A fork or publication basis copies the scopes
  awaiting normalization together with the parent's counted scopes. Its
  derived world drains them with `[:normalize]` on its first turn (at
  activation for an instance). Pending counts or normalization keep the
  scope from removal and a born world from completion. An unborn
  instance can instead be abandoned (E4).
- **F3:** each world applies Rule R to its own tables. A fork copies outstanding prefix candidates at the cut. Each world revisits or releases its own copy. A row's saved versions
  are dropped when no reachable token covers them (pruned when the row is
  saved again, or by the sweep of rows holding versions); this is physical
  reclamation, not a semantic reason.
- **F4:** discarding an activated fork cancels its runs and joins their own
  cleanup (T21 in `W′`). Frozen/unborn instances discarded without activation run
  no finalizer, detach or physical-close callback. Release before first normal
  execution respects that activation/discard distinction and cannot detach the
  parent. Activated forks finish their local inherited finalizer chains and
  retire independently of the parent's pending physical operation.
- **F5:** the layer-1 invariants hold in every world. Physical storage is
  bounded by Σ over live worlds of their own rows and copies, plus the
  versions that live forks and anchors (publications) can read, plus the
  origin rows of live copies (a live copy keeps its origin row, not its
  world, alive, F1), plus the copies of inherited rows each live world
  wrote or bookkept, until it finishes, plus the debtors of the idle
  computations a live world can see. At finish a world relinquishes its
  copies, merge bases and lineage maps and tokens; captured maps of its
  descendants and a basis's claims are theirs. Census keys: `:copies`,
  `:merge-bases`, `:saved-versions`, `:lineage-depth`,
  `:inherited-rows-by-kind`.
  The owner's version index (its forks'
  token cells and the rows they list) holds at most one entry per saved
  version, plus stale entries of ended forks whose prune is still queued
  (bounded by those forks' listings), so it is within this bound once the
  queued prunes ran (engine-memory §4; met 2026-12-03).
- **F7 – host fork birth (2026-11-22).** A host fork (between slices) with
  its default owner, `W`'s root scope:
  - **Initial state.** The initial application state of `W′` is
    `init-state(copy(W.state), {world-id: id(W′)})`, or `copy(W.state)`
    without one. `init-state` is pure. The fork item evaluates it after
    allocating `id(W′)` and before any other change of `W` (token, ordinal,
    log): its throw is the fork's and leaves only an unused id, an allocator
    gap that family replay aligns. Application state is outside the model.
  - **Refusal at item time.** The item re-checks that `W` is born and not
    released: an item admitted before T21 can run after it, and a fork from
    a host item of `W` (H1) bypasses ingress admission. A refused fork
    allocates nothing and logs nothing.
  - **The outcome is fixed at acceptance.** The order is: the private child
    (initial state and merge fields set), its marker owned by `W`'s root
    scope (F2: `W`'s `kids` count and the holder are both installed under
    `W`'s gate), then acceptance (Rule R, the logged `[:fork-host W′]`). The
    commit observer is isolated (§11.4): its throw is reported and skips
    neither publication, nor the handoff, nor the return of `W′`.
  - **Publication after the commit.** After the fork commits, `W′` gets
    its collection action (its collection removes its registry entry and
    acknowledges its owner), then is published by its insertion into the
    family registry (its atom-sweep membership). The engine's automatic
    dispatch (maintenance, handoffs) cannot enter `W′` before. Three
    automatic entries follow, in this order of possibility:
    - *publication-time maintenance:* from the insertion on, the family's
      atom maintenance (a stale copied sweep generation, a concurrent atom
      collection) can enter `W′` on its own thread, also while `W`'s gate is
      still held;
    - *the after-gate handoff:* the fork item puts `W′` in `W`'s after-gate
      list; `W′` is handed off once the gate that processed the item is
      released (also when that gate is an enclosing world's, H1). The caller
      adds no handoff, so a queued caller's reply (delivered from inside the
      gate) never runs `W′` under it;
    - *a queued recovery release:* when the publication fails before the
      insertion (installing the collection action, inserting), `W′` stays
      accepted and owned but unpublished: its host admission is shut at
      once (no host work is admitted to it after the decision), its release
      (T21) is queued on its ingress and handed off after `W`'s gate (its
      completion ends the owner's obligation), and the fork throws to its
      caller with `W′`.
    A failure after the insertion (requesting the sweep) is a failure of the
    published `W′`: it is reported, and `W′` stays published and owned.
    These orderings are the automatic dispatch's. A caller holding `W′` acts
    on it as on any world: an operation of its own (e.g. `await-complete`
    on the unpublished `W′` of a failed publication) can enter it earlier,
    and runs its queued items then.
  - **Scope.** A host fork with a designated owner `O` other than `W` (F2)
    takes no `init-state` and is published at construction. Its obligation
    is ordered without waiting for `O`'s gate (E3). Under `O`'s close
    monitor the fork checks `O` for a close request or a shut state: an
    `O` already closing takes no reservation and the child is closed (its
    release requested). Otherwise `O`'s `kids` counts the child at once,
    also while `O`'s gate is busy, and the child is published. The holder is
    then enqueued on `O`'s ingress, still under `W`'s gate; `[:fork-host W′]`
    commits in `W`; and `O`'s handoff runs after `W`'s gate. An `O` that is
    already draining may run the holder before `W` commits. A released `O`
    closes the child when it runs the holder, an open one holds it by its
    root scope. The reservation survives a T21 of `O` between the
    reservation and the holder's run. An instance (S3) is published with all
    its birth fields set. A savepoint basis is published unborn (S1).
  - **The `fork` effect** follows the same order: `W′` is built privately,
    its marker is counted on the run's current scope (F2, C1c), then
    `[:fork R W′]` commits, then `W′` is published and handed off after
    `W`'s gate. No automatic dispatch enters `W′` before the commit. A
    failure after the insertion is the published `W′`'s (reported); one
    before it leaves the committed `W′` unpublished: its host admission is
    shut before the run gets it (a host operation on it is refused as
    released), its release (T21) is queued and handed off after `W`'s gate
    (its completion ends the owner scope's count), and the run continues
    with `[:parent W′]`.

### 8.2 Savepoints (R#7, R#17)

A savepoint publishes the rest of a body to a handler (see `savepoints.md`).

- **S1 – publish** (effect `savepoint addr`). The run `R` of entity `E`
  parks in an activation `A_sp` (mode `one`) whose single member is a
  `savepoint` edge `E_sp`. A publication `P = {edge: E_sp, basis}`
  is created, and the handler receives its handle.
  - **Where (2026-11-30):** a publication is refused in a computation body,
    like `fork` (D3): with a handler for its site the effect fails there
    (without one it is the identity on its payload, as in any body). A computation run can be replaced (T11) and has
    creditors waiting for its coherent result, and neither in-place resume
    (S2) nor consume (S8) is defined for such a run. A computation that
    re-executes from a changed choice reads that choice as a dependency
    instead: S5's re-entry at the choice's `dep` edge.
  - **Not after T21 (2026-12-01):** no savepoint is armed in a released
    world. T21's wind-down cancels every run that is not already in
    cleanup, and a finalizer cannot publish (B8), so no run reaches the
    effect; it still fails with `::released` in the body before any state
    change, as a guard (T17's `arm-allowed`, reading R3.1-4 in
    `formal/docs/readings.md` once the savepoint-roots model lands; the
    engine test is `savepoint_test/no-savepoint-is-armed-in-a-released-world`).
    Without a handler the effect stays the identity on its payload. Only
    savepoint arms are refused: a timer, offload, op or external of a
    cleanup run still arms, since it completes on its own.
  - **Publications after T21 (2026-12-01, option C):** T21 cancels the run
    parked at a pending publication like any other (T14 removes `E_sp`, the
    resource joins). The publication survives as a snapshot: it is no
    longer pending (`:abandoned`), and its basis stays an anchor until S9.
    Resuming (S2) or abandoning (S7) it does nothing and returns nil, so a
    handler racing the release does not throw; one admitted before T21 and
    processed after it finds the savepoint gone in its item and changes
    nothing. Instantiating (S3) and consuming (S8) keep working on the
    basis: S8 is then `k` instantiations (no continuation is left to
    consume), owned by the given owner (by default the released world,
    whose release discards the instance at activation, F2). The same holds
    for every ended publication (`:abandoned`): any cancellation of the
    parked run (T14) and the owner's abandon (S7) end it as T21 does.
  - `basis` is a frozen basis of `W` at this commit. It is never run or
    changed, only forked (`instantiate`, `consume`), 2026-11-22:
    - it is unborn (E4) from its construction, before it is published to
      its family, so neither the family's atom maintenance nor any handoff
      runs the work it copied;
    - it is frozen: every host admission to it is refused
      (`::invalid :frozen`), `activate`, world-state and handler
      changes, sent items and spawns included, and so are release and close
      requests (S9 ends it, not T21). Its family membership, atom sweeps and
      collection action are those of any world.
  - `P` is host data. It pins only its basis pages and retains `E_sp`.
- **S2 – in-place resume** (affine; the current API). The handler fires
  `E_sp` in `W` with a value. This is T9's savepoint branch, at most once. `P` then
  keeps only its basis. Once `R` was cancelled (T14, T21) `E_sp` is gone:
  a resume does nothing.
- **S3 – instantiate.** `instantiate(P)` creates a frozen fork `W′` of
  `basis` *without activating it*:
  - its marker is created at activation (S4), owned by the root scope of
    its *owner*. In a slice this defaults to the slice's own world,
    which must contain the publication in its lineage. On the host this
    defaults to the publication's world. `instantiate(P, owner)`, in the
    API `(sp/instantiate p {:owner w})`, can name an owner of the same family, e.g. a session's root, so that instances
    outlive the world that published them (S8). S3 reads the frozen anchor
    and leaves the original savepoint edge alone. The handler runs as host
    code;
  - until activation `W′` is **unborn**: host items commit, but its
    inherited work and dormant resources wait for S4;
  - refused (`::fork-local`, Z#77) when `R` is a run of a fork-local task:
    every instance would retire it (F6); S2's in-place resume stays allowed;
  - `R`'s copy in `W′` is parked on its copied `savepoint` edge, which
    becomes `W′.pending-activation`;
  - every other inherited `savepoint` edge fires `err ::forked` (§8.1);
  - `W′` is published to its family with all its birth fields set
    (unborn, `pending-activation`, owner, initial state): no thread enters
    it before;
  - before activation, the handler may perform writes in `W′` (trace
    entries, weights, counters, handlers).
- **S4 – activate.** `activate(W′, v)` fires `W′.pending-activation` with `v`
  and clears it. Instantiating `P` `n` times gives `n` independent
  particles. In the source world, I10 holds by construction: the copied run
  is the run, so nothing is added.
- **S5 – incremental re-execution.** Re-running from a changed choice is
  either S3/S4 with the new value, or T11 at the choice's `dep` edge. Both
  adopt the creations made before the site.
- **S6 – resources.** As in §8.1, inherited external waits fire
  `err ::forked`. A handler may refuse to publish while any exist (the
  portable-savepoint restriction).
- **S7 – abandonment.**
  - **Publication:** when `P`'s handles reach 0, or `abandon(P)` is called,
    while `E_sp` is still armed, `R` is cancelled (T14). Its creditors
    receive `err ::abandoned`. The basis is freed once no fork made from it
    remains.
  - **Pending fork:** dropping an unactivated `W′` collects it without running
    anything: nothing in it ever ran, and running the finalizers it copied
    would repeat the source's side effects once per dropped particle
   . Discarding it releases it (F4).
  - **Collection** of a publication while `E_sp` is armed abandons it. The
    publication is read-only host data, so it is never copied by accident.
    The collection requests S7's item (H2: never on the collector) under a
    finish reservation, so an accepted request runs before T21 finishes the
    world; one arriving after T21 was published submits nothing and
    journals nothing (T21 already cancelled the run and ended `P`). In the
    item `P` still pending decides, as for `abandon(P)`.
  - The handler returning without resuming is **not** abandonment. `P`
    stays valid while it has handles.

- **S8 – consume (copy).** `consume(P, k, owner)`, in the API
  `(sp/consume! p k {:owner w})`, continues `R` only in `k` new instances, never in its own world `W` (2026-11-14):
  - **Requires:** `E_sp` armed, `R` holds no resource other than its
    savepoint (the S6 portable restriction), and `R` is not fork-local
   . Otherwise refused, and `P` stays pending.
  - The optional initializer factory and the state transformations it
    returns are pure. They use the supplied index or snapshot state and
    cannot re-enter the engine.
  - In one commit of `W`: `k` instances of `P` are created (S3, owned by
    `owner`), and `E_sp` becomes *consumed*: `R` stays parked on it, can no
    longer be resumed (S2) or abandoned (S7), and its finalizers never run
    in `W`. Its continuation lives on in the instances only.
  - A run parked on a consumed savepoint does not keep `W` alive: F2's idle
    release ignores it, so `W` is collected without running it once nothing
    else can act in `W`.
  - **Ended publication:** an `:abandoned` `P` (S7, or its run cancelled,
    T14/T21) whose basis is not disposed has no continuation left: S8 is
    then `k` instantiations of its basis (S3), owned by `owner` (default
    `W`), in `W` released or not. A resumed or consumed `P`, or a disposed
    one, is refused.
- **S9 – dispose.** `dispose(P)` ends a publication used as an anchor: if
  `E_sp` is still armed it is abandoned first (S7); then `P` drops its basis
  (F3's page refcount) and every reference to `W`. `instantiate` of a
  disposed publication is refused. A publication holds `W` only while
  `E_sp` is armed; once it is resumed, abandoned or consumed it keeps only
  its basis.

**Addresses of effect sites (2026-11-14).** A registered effect receives,
besides its `site`, the occurrence's `key` (the site and a per-run ordinal of
that site; never keyed by `with-key`) and its `frame`: the creation keys
(§5.2) of the entities that created the run's entity, outermost first, and of
the entity itself; empty for an entity the host created. A keyed creation's
frame entry carries its keys, so the effects of a keyed child are addressed by
key. The frame follows creation, not ownership, so `detach` keeps it. A consumer's
address for an effect occurrence is `[frame key]` or an explicit id. The
ordinal is counted when the effect is entered, before a savepoint freezes the
run, so instances continue the count of the run they copy. In task runs and
their instances keys are stable; in a computation run re-entered by T11 only
creation counts are restored (§5.2), so effect-only keys after the re-entry
point count from there.

**Registered effects and the savepoint op (0.2, B6).** A registered
effect's handler is `(fn [args ctx] op)`, called inside the slice.
- *Context.* The contract keys of `ctx` are `:effect`, `:site`, `:frame`,
  `:key` and `:path` (an address needs the last three), and `:run`, an
  opaque equality token: non-nil, equal throughout one run, and distinct
  across successive runs of the same frame in a world. Its representation
  is unspecified. A computation rerun re-entered at a `dep` edge (T11)
  does not execute the occurrences before that edge again, so the values
  they returned, tokens included, are the earlier run's. `:effect-index`
  is diagnostic, not contract.
- *Ops.* `[:value v]`, `[:error e]`, `[:external f]`, `[:await h]`,
  `[:savepoint site payload]` and `[:savepoint site payload {:address a}]`
  (the fourth element is nil or exactly `{:address a}`). The
  three-element savepoint op publishes with address nil, as the built-in
  `savepoint` effect does. Any other op settles `::invalid :effect`
  through the body's error path.
- *The address travels beside the payload.* S1's publication carries the
  occurrence's address as `(:address P)` next to `(:payload P)`; its
  documented lookup keys are `:site`, `:payload`, `:address` and `:world`. The
  payload is never wrapped: with no matching handler the effect evaluates
  to `payload` itself on every path, raw or under a savepoint session's
  dispatcher, also for a payload that is a map shaped like an address
  envelope.

**Paths of effect sites (2026-11-14).** Readable, hierarchical names for
effect occurrences (Gen's `:step => i => :x`), for consumers that let callers
name sites from outside:
- **P1 – label.** `with-path p body` (`p` a vector) appends `p` to the run's
  *path* for the extent of `body`. A registered effect receives, besides
  `key` and `frame`, the occurrence's `path`: the run's path when the effect
  is entered. Paths nest.
- **P2 – restore.** `with-path` is a `finally` region (§7): when `body`
  exits, by return, throw or cancellation (B3), the path is restored to its
  value at entry. Like any new engine-owned region it is not admitted inside
  a finalizer (B8); restoring an entered path is.
- **P3 – inheritance.** Every run records its path when it is created: its
  entity's path, which is the creating run's path when the entity was
  created, empty for an entity the host created. The run's path changes
  only by P1/P2, never by later changes to its entity. Like the frame, the
  path follows creation, not ownership, so `detach` keeps it.
- **P4 – adoption.** A computation adopted (T3) under a path other than its
  own is adopted as one whose inputs changed, and takes the new path; a
  task spawned in a computation run under another path is replaced, as for
  changed captures. An empty path is the same as none.
- **P5 – suspension and copies.** The path belongs to the run, so it
  survives suspension; a fork or instance copies the run with its path.
  Re-entry (T11) never starts inside a path: the `finally` region makes the
  `dep` edges inside it non-re-entrant (§2), so a new run starts with its
  entity's path. Keep path regions narrow in computations: an invalidation
  inside one restarts the body.
- **P6 – metadata.** A path determines neither identity nor ownership: it
  labels effect occurrences and creations, and only P4 compares paths.
  Outside a body `with-path` runs `body` unlabeled.

**API change:** savepoints gain `instantiate`/`activate`/`abandon` alongside
the existing in-place resume, and `consume`/`dispose` (S8, S9).

---

### 8.3 Future extension: following forks

**Not normative: not implemented, not modelled, no consumer.** Deferred by
user decision 2026-11-30: the normative fork is frozen (§8.1) and mergeable.
Following will be specified and implemented when a vertical needs it. The
text below is the earlier decided design, kept unchanged for that work; it
would make a fork's mode `frozen | following`, with frozen the default, and
add the push link to the marker and to F1.

- **following** applies to **sources only**:
  - writes of the parent to a source `W′` has not written are pushed to
    `W′` as T2 ingress items, with their deltas;
  - the first local write to a source in `W′` shadows it and ends following
    for that source;
  - when the parent **closes** a followed source, the close is pushed too.
    When the parent **removes** it, following ends for that source, and `W′`
    keeps its last value as a local source;
  - the push link belongs to the marker and ends when the marker ends.

## 9. Settlement interface

- `quiescent?(W)` requires every run to have retired, every cleanup entry
  and outstanding resource to have cleared, and the ingress queue and
  pending work (including callback deliveries) to be empty. Check host
  starts already in flight at the seal as well. A start that passed
  admission keeps the fork busy until it is queued or running, so merge
  cannot miss it between the seal check and enqueue.
- `seal(W)` refuses new host admissions (T4/T5 from the host, T8) and
  host source changes (write, swap, deliver, post, semaphore release,
  append, close and rerun). Bodies and propagation continue. A waiting
  caller gets `::sealed`. A host change or start admitted
  before the seal but processed afterward records its refusal. An observation
  in that position delivers the refusal to the callback. Forks and instances start unsealed.
  `unseal(W)` is refused after release or a close request.
- `release(W)`: T21's request interface. `release-world!` returns nil;
  completion is reported by `on-complete`/`complete?` and rows left by
  `diagnostics/census`.
- **Requesting close.** `close-world!` requests closure and
  returns an opaque world cleanup operation, consumable by `await-finalization`;
  host observers may subscribe/withdraw. No generic close-ticket protocol and
  no normal-body wait are added by this phase. Repeated close/observation sees
  one terminal outcome; withdrawal affects only that subscriber.
  **Origin versus target:** `close-world!(child)` invoked in a parent slice
  returns a parent-origin observation capability targeting that child. The
  parent's finalizer can await it if the downward owned-join check passes.
  Origin does not become the child's identity merely because it is the target.
  All observation capabilities for that target share its single physical close
  and stable terminal outcome; a new observer does not restart physical close.
  A copied parent-origin capability still fails `::forked` when awaited in a
  child, even if that child is its target. A host caller must explicitly select
  the observation-origin world, by an explicit origin argument or selected-world
  binding; the target is never an implicit origin. Host subscription/withdrawal
  requires no engine slice and grants no authority to await in another world.
  Origin selection also does not bypass the target ownership/join restrictions.
  An unborn instance admits close by its designated owner. This authority
  survives automatic E4 discard when activation finds the designated owner
  already released, and exists even without an accepted child reservation.
  E4 discard abandons the instance's copied work.
  Terminal close needs all local root-subtree obligations/resources and owned
  child acknowledgements. Record a pending child before dropping its live
  ownership marker; admission before close with publication afterward still
  requires disposal and acknowledgement. Acknowledgements that require an owner turn queue ingress
  after releasing the child gate; never acquire a foreign gate while holding one.
  Production counters/sets track pending work independently of verify-only row
  census. Root-owned fork references remain weak in ordinary lifetime; a pending
  close may hold its target until acknowledgement, then clears all controllers,
  release closures, world references and subscribers, retaining only the outcome.
- `diff(W′)` reports each changed inherited source with its value at the
  basis and its current value. The child records the basis on its first
  copy, before it changes the row. A source created in the child is absent
  from the diff.
- merge entry point: refuses unless `W′` is quiescent and sealed. Merge
  semantics, stamping, durability and recovery are the settlement layer's
  responsibility. The engine's `merge!` (L12, signals only) keeps, for each
  inherited source the fork touched, `[identity version-number]` at the fork:
  the change and conflict checks compare version numbers, and the write goes
  through the identity resolved in the parent (MVCC).
  Only the recorded parent is an eligible target. A different family
  throws `::invalid :lineage`; another world of the same family
  yields a refused merge. Every changed source must still resolve to an open
  signal in the parent. For an eligible signal changed on both sides, the
  caller's pure resolver takes the source identity, basis value, parent
  value and child value under both gates. Its return supplies the merged
  value. Returning `::refuse` or throwing refuses the entire batch. The
  default resolver refuses each conflict.
- **When a merge commits (B3, 2026-12-03).** `merge!` decides in one item of
  the parent, holding the child's gate from the guard check through the
  writes and the child's close request: the guard (child sealed, quiescent,
  born, not released; parent live: not released, not shut, no close
  requested, not sealed), the diff and the resolver, the writes (T2 each,
  in id order) and the close request. Synchronous parent watches run under
  both gates after all writes and the child's close request. The merge
  commits with that item: a `true` result means every adopted write is in the
  parent's log and the child takes no further change (a world with a close
  requested refuses `unseal`). Physical close of the child (T21 in it, its
  cleanup and its owner's acknowledgement) completes later, asynchronously,
  like any requested close.

**Transfer of ownership.** A child owned through a root scope may
move to another owner in the same family. The new owner first reserves a
child obligation. Under the child's gate the old owner retargets its
completion token and releases its own obligation. The new owner's holder
is queued before the child can complete. The token move produces no log
item; failure rolls back the reservation. Transfer refuses a completed,
released or scope-counted child, a new owner that is released or complete,
the current owner, the child itself, and any move that would form an
ownership cycle (including through a designated owner awaiting acceptance
or an outstanding cleanup join). Transfer leaves lineage unchanged.

### World stores

Fixed on 2026-12-29. A change of these rules is made here first, with its reason in
`docs/history/world-stores-plan.md`, and only then in code.

A world can hold versions of external stores: a Datahike database, a Git
repository, a Geschichte workspace. This part says what a layer over the engine
keeps to so that such a store follows the rules of this specification. It adds
no transition to sections 1–8. The layer uses application state with
`init-state` (F7), `await-op` and `on-complete`.

**The principle: values, and few references to them.** Versions, entries, store maps and
change sets are immutable values. Work is done beside them and yields a new value; one
compare-and-set makes it visible, or it is done again. This is what `swap!` does
with a persistent data structure. Four things change, and nothing else may:

| What | Changes how |
|---|---|
| the store map of a world | by compare-and-set, in one commit of that world (V4, V12, V14) |
| a canonical branch | by the application, or by a compare-and-set in the store (V13) |
| a private branch | during the one attempt that made it (V7); after that it is only removed (V10) |
| a holder | entering and leaving; once sealed, nothing new enters (V9, V10) |

A garbage collector would make the last one unnecessary, but a store does not see which
versions a world refers to. A landing reads its source and changes only its target.
**Protection is independent:** whoever needs a version makes a branch of their own for
it, while it is still protected by another. A target may stage its new branches under
a temporary holder and accept sole cleanup responsibility in the landing item (V12). A layer
that needs another mutable thing needs a change of this specification first.

**Vocabulary.**

- **version**: a plain value that names one exact, durable state of a store. The
  store can open it without knowing who made it. It protects nothing.
- **canonical branch**: the branch that the application uses. A **private branch**
  is made by the layer, and only the layer writes to it.
- **registration**: a store and its canonical branch, by an identity that is the same after a
  restart, and the version with which the store was registered, its *origin*.
- **entry**: `{:id :reg :version}`, an immutable value. `:reg` is the
  registration. `:id` is unique; entries are compared by it.
- **store map**: `{sid entry}`, in the application state of the world. Only the
  layer changes it, in one world-state operation each time (a *commit* below).
- **operation**: a physical use of a store.
- **holder**: the record that answers for private branches and operations (V9).

#### Versions in worlds

- **V1 – registration.** `register!(world, sid, store)` adds an entry with the
  present head of the canonical branch, and is refused if there is none. (A fork that is to begin with a
  retained version gets it at its birth, V9.) In every store map a `sid` keeps its registration, and a canonical branch has one `sid`: a commit
  that would break this is refused, here and when a change set lands. There is no unregistering. The layer never deletes a store.

  `store-ref(world, sid)` names this *binding*. A binding starts when a previously
  absent sid is installed. It is inherited at a cut and survives changes of entry
  and version. A separate installation gets a fresh binding, even for the same
  store and origin. All V3 and V4 effects accept a sid or a ref. A missing sid
  gives `::unknown-store`, a ref with a different or missing binding
  `::wrong-binding`. Neither falls back to the backend head. Only the host
  chooses providers. A ref carries no grant.
- **V2 – the cut covers stores.** Application state is copied at the cut. So a fork, a
  copy and an instance have the store map of that moment, a commit in one world
  is seen by no other, and copying a world makes no access to a store. (Work that a
  fork inherited can make one as soon as it runs. An anchor can begin with other entries, V9.)
- **V3 – read.** `view(sid, f)` is an effect of a task. An attempt takes the entry of the
  executing world and runs `f` on an immutable view of that version, in an
  operation. A version that is gone is `::version-gone` and never an empty result. If `f` fails,
  and the store finds that a part of the version is gone, that is `::version-gone` too, with the error of
  `f` as its cause. (Nobody looks for missing parts otherwise.) The host can read a version in the same
  way, through a holder that protects it.
  Host `view-many(world, sids, f)` resolves every binding from one map,
  holds one operation through all nested views and delivers a single result.
  A policy must allow read on every requested binding at use and delivery.
  Unchanged review guards use read authority and carry `:operation-context`
  identifying the enclosing prepare, adopt or publish operation.

  **Tracked reads.** In a computation, `track-version(sid)` records a T7
  dependency on the binding and returns its exact version. `query(sid, f)`
  records that same dependency and starts a read as above, in one slice.
  `track-ids()` depends on the set of registered sids, including the empty set.
  Use it to depend on absence. In a task these are snapshot reads (Q1).
  Queries can suspend. The view is valid only during the call to `f`.

  One commit installs the whole new map and invalidates every changed
  dependency under the same gate, before another slice or cut. Compare entry
  **ids**, including when two versions are equal. Invalidate membership only
  on insertion. A failed attempt and an unchanged refresh have no effect.
  A changed dependency invalidates the entire dependent computation (T2, T7,
  T9), including a run waiting on another store. An old completion cannot
  become its current answer. A replacement reads the new entry even on
  incremental re-entry at the tracked site. Cancellation and retirement obey
  V5 and V9. The private dependencies never participate in signal merge (L12).
- **V4 – write.** `write(sid, f)` is an effect of a task, in a fork. An attempt
  1. takes the entry `e` of the executing world;
  2. in an operation, makes a new private branch at `e`'s version, runs `f` on it,
     and takes the new version `v`;
  3. in the slice that resumes the task, in the world that executes it (B6), commits:
     if the map still has `e` at `sid`, it gets a new entry with `v`. Else this is
     contention, and a new attempt begins.

  The commit *is* the write. Before it, the write has not happened, neither for this
  world nor for one forked from it. If `f` throws or the task is cancelled
  first, it never happens. After a number of contentions that the caller can set, the
  effect fails with `::contention`. It returns what the successful attempt's `f` returned.
- **V5 – forks during an operation.** The operation delivers its own errors as data, so a
  `::forked` thrown at the `await-op` is the engine's (§8.1, inherited work),
  also when it was queued before the cut. It begins a new attempt and
  does not count as contention. A world derived after the operation fired
  takes the result and commits, or not, for itself. A fork-local retirement
  (F6) and a cancellation begin no attempt.
- **V6 – what `f` may do** (an obligation of who writes it). It uses only the store and the
  branch it is given, waits for all it begins, and returns plain data. It expects to run
  more than once. The layer refuses calls to itself inside `f`, and has no
  `view` or `write` in a computation (`spin`). A query is a repeatable, pure
  read and returns realized data. The host must restrict access to a world,
  its copies, and cached data derived from it. It must check current grants at
  admission and delivery, including delivery of cached results. A reactive
  dependency is neither a permission check nor a record of review inputs.

  The trusted host can install one live `set-access-check!` callback before
  registration and any cuts. A V3 or V4 attempt must then have a positive
  decision at use and again for the executing world at delivery, before
  returning a result, propagating a provider error or committing a write.
  Anything except literal true refuses. A refused write never updates the
  world map. Its holder still owns any private branches. The callback consults
  current policy outside the snapshot. A fork inherits the callback itself.
  A membership check receives the ids in the executing world as `:sids`,
  so the host can check the actual cut without authorizing omitted bindings.
  For restore (V9), preparation (V16) and adoption (V12 and root activation),
  check the requested entries before use and the proposed result before accepting
  it. Use the parent's policy for restore and the target's for the others.
  An unchanged review guard always requires only read permission, including
  when other entries in that decision change.
  For publication (V13), check the plan at preflight and again before each
  physical move. Refusal preserves any earlier acknowledged prefix. A check
  cannot by itself exclude a concurrent policy change during dispatch.
  The host still owns setup, including registration and inspection of the map,
  and must mediate access to computed data after it leaves a store effect.
  Reading a cached computation need not invoke an effect at all.

#### Protection

- **V7 – a branch per attempt, a complete version.** No private branch is written by two
  attempts. `v` is taken when the store has durably all that `f` did. It is the head of the
  branch that `f` was given, it has the version before in its history, and it names
  everything that belongs to a version of this store. (In Git, that is a file as Git stores it, after the
  conversions that the repository defines.) If not, for example because of an
  uncommitted file in Git, the attempt fails.
- **V8 – protection.** A version is protected while a branch that exists has it in its
  history. An operation uses a version, and makes a branch at it, only as an operation of a
  holder that protects it (V10).
- **V9 – holder.** A holder has
  - its *anchor*, a world, or none if it belongs to the host (V15);
  - its parent: the holder of the world from which the anchor was forked, or, if that has none, the
    *session's holder*. This one has no anchor and is never sealed: the engine holds a host fork weakly, so
    something has to keep an anchor, and what is owed for it, reachable;
  - its children, its running operations, and the names of its private branches.

  `fork(world, {holder})` makes an anchor: a host fork with the default owner, whose
  `init-state` installs the holder and the store map with which it begins, its *base*. That
  is the map of the cut, in which the host can replace entries by others of the same
  registration, with a retained version (V15) or a host-protected checkpoint.
  The JVM option `:begin {sid {:identity physical-key :version checkpoint}}`
  names only existing registrations. The host authorizes and protects the versions
  until the operation has physically finished. The layer verifies identity, retains
  each checkpoint in the new holder and opens it before making the fork. Failure
  leaves no usable child. A replaced version receives a fresh entry ID and the child's
  inherited readers of that entry become stale before they can use a cached result.
  Entries outside the selection come from the cut. A restore is a new fork base,
  so writes there cannot land over an advanced target without preparation.
  **Resuming unfinished work.** A host with a durable record of the original
  cut A and last completed step B may supply `:review-basis` A alongside
  `:begin` B. These are complete maps of protected checkpoints, never entry
  IDs or proposed registration changes. A and B must have the same nonempty
  domain as the authorized parent cut M after exclusions. Their physical keys
  agree with M. For every sid the provider proves A is B or an ancestor of B.
  The child retains B independently, including its protected history, and
  opens both checkpoints before acceptance. The host authenticates the
  original record and its scope. Ancestry alone cannot establish provenance.

  The child starts at B, with A as its base. A checkpoint equal to M at the
  fork item uses M's entry. Equal A and B share one entry. Other entries
  receive fresh IDs, so a mismatch with M conflicts even when M equals the
  last step. Every unchanged member is a required V11 guard on this anchor.
  Consequently a resumed write lands on the unchanged parent. A moved write
  needs V16 and a moved guard prevents acceptance. This option never changes
  an existing world's base or the meaning of an ordinary `:begin`.

  **Restricted fork.** A trusted host may start new work with fewer bindings.
  For cut map M, exclusion set X contained in dom(M) and replacement map B
  disjoint from X, the current map equals (M minus X) updated by B. It is
  also the base except on the explicit resume path above. The JVM option
  `:exclude` names X. Every excluded sid loses its local
  ref in the child. Membership and affected entry dependencies invalidate
  before child work runs, and inherited operations cannot deliver across a
  missing or replaced binding. Reattaching a sid creates a fresh binding.
  Exclusion generates no deletion and alters no existing guard, retained
  review or parent entry. A guard that requires an excluded sid still fails
  against the child. Approval of a child delta must independently establish
  that the same projection is still authorized.
  This rule cannot erase previously learned data. A host may project only
  for new work authorized to inherit the remaining computation and its
  history. If authority for that history is lost, start a fresh world.

  Any other derived world has the holder and base it copied. A world without a holder
  becomes an anchor with its first entry, in the same commit, with an empty base and the session's
  holder as parent.
  A world's holder is never replaced.
  - **Admission.** A child, before its anchor is forked, and an operation, before it
    touches the store, enter the holder. A sealed holder refuses: `::closed`.
    Such a child has no holder, and its host's actions do not run. Entering and sealing are ordered. An operation that needs several holders enters all
    before it touches a store, or none. One that was admitted finishes, and can still
    record and make branches after the seal.
  - **Leaving.** An operation leaves when the store has physically finished it: a
    cancellation, an interruption or the return of a call are not that. A child
    leaves when its deletion is finished (V10). A construction that certainly failed,
    of an anchor or of a retained change set (V15), seals its holder, and the layer deletes it.
  - **Construction.** An ordinary fork takes its parent and enters it in the fork
    item, so a first registration comes before both or after both. A checkpoint
    restore requires existing immutable registrations (V1) and enters that stable
    parent before acquiring the holds, outside the fork item. The layer learns what became of a fork also when its caller was interrupted. An
    accepted anchor, also one that an exception reports (F7), is kept reachable by its holder
    until it has completed.
  - **Names.** The name of a branch is unique and never used again. It is recorded before
    the store is asked to make the branch.
- **V10 – deletion.** `close!` seals the holder and requests the release of its anchor.
  If the layer learns that the anchor completed without it, that seals the holder. When it is sealed and
  1. its anchor has completed, or it has none,
  2. no operation is in it,
  3. it has no child,

  the host's actions that still need the stores run, then the holder's branches are removed, then
  the host's hooks run, and then the holder leaves its parent. This is done by one
  thread at a time, outside every gate, and is not itself admitted (V9). A step that failed
  stays owed, stops those after it, is reported and can be asked for again, through the holder or one above it: a
  construction that failed gave nobody its holder. Steps that
  succeeded are not repeated; a host action that can take effect and then throw has to tolerate it.
  A bounded number of deletions run at once, so an action does not wait for another action or deletion.
  A child whose anchor has another owner is not closed with this holder; the
  deletion waits until its owner closes it. `close!` does not wait. It returns something to wait for, whose deadline ends the
  waiting and not the obligation, and which names what is outstanding.

  It follows that **every version in the map of a world can be opened while the
  world's holder is not sealed**, and by an operation until it leaves. The version was written or
  landed under this holder, or it was inherited from a parent holder, which waits for this one,
  or it is on the canonical branch. A copy under another owner that outlives the holder can still have
  entries, and even commit one that had been queued. It cannot use them:
  every use enters the holder.

#### Landing

- **V11 – change set.** `changes(world)` compares the store map with the base and gives an immutable
  value: for each `sid` whose entry differs, the entry before, or *none*, and the one after.
  Whatever is reviewed, approved or tested is this value. What the world does later is not in it. A
  part of it, by `sid`, is again a change set; each part is decided alone. The host can add
  entries that must be *unchanged* in the target; every part keeps them. Such an entry is one with
  the same entry before and after, and is treated like the others. A resumed
  anchor (V9) includes every unchanged basis member automatically.
  A change set is used through
  a holder that protects it: its world's, or its own (V15).
- **V12 – landing in a fork.** `land!(target, changes)`, where the target has holder `K`:
  1. In one operation of `K` and of the change set's holder, make a private branch of `K`
     at each version after, unless `K` protects it already.
  2. In one commit of the target: if each `sid` still has the entry before, or none, set all
     entries after. Check V1 uniqueness against the resulting map in the same item.
     Else nothing. The fork base stays as it was, so a new registration is still new upstream.

  A change with no entry before requires a target binding from the host. The layer
  checks physical identity before accessing versions. The host authorizes the binding
  and keeps the provider available through deletion, independently of the source.
  Stage these roots privately. Neither a failure nor a lost comparison installs a
  provider. The target accepts them with the registration, before staging can end.

  So all of it lands or nothing does. The target's own writes meet V4.3. The
  operation ends when it is decided, and the decision is kept for a caller
  who stopped waiting. Branches of a refused landing are waste, which `K` removes
  at its end. The source is not changed by either outcome, and can be closed at any time. A target
  that is released at the same time can take the landing with it, as any other write.
- **V13 – landing in a root world.** A root world's entries are on canonical branches, and it
  has no `write`. A root landing takes a retained change set (V15) that the host has recorded durably
  with the order of its stores. For each store:
  - *publish* moves the canonical branch from exactly the version before (for a store that has none:
    its origin) to the one after, in one step of the store, which fails for any other head, also
    for a descendant or an ancestor;
  - what the store shows beside the branch, as the files of a Git worktree, follows, and can be repeated.

  Then the target takes the new heads (V14), and new stores with the registration, and so the origin, that
  the change set has.

  *Landed* means: the canonical branch has the version after in its history. Versions are never made
  twice, so it does not matter who asked. A lost reply is *unknown* until the attempt can no longer
  take effect; then the store is asked. So after a crash the stores say what was published. They do not
  say whether the host had allowed it, or whether a new store was adopted: a store registered below and never written
  counts as published from the start. The host records such decisions itself. Until everything is settled, or
  the rest is given up, it does not close the change set.

  Refused before the first publication: a `sid` or a canonical branch that the target has with another
  registration, an *unchanged* entry that differs, and a store that cannot publish a version as it
  is. An *unchanged* entry is checked and not published. Before each publication the host can check
  once more, and refuse. Each publication is atomic, several together are not: if one is refused after another landed, or the target does not take
  an entry, the outcome is *incomplete* and names what landed and what is owed. Nothing is undone.
  The rest is a change set, to be prepared again or dropped.
  Call `publication-plan` on retained changes with an explicit vector ordering
  every backend write once. A new registration whose version equals its origin
  has no backend write. An attachment alone can have empty order. Supply authorized
  providers for exactly the absent-before names. Compare their origins before
  dispatch. Publication leaves these names absent. Only after a durable host
  membership decision may `activate!` install them at canonical heads containing
  the proposed versions. Repeated activation accepts matching registrations.
  A restart may privately retain and observe them with `recover!` before activation.
  Neither publication nor recovery grants membership. Persist and authorize that data, including the
  session and read dependencies, before calling `publish!` with the root,
  retained changes and approved plan. Only the host can serialize changes
  to unchanged dependencies across a sequence of backend comparisons.
  Each changed store must advertise an atomic expected-head operation.
  A stale comparison leaves that store in `:remaining`. A lost reply lists
  the uncertain sid separately in `:unknown`. The `:published` vector
  contains only acknowledged successes. Recovery must reconcile unknowns
  and refresh the root before resuming. Never retry a whole plan blindly
  or close the retained holder while recovery might still need it.
- **V14 – refresh.** `refresh!` sets entries of a root world to heads of the canonical branches. It
  reads the heads and commits if the entries are still those it saw, else it reads again, up to a number of
  contentions as in V4; after a publication, giving up leaves the landing incomplete. An
  entry whose version is the head stays the same entry. The heads are read one after another, and can have
  moved on since. The application writes a canonical branch with its own connection; a world sees
  that only through a refresh.
- **V15 – retaining.** `retain!(changes)` makes a holder without anchor, below the
  session's, with a private branch at each version after, also of *unchanged* entries; the versions before are in their
  history (V7). The host
  can read, land and prepare the change set when the world it came from is long gone. It ends with
  `close!` only. It exists when all its branches do; before, it is only something to clean up.
- **V16 – preparing.** `prepare(changes, target, f)` makes a new retained change set against
  the entries of the target, taken in one read, for a root world after a refresh. For each `sid`:
  - *merged*, if the target has another entry than the one before, or the host names the `sid`: `f` gets a
    new private branch at the target's version, and views of the entries before (if there is one) and after, and
    writes the new state there (V6, V7). The target's entry becomes the one before.
  - *carried over* otherwise, with a branch of its own.
  - An *unchanged* entry is independently protected. Refuse a changed dependency.
    The host must revalidate its decision before supplying a new review.
  - A store that neither the target nor the change set's base has: the present head of its canonical branch takes the place
    of the target's version. If that is no longer the origin, it is merged, and the head becomes the origin.
  - *Refused* if the target has another registration including another origin, if a name
    aliases an existing registration or if an entry before is now missing. A new registration
    already present in the target requires an explicitly requested merge against the
    same registration. This yields a new comparison against presence. With both sides
    absent, preserve the absence comparison and use a target provider as in V12.

  The resolver receives immutable before (if present), proposed and target views,
  and the writer. For a new registration there is no entry before. Its proposed
  origin view supplies a common base for detecting overlapping edits. It must throw to refuse. The result protects its target base
  through V7. A resolver need not preserve the proposal's history. Keep the original
  review separately if it is still needed.

  The operation enters the holders of the change set and the target, and the new one. After the refresh neither
  source nor target is changed, and no world is made. What was approved was another value.

  Discarding needs no rule: a change set that is not landed changes nothing.

#### Obligations of the host and the store

- **Faults.** The rules hold when a store, `f`, an action or an `init-state` throws, when a caller is
  interrupted, and when tasks are cancelled and worlds released at any time. A process that ends is V18. If the
  runtime itself fails, because it has no memory or cannot start a thread, nothing is promised to
  that process: end it, and V18 holds.

- **V17 – collection.** From its registration on, as long as a holder can reach a store: its
  canonical branch only grows, and no collection drops history that a branch still
  has (Datahike: no `remove-before`; Geschichte: never). A collection that overlaps the making and
  removing of branches keeps whatever was protected all the time, and whatever was published since it
  began. Datahike does so for collections in the writing process: it reads the list of branches once, a removed branch
  leaves its head, and new objects are spared. Where a store does not (`git gc`), no
  collection runs while a holder is open or being deleted. A store that cannot open every
  protected version completely cannot be registered.
- **V18 – crash.** The name of a private branch says which session made it. A host that wants to
  clean up after a crash records its stores before their first branch. When a session has physically
  ended, it can list and remove the session's branches, after it settled every landing it
  recorded (V13). To go on with a recorded change set, it retains it first, in its new session:
  until the host removes them, the old session's branches protect it in place of a holder, V17 holds for them, and
  nothing removes them meanwhile. The layer removes none on its own.
  The JVM publication plan records the exact root names per sid. Format 2
  represents an adoption by an explicit nil `:before`. Accept unversioned
  0.2 records for recovery only when every entry already had a registration.
  Reject unknown formats and mixed records before provider access. After
  establishing that the old operation cannot still run, the host calls
  `recover!` with a freshly registered root and the recorded plan. Require
  the same physical identities. Bind fresh entry IDs and acquire new holds
  before reporting observations. Recovery neither publishes nor authorizes
  reuse of the old approval. Inclusion concerns history only. A guard that
  has advanced is divergent, even when it still contains the old version.
- **Application state.** The host's `init-state` and its changes of the whole state keep the layer's
  fields.

In a body only the effects of V3 and V4 are allowed.

**Not promised.** Signals and stores do not land in one commit: `merge!` (above) moves
signals and never the store map. Landing in several canonical branches is not atomic, and
*unchanged* entries can change between the check and a publication, unless the host excludes that. An
effect of `f` outside its store is not undone.

#### What is proved and what is tested

`holder-delete-safe` (`formal/src/spindel/layer2/settlement.clj`) proves that a deletion in `HolderReach`
implies the seal and the three acknowledgements: *worldDone* is V10.1, *hostDone* V10.2, *pending* V10.3.
Its deletion is one step, and it has no child that was never forked and no holder without anchor; the
layer's trace gives them as a world that is complete from the start. It does not prove that a deletion comes. The three conditions have to hold before the
first removal is tried.

`docs/history/world-stores-model.clj` runs V1, V2, V4 and V7 to V16 as a transition system in random order. After every
step it checks that what V10 and V15 promise is protected, that each commit met the entries it relied on and
lost no other, that no write is lost, that canonical branches only grow, and at the end that every holder
is deleted and no private branch is left. It has errors to put in. In it the protection of stores does not need
V10.1, because every use enters a holder; the condition is there for the host's actions. It leaves out
V3, V5 and V6, crashes, lost replies, owners other than the parent and the root, and all that a real store does.

Application state is outside the formal model (F7), and engine replay does not look into it. So the
layer's commits, and all rules about stores, are tested: the first against this model as
oracle, the others on each supported store.

---

## 10. Implementation design (non-normative)

**Evidence.**
- From 2026-10-28 to 11-02:
  - `simple` ran at 50–145× missionary;
  - the compact owned path at 8–12×;
  - the public owned path at 17–56×, dominated by scope and binding
    transport.
- The hot-path spike of 2026-11-03 (a spike branch, about 470
  lines; results in `.internal/bench/`):
  - median paired ratio against `m/cp`, ≥ 5 interleaved trials;
  - the spike is serial (D0), uses mutable rows and the epoch / pending
    scheduling of §4.5, and has no forks, cancellation trees, ranks or weak
    handles.

| case | JVM | Node |
|---|---|---|
| fanout 100 | 0.25× | 0.21× |
| chain 50 | 0.33× | 0.44× |
| diamond | 0.20× | 0.06× |
| fanin 50 | 0.13× | 0.03× |
| switch | 0.34× | 0.36× |
| switch-reactive | 0.26× | 0.08× |
| child per run | 0.39× | 0.27× |
| task lifecycle vs `m/sp` | 2.6× | 0.19× |
| task await vs `m/dfv` | 1.3× | 0.34× |

Allocation per update on the JVM was 0.25–0.97× missionary for the reactive
cases.

**Design.**
1. **Rows are mutable objects:** object arrays with fixed field offsets
   (`impl.rows`), linked to each other directly; there is no per-world
   table of rows outside the verify registry (`W-REG`, kept only in
   `:verify?` and `:verify-rows?` worlds). Retention bookkeeping uses
   counters and intrusive lists.
2. **The gate:** one per world. On the JVM it is a lock that host threads
   only *try* (H2), with a scheduled drainer on the world's executor. On JS
   it is the event loop. Edits are in place, with a journal only where a
   refusal can follow the first write.
3. **No event queue for local completions.** §4.5's mark and settle phases
   are counters on rows and edges. A computation whose `pending` reaches 0
   either runs (`needs-run`) or is cleaned. Only host ingress uses the MPSC
   queue.
4. **The ready-await fast path** (T6) returns the cached value
   synchronously.
5. **Dependency edges are reused across runs:** a run walks its previous edge
   list by `at`, and allocates only where the dependencies diverge.
6. **Activation is lexical:** the body closure binds its run row, so effects
   need no ThreadLocal or `binding` (B6). A world field holds the active run
   for non-lexical calls.
7. **Ranks (I12)** are maintained by height adjustment on edge insertion, as
   in self-adjusting computation. The spike must measure the cost of this on
   `switch`.
8. **Lazy invalidation (Q2)** via hot counts: observers plus hot creditors.
9. **Ids:**
   - creation keys `(site, ordinal)` or `(site, keys, ordinal)` (§5.2),
     where `site` is a macro-time int; row ids come from the family
     allocator;
   - keywords and UUIDs only for serialization;
   - no `random-uuid` on hot paths.
10. **Rule R incrementally:**
    - a reference count (`REFS`) per row over the edge classes of §3.2; a
      row whose count reaches 0 is queued (`W-RQ`) and processed before the
      transition commits (demotion, cancellation of an unretained running
      task, unregistration);
    - ranks make `dep` edges alone acyclic, but every retention cycle passes
      through a creation (a computation's basis or adoption lists, or a
      scope owning tasks), so counts alone never reclaim one, for example a
      creation that awaits its creator;
    - **backward search** decides the rest. A row that may have lost its
      last root path is queued (`W-PURPLE`) and, once `W-RQ` is empty,
      searched backward over its §3.2 retainers until a root (§3.1). A
      search that finds one proves its path live; one that finds none has
      explored a set closed under retainers that holds no root, which is
      therefore outside `live` as a whole. Each batch of `W-RQ` rows (the
      non-idle computations and a computation's running tasks at count 0)
      and each set of dead sets a pass finds is one round of §3.3: the
      rows outside `live` they lead to are added (a forward walk over
      §3.2 successors, each searched backward), then every alive run of
      the round is cancelled (step 1.2; a current computation run's
      waiters fail with `::cancelled` and the armed dep edges on it are
      invalidated, the model's debtor side) and only then every non-idle
      computation demoted (step 1.3), each newest first, the model's table
      order. A demotion still cancels the tasks of its basis that a root
      holds. Each dead scope queues its parent once. One search memo
      serves a whole `rule-r!` call for the rows found dead, which stay
      dead; the rows found live are forgotten after each round, since that
      round's demotions may cancel tasks that roots held and so shrink
      `live`. The two queues alternate to a fixpoint inside the
      transition. The search is iterative and reads rows without copying
      them in a fork;
    - the retainers come from reverse pointers, one per §3.2 in-edge: the
      edges on a debtor (`OUTS`) and their creditors, a creation's creator
      (set while it is in the creator's basis or adoption lists), the
      holders of adoption baselines on a row (a persistent multiset), a run
      scope's run, a scope's children, the runs of a scope's tasks, an
      activation's run, and root markers (pins, observe edges and host
      waits, the root scope, open explicit scopes, and for roots 5 and 6 the
      entity of a run parked on this world's own armed savepoint or on the
      pending activation). After T21 only the open scopes of runs already
      in cleanup remain, and root 6 is empty (the wind-down cancelled every
      parked run). Verify mode checks them against the §3.2
      reference at every search (Lemma R);
    - a row is queued when it loses a retainer: a reference count decremented
      to a nonzero value (not a *move*, where the same holder takes the
      reference over in the same step: a T11 cut turning an edge into a
      baseline, a re-await consuming it); a scope that closes (its parent);
      a run that ends (its run scope and that scope's parent, or its task's
      owner scope when the run scope was never materialized); a savepoint
      that fires (the parked run's entity); `detach` (the old owner scope);
      a fork (the entities of the runs parked on the parent's armed
      savepoints, root 6 staying with the parent); a dead scope (its
      parent);
    - detach after removal (§3.3 step 2, 2026-12-02): a computation
      records, weakly, the rows it still owns once they leave its basis or
      adoption lists; removing it gives each one that survives `owner :=
      none` (a source is also closed), wherever Rule R removes it (T21 or
      any other pass). Verify mode flags a surviving row whose owner is a
      removed computation;
    - a computation the search demotes while other dead rows still count
      it, and that has nothing to keep it, is removed when its count reaches
      0 (`W-RQ`), not before.

    The proof obligation is that the removed set equals the complement of
    `live ∪ cleanup ∪ §3.4`. The search's part rests on the reverse
    pointers being exactly §3.2 reversed and on every loss of a retainer
    queuing its row.
11. **Per-row MVCC versions** with owner epochs (§8.1, Representation):
    the owner saves a row's state as a version before its first change after
    a fork that can still read it, and a fork copies what it writes into its
    own copy map. Inherited resources are activated lazily.
12. **Handles:** in production a row holds its live handle strongly, so the
    host GC frees row and handle together and nothing depends on their
    collection. In verify-registry worlds a row holds its handle weakly and
    each handle has one Cleaner or FinalizationRegistry registration whose
    callback only requests T19 (H1, H2: collection actions never drain a
    world); so does a router's handle in every world. Watchable sources
    hold their handle weakly in every world and track it through a source
    token in the lifetime metadata (`impl.lifetime`); their T19 is a
    metadata job. A pending publication's collection requests S7 the same
    way. What stays on the collector under H2's metadata exception: the
    lifetime-monitor updates of a collected watch owner or capsule; the
    world collection action's capsule-index walk and its wait for the
    family ownership monitor; a collected atom's walk of the family's worlds
    before it requests sweeps; a collected token marking its cell dead
    before it requests pruning; the savepoint seed-count eviction; and the
    DOM hoisted-constant cache eviction (`placed-constants`).
13. **Logging and direct compilation:** trace and debug logging is elided at
    compile time; bodies that cannot park are compiled direct.
14. **Task captures:** a task runs its body once, so its row drops the body
    once the first slice starts, and keeps its captured inputs only where a
    computation may adopt it (§5.2) or in verify mode, where the projection
    reads them. A long-running task therefore does not retain what it
    captured, e.g. the head of a sequence it walks (C0).
15. **Control signals without traces:** `::cancelled`, `::closed`,
    `::released`, `::sealed`, `::forked` and `::unborn` are signals, made once per
    affected row; on the JVM they carry no stack trace (a trace per retained
    row cost foerster's benchmark ~1 GB of a 1 GB heap).

### Diagnostics

Tooling, not semantics: nothing here is an item, a transition or an
obligation, and an engine whose diagnostics are never called does no
diagnostic work.

`diagnostics/census` returns an
immutable map of counts read under the receiver's world gate:

| Key | Count |
|---|---|
| `:worlds` | entries in the world family's weak registry (every live world of the family, parent and siblings included) |
| `:runs` | the receiver's unretired runs (C1); a fork not yet entered still counts the inherited runs its first entry retires (T28) |
| `:pins` | distinct rows the receiver pins |
| `:watches` | entries in the receiver's weak watch index |
| `:handles` | logical handle allowances of registered computations, tasks and sources, inherited ones included; nil without a row registry |
| `:rows-by-kind` | registered rows by `:scope`, `:computation`, `:task`, `:run`, `:source`, `:edge`, `:activation`, `:resource`, the administrative root scope included and absent kinds omitted; nil without a row registry |
| `:complete?` | W1, as `complete?` |

The map holds only keywords, numbers, booleans and nil: no row, handle or
world. The read neither enters ingress nor drains work, so it may sample a
released world with pending cleanup or a complete one. Weak entries may await
finalizer removal. A call from the receiver's own gate reads in place; a call
while processing another world is refused (B7). Census measures current
retention and does not itself check I11.

`(world {:verify-rows? true})` keeps the verification row registry and its
reclamation bookkeeping without the commit log (§11, item 4), the ownership and
close journals, the payload interner or the commit observer. Forks and
savepoint instances inherit the mode. `:verify? true` keeps the full
verifier and implies the registry.

---

## 11. Verification plan (non-normative)

Shaped by the ansatz feasibility read.

1. **The ansatz model.**
   - Rows are structures in association-list maps.
   - One generic `Reach succ roots` inductive is reused for `live(W)`, for
     blockedness and for L5.
   - A fuel-bounded worklist returns a `converged` flag. Proved:
     `converged ⇒` the result is sound and closed, hence equals `live`. The
     oracle asserts `converged`. Fuel sufficiency is proved for normalization
     (P1/P2), cascades (P4), reactivation (P6/P8), the obligation reach, the
     scope subtree and ancestors, the cycle reach and the blocked set
     (Derive). It is open for the I12 raise loop, the dirty cone and
     `cur-scope`. There, fuel is a parameter and convergence is checked by
     flags.
   - `step : World × item → Outcome` is sequential (D0). Items are slice
     effects with opaque continuation ids, completions, scheduling choices and
     ingress items. The step is `world-step w it = then-rule-r (raw w it)`: `raw`
     (host guard, `transition`, `any` losers cancelled), then Rule R.
   - Preservation is proved once, for the base invariant `well-formed`, as a
     tree of lemmas that follows the step: primitive table edits, the
     composites built from them, the transitions, Rule R. The tree is restated
     over an arbitrary part `Q` of the invariant (`pres.tree`). A part
     supplies only what is its own: one lemma per primitive edit it must be
     checked against, the facts it needs at particular points of a step, and
     hand proofs for the few composites where it breaks and is restored
     inside the composite. The core of the invariant is a chain of 13 nested
     links (`chain-start` … `chain`), each adding one campaign's parts.
   - No Mathlib: Init's `List` lemmas suffice.

   Size: about 81k lines in 77 namespaces grouped by topic
   (`formal/README.md` has the map, the name legend and the old names); about
   6,200 theorems are written by hand and about 10,600 are generated from the
   tree for the parts (kernel-checked like the rest; 16,816 in all,
   2026-12-01).

2. **Safety.** The model's top invariant is
   `inv w := chain w ∧ i5-seen w ∧ inv-i9 w ∧ inv-i10-slice w ∧ i3 w`
   (`spindel.top`). Proved: `inv-empty`; `inv-step` (every item, accepted
   or refused, keeps `inv`); and `reach-inv` (every world reachable from the
   empty world by steps satisfies `inv`).
   - Covered by `inv`: I5, I9 (synchronous finalizers), I10, I12 (the
     rank order; see I12), I14, and I4's second half; I1 as the model reads
     it (parent 0 for every scope kind, owner 0 for every task: weaker than
     §6's two named exceptions); I3 and I11a for the roots layer 1 creates
     (roots 5 and 6 never hold a row yet); I8 under the guard below. In every
     world reachable by `Item`s, `reach-i4` gives I4's first half and
     `reach-l1` gives L1 (layer-1 worlds only). Also L4 (`step-l4`) and the
     safety half of L5 (`l5-safety-total`).
   - Partial: I2 covers member edges of current computation runs.
     Basis references and task or stale computation run members remain open.
     I7: an idle computation has no run, no adoption, no outgoing edges and
     an empty basis (`step-lit-i7-basis-total`), and no incoming `dep` edge
     (I14). No incoming wait or observe edge is checked by the oracle only;
     no prefix candidates is not stated.
   - I13 includes the explicit T9 guard theorem
     (`t9-computation-wait-live`). T14 sends cancellation notifications
     through its own transition.
   - I6 at the sealed waiter and the Z#66 lexical transitions have separate
     proofs (§11.3). I11b is a census gate. I15's separate certificate model and restart
     witness are recorded in the I15 row of
     [`formal/STATUS.md`](../formal/STATUS.md) and its tests
     (`formal/test/spindel/inv/i15_certificate_test.clj`, `i15_test.clj`,
     `formal/test/spindel/oracle/i15_test.clj`).
   - The packaged L1 theorems discharge convergence and normalization
     through P1/P2 (`step-l1-total`, `step-l1-comp-total`, `step-l1-run-total`);
     `reach-l1` lifts the first to every reachable world.
   - L2 proves per-run retirement under fair selection of accepted cleanup
     actions. Whole-world release remains open. L3 has a reachable-world
     one-slice bound (`reach-d0`).
   - I8 rests on a model-only guard, `cur-closed`: a spawn or creation is
     refused when the run's current scope is closed. The obligation that the
     guard never fires (P10) is open.
   - Rule R's lemma obligation (§3.3) is proved once.
   - I16: the run half of LOC1 (`loc1-runs`) and LOC3
     (`sys-reach-rinv`: nothing runs in a cell before its retirement) are
     proved. LOC1 has fresh-spawn and detach lemmas. Counted-marker
     admission preserves LOC2. The oracle checks both on samples 51–60.
     T28 resource removal is proved once its incident edges are gone.
     I10 supplies the result clause of `retire-quiet` once local runs
     are removed. The oracle checks the full T28 postcondition.

   **Layer 2** (`spindel.layer2.top`): `SysReach` (the systems reachable from
   an initial one by the operations of `spindel.layer2.sys`, each with the
   premises its theorems take, e.g. a fresh id and a never-allocated cell
   index for fork, fork effect and instance, a never-used publication index
   for publish) and `sys-reach-inv`. Every reachable system satisfies `sysinv`:
   - every live world and every live publication's basis satisfies `inv`;
   - completion soundness: a live complete cell is released, has no run,
     every kid is done and no marker remains;
   - every live world is quiet-compatible;
   - host joins are well formed.

   `sys-reach-fresh` is a one-state invariant: every live cell and every live
   publication is marked used, no live cell is index 0, and index 0 is used
   and its own parent, so `parent = 0` means a root world. That an index is
   allocated at most once is not part of that theorem; it follows from the
   transition rules: every allocating constructor requires an unused index,
   and no operation clears the flag (drop and dispose keep it).
   `sys-reach-inv` assumes one logical cell space with global ids; concrete
   family-identity checks, gate ordering and physical slot assignment are
   outside its conclusions.

   **Physical:** `mv-refinement` (`spindel.layer2.mvcc`). In every MVCC state
   reachable by `MReach` (whose premises are assumptions on the engine, not
   derived from `SysReach`), every active physical world reads each id of its
   ghost domain exactly as the ghost value-copy tables (`dom`/`tab`) of that
   state have it. `spindel.layer2.mvcc-refinement` relates those tables to
   layer 2 through a representation relation `mv-system-rep` (active
   incomplete cells and live publication bases to physical slots). Given the
   relation, `mv-related-cell-read` and `mv-related-publication-read` give
   read correspondence. Two facts hold only of the one-world relation
   `mv-world-rep`, with no cells or publications in their statements: the
   empty world is represented at slot 0 (`mv-initial-world-rep`), and a
   physical fork copy represents the source slot's world at the child slot
   (`mv-related-fork-copy`). At system level, `mv-system-rep` is kept by
   pruning (`mv-related-system-prune`) and by the drop or ready completion of
   an unshared slot (`mv-related-system-drop`, `mv-related-system-finish`).
   Its preservation by semantic fork, row edits, own-copy, creation, row
   collection, release, publication, instantiation, merge and transfer (a
   simulation between `SysReach` and `MReach`) is open, so no theorem yet says
   that the engine's MVCC representation of a reachable layer-2 system reads
   as that system.

3. **Join.** The pre-Z#66 L2 argument uses the measure lemma on `μ(R)`
   and well-foundedness of ℕ × ℕ. That argument does not cover suspended
   finalizers. The model encodes cleanup enter, wait, sealed completion and exit.
   The progress lemma under L2's finite, acyclic, acknowledging and
   fair-dispatch assumptions remains pending. The measure must account for
   suspended finalizers, sealed completion ingress and downward waits on
   outstanding child acknowledgements.

   **Z#66 slice 1 proof scope (pinned ansatz 0.2.686).** The integrated
   kernel check covers I6 placement at the opaque waiter, stale and once-only
   completion, preservation of the descriptor across T14, and I9 for T23–T25 and T26's boundary exit.
   An open finalizer stack makes its run an I11a obligation independently of
   reactive demand. Replacing the head boundary preserves its reference list
   and the run's stored references. With the Rule R round facts, reserved
   root scope and current-run keys, I11a holds after a boundary update on a
   participating run that is alive or unwinding. Popping a finalizer and
   setting the close-failure report preserves I11a under the same round, root
   and current-run hypotheses, with no participant hypothesis. Ending the
   last cleanup slice makes a done run with no resources eligible to retire.

   Family lemmas check parent-to-owned-child admission, copied-origin refusal,
   inheritance of descriptors, and preservation of other worlds. A copied
   waiter selects its sealed error continuation even when success was queued
   at the fork cut; strict replay exercises that schedule. A native `await-op`
   resource in an owned descendant carries both its world and resource row IDs.
   Slice 1 interprets glossary O to admit a first observation in the declaring
   world after the declared target has completed. Ownership was checked at
   declaration and a terminal observation adds no wait dependency. The adapter
   delivers the result through T25, including before the cache is populated.
   A transfer preserves the acyclicity of outstanding cleanup joins. Under B3/T14,
   once a self-invalidated computation run enters cancellation, its ordinary
   catch handlers are skipped even while its slice is on the stack. Entered finalizers and
   their local catch handlers still run.

   The family admission rule checks the capability, declaration, native
   resource identity and live, terminal or cached admission evidence. Strict
   replay checks physical registration counts per capability and the actual
   T26 continuation, cause and ordered cleanup failures at handoff. These
   identity checks apply to verification journals on both platforms,
   including JVM-hosted SCI: on Node, opaque identities are interned to
   distinct positive ids as on the JVM (`tests.verify-identity-test`), and
   the generated oracle's Node driver exports journals that the JVM replays
   strictly, or runs the replay determinism gate (below). Other Node tests check
   observable behavior. Replay checks declaration edges against the installation and
   transfer history and checks target birth in the world or family journal. The adapter
   lemmas cover shared registration, first terminal claim, late withdrawal
   and inert repeated return. Family replay does not reconstruct the physical
   claim, registration return and withdrawal interleaving.

   The lexical dispatcher and adapter state machine have separate proofs.
   Extending the `SysReach` induction to those steps remains open. I11b is
   checked by census. The slice-2 ledger represents outstanding reservations
   by token and tracks their count independently. Request, reservation and
   acknowledgement preserve equality of that count and the token-list length.
   Holding a closing child requires an outstanding token, and acknowledgement
   removes its holder. The family terminal guard requires C1 readiness and
   an empty token list. These safety lemmas frame the existing row graph.
   The extended L2 progress argument remains open.

4. **Oracle.**
   - The model and its proofs load together; namespaces are grouped by topic
     (2026-11-18); a definitions-only namespace for a fast oracle gate is
     still open.
   - The engine writes a test-only commit log. It records item-specific
     stamps and ids, and replay checks the recorded fields against the model.
     Ids an item draws but does not record (a body fork's transient carrier
     resource, activation and edge) are not checked.
     The replay compares ids exactly where it reads them. The generated
     programs run on a controlled executor that serializes allocation. The
     scanned arm samples show the stated triples. Five strict histories check
     T8 restoration order, the IDs consumed by partial validation, and the
     state retained by a pinned debtor (formal/docs/readings.md L2-1b).
     A recording exposes an allocation gap only when the gap changes a
     checked field or an allocator cut, so the samples do not certify
     per-item contiguity (§2, Ids) or serialized execution.
     The commit observer (the verify hook) runs after the transition is
     complete (T21: with the world released) and is isolated: its throw is
     reported and interrupts no transition (T21 and a fork's publication
     included). The verification harness records its own errors as
     divergences.
   - **Value IDs.** An opaque value's ID is its identity. nil is 0. Every
     value interns by identity, held weakly (JVM keywords strongly, so
     their IDs do not depend on collection; a JS primitive by its value
     under SameValue, `Object.is`). The interner is the family's: a fork
     shares it with its parent, and lookup and allocation are one atomic
     step, so concurrently processing worlds agree on inherited IDs.
     Logging never hashes, compares, traverses or forces a value: it runs
     no user code beyond what production runs, so accepted writes, watches,
     results and errors behave alike in production, rows-only and verify
     worlds.
   - **Control channel.** The engine's cancellation and closed signals are
     recognized by provenance: the engine registers each one it makes in
     an engine-owned weak identity set, so no user value, of whatever class,
     interface or data, is taken for one (likewise the lexical
     cleanup-failure wrapper, Z#66, whose fields only the engine opens). In
     a value position of an item and in the projection they are the
     model's constants 1 and 2. A completion keeps the produced value's own
     identity and carries the channel separately (below).
   - **Recorded outcomes.** Where the engine decides by comparing user
     values, its item records the outcome of that one comparison besides
     the raw IDs. T12: `[:complete R tag v ctl ev]`, with `v` the produced
     value's identity, `ctl` its control channel (0, 1 cancelled, 2
     closed) and `ev` the `=` cutoff's outcome for a current computation
     run, `:equal` or `:changed` (a comparison that threw, §3.4), else
     `:none`. An adoption `[:create-comp R C inputs body :equal|:changed]`
     and a re-spawn `[:spawn R body K inputs :equal]` record the capture
     comparison (§5.2); captures are identity IDs. Replay and the I15
     witnesses take the outcome as evidence and never repeat user
     equality. On `:equal` the model is given the entity's own
     pre-transition value (the completing run's creditor's cached result,
     read before the transition) or inputs, so it decides as the engine
     did. On `:changed` it is given the raw IDs (the channel's constant
     for a control signal), and T12 publishes as changed even when the
     model's values coincide: two distinct control signals share the
     constant, and a JS NaN, not `=` to itself, is one primitive value.
   - **Fault-injection boundary.** The oracle trusts the recorded equality
     outcome. A comparison that answers wrongly (an `=` that keeps an
     unequal value) is invisible to replay and to I15. What follows from the
     outcome is checked: the version, the identity of the cached result,
     deliveries, observers' seen versions and the rest of the state. A cache
     replaced despite `:equal`, or kept despite `:changed`, diverges.
   - **Limits.** The layer-1 model has no creation path (§8.2 P4): a
     path-only replacement with identical inputs cannot be replayed; it
     diverges.
   - Scheduling choices are items, so the model refuses inadmissible ones.
     A refusal counts as divergence.
   - After each commit:
     - the projected engine state is compared with the model as id-keyed
       sets, `routers` (state, control and topic streams, pending replies,
       `T`, worker, scope, staged outcome, handles) included;
     - executable invariant checks (`inv-all`, `lit-all`, P10's
       `cur-open-ok`, I14's `i14-ordered`) run as tripwires. The proved `inv`
       itself is evaluated on every replayed world of samples 4, 5 and 13
       (`top_test`), not on every replayed state;
     - refusals are compared through `Outcome.accepted`. Samples 43–50 drive
       the refusals of T21, the cycle, pins and handles, resources and the
       semaphore maximum.
   - Divergences are reported per commit. The recorded-log oracle does not
     shrink; the generated-program oracle (`spindel.oracle.generated`)
     shrinks a divergent program and schedule greedily, within a time budget
     (`:reducer-seconds`), to a smaller witness with the same divergence
     signature (not necessarily minimal)
     and replays a stored witness with `{:replay path}` (test.check is not
     used).
   - The **replay determinism gate** (`{:determinism? true}`) runs each
     generated program twice under the same schedule and requires identical
     family journals: items, ids, allocator values and refusal snapshots. It
     checks the engine alone (deterministic addressing), not the model.

5. **The body contract:** B1–B8 property tests in partial-cps and spindel.

6. **Census, soak and perf:** the gates of §0. Census and soak read counts
   through `diagnostics/census` (§10, Diagnostics) on worlds made with
   `:verify-rows? true`, so a long run keeps no journal; ordinary and
   verified runs share the run, pin, watch and world counts.

---

## 12. Decisions

The [design decisions](history/engine-design-history.md#design-decisions) record the
alternatives considered for serial worlds, source ownership, fork lifetime
and re-entry. The current rules appear with the operation they govern.

## 13. Mapping from the legacy API

| Legacy runtime | Engine |
|---|---|
| `spin` | computation |
| `spawn!`, work `task` / `submit-work!` | task (structured; `detach` for fire-and-forget) |
| `task` with options | `task-with {:fork-local? true}` retires the task in every fork. `:limits` is reserved and must be omitted or nil for admission (§5.2). |
| `run-spin!` (one-shot) | a host `wait`-style delivery |
| `render-spin!`, subscriptions | `observe` |
| `parallel` | reactive computation over `await(all)` |
| `race`, `timeout` | eager one-shot task over `await(any)`. The first completion wins, including an error. Already-ready ties use input order. Losing computations lose this race's demand. Shared input tasks keep their owner. Create the race inside the task or scope whose cancellation should cancel it. |
| explicit reactive selection | `spin (await-any ...)`; computation dependency semantics |
| `signal`, `atom`, `deferred`, `mailbox`, `semaphore` | sources (§4.3) |
| `mult` | none: a position is already a tap, and every reader holding it sees every element |
| `debounce`, `throttle` | not in 0.2 |
| `pub`, `sub` | a router row with a close obligation (§4.3) |
| `rerun!`, `trace/update`, `what-if`, `mark-dirty!` | writes to rerun sources (§4.1) |
| `spindel.blocking` | `offload` |
| `in-callers-world` | cross-world ingress (H4) |
| `fork-context` | §8.1 (frozen; following deferred, §8.3) |
| `engine.addressing/with-scope` (readable site names) | `with-path` (§8.2 P1–P6) |
| `engine.addressing/with-key`, `spin/keyed` | `with-key` (§5.2) |
| savepoint in-place resume | S2 |
| new: `instantiate`/`activate`/`abandon` | S3, S4, S7 |
| `stop-context!`, `release-context!` | `seal` / `release` |
| `snapshot-context` / `serialize-context` | frozen fork plus basis serialization (layer 2b) |

**Behavior changes (approved 2026-11-03 through 2026-11-05):**
- lazy invalidation of unobserved computations;
- `track` in a task is a snapshot read;
- forks are frozen (following deferred 2026-11-30, §8.3);
- structured tasks;
- public `race` and `timeout` are one-shot tasks;
- `await` in a task is one-shot;
- dependents wait for asynchronous recomputation, unless the dirty debtor is
  blocked (Q11, §4.5.6–7);
- implicit release of idle forks (Q12);
- savepoint `instantiate`/`activate`, and abandonment of dropped
  publications;
- `spawn!` inside a computation is owned by the computation;
- **serial worlds (D0)**:
  - one slice at a time per world on the JVM, as on JS;
  - enqueueing never waits for the world. A synchronous host operation such as `fork!` can wait for its reply (§5.0);
  - blocking work inside bodies moves to `offload`.

## History and tags

The [engine design history](history/engine-design-history.md#history-and-tags) preserves
the signed-off revisions, numbered patches and the rationale for changes.
