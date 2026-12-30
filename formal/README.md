# Formal model of the engine

A proof about Spindel starts with something a caller can observe. We describe
that observation in a model, give rules for how the model takes a step, and
ask whether the rules allow an outcome the specification forbids. A forked
signal gives us a small example that reaches all the way to a runtime test.

```mermaid
flowchart TD
    S["Specification"] --> M["Ansatz transition model"]
    S --> R["Spindel runtime"]
    M --> P["Kernel-checked proofs and certificates"]
    R --> H["Recorded commits and observations"]
    H --> V["Replay against the model"]
    M --> V
```

## From a forked signal to a proof

Take the [signal initially holding 10](../docs/engine-spec.md#which-value-does-a-fork-inherit).
Its parent writes 20 and another caller forks the parent. Delay the child's
first read until after both operations. If the fork took its cut first, what
stops that read from picking up the parent's new value?

**Start with meaning.** In the semantic model, a world contains tables of rows.
A fork gives the child the signal value at the cut. Updating the parent then
leaves the child's value alone. The [semantic theorem](proof/spindel/proof/layer2/fork_signal.clj)
works out both orders for one root-owned signal created in an otherwise empty
world. It quantifies over the old and new model payloads, so 10 and 20 are
just one instance.

**Now account for storage.** The engine can share storage across worlds. The
child may first look up the row after the parent changes it. The
[MVCC theorem](proof/spindel/proof/layer2/fork_write.clj) asks what that lookup returns
in the physical model. It starts in a reachable state with an active source,
an existing writable row and an admissible fork. Writing before the cut gives
the child the new value. Writing after the cut gives it the value the source
read before the write. Each theorem establishes its result in its own model.

**Try the same observation in the engine.** The [JVM test](test/spindel/oracle/fork_write.clj)
places the write before the fork, between the fork and read, and after the
read. It runs each order with ordinary ingress and with the operations before
the read queued behind a held gate. It compares the child's first value and
two parent observations with executable MVCC. The parent read before the
child read matters because a host write can return while its commit is pending.

The remaining question is whether *every* observable runtime history admits a
legal history of the semantic model. That requires relating the runtime's
queues, gates and callbacks to model steps, and showing that physical rows
continue to represent the corresponding semantic rows across operations.
[Runtime linearizability](#runtime-linearizability) records the open obligations.

For the general argument within one world, start with
[how a step preserves the invariant](docs/proof-guide.md#how-the-step-proof-works). For the
assumptions behind a particular guarantee, use the [proof status table](STATUS.md).

## What is proved, in plain words

**One world (layer 1).** The state of one world is a record of tables (`World`, spec §2). A step
`world-step w it` applies one item (a slice effect, a completion, a scheduling choice or a host
operation): the item's raw transition (spec §5.1), then Rule R to normalization (§3.3). A refused item
leaves the world unchanged.

- `inv w` is the single top invariant of a world (`spindel.top`), a conjunction of executable Bool
  predicates for the modeled clauses of spec §6 (table below).
- `inv-empty`: the empty world satisfies `inv`.
- `inv-step`: every item, accepted or refused, keeps `inv`; the only premise is `inv w`.
- `inv-bump`: skipping an id keeps `inv` (the worlds of a family share one allocator, so a world's
  `next-id` jumps past the ids its siblings take).
- `reach-inv`: every world reachable from the empty world by steps and skips (`WorldReach`) satisfies
  `inv`. Lexical cleanup steps T23–T26 have their own local lemmas. Extending this
  reachability argument to histories containing those steps remains open.
- `l5-safety-total` (L5, safety half): in an unreleased world satisfying the invariant where no slice can
  run, a demanded computation that is waiting has in its cone a blocked dependency, a computation that can be
  run, or a parked task that is not blocked. In a released world L5 is vacuous (spec §6 L5; docs/readings.md
  L5-2).
- `step-l4` (L4): an item with an invalid token changes nothing.
- `reentrant-cont-needs-no-finalizer` (§2, re-entrant sites): a dependency edge is given a cont other
  than restart only by a run that holds no finalizer entry and no resource (and, at an await, only in
  mode `one`). It is a postcondition of the transitions that write the cont, not an invariant of later
  worlds: `t7-track-reentrant-needs-no-finalizer` for the edge an accepted T7 writes (the world before
  Rule R, `step`), `t6-await-reentrant-needs-no-finalizer` for the rows T6's wiring writes (`engine`).

**A system of worlds (layer 2).** Forks, savepoints (publish, resume, instantiate, activate, abandon, dispose),
release, joins, owned forks, seal and merge, transfer and fork-local retirement are operations on a
system of cells, each holding one layer-1 world (`spindel.layer2.sys`).

- `sys-reach-inv`: every system reachable from an initial one (`SysReach`: `init` and one constructor
  per operation, 30, each with the guard the engine guarantees as a premise, and one for an allocator
  skip in a cell) satisfies `sysinv`
  (`spindel.layer2.top`): every live world and every live publication's basis satisfies `inv`; a
  live complete cell is ready (released, no run, every kid done, no marker); every live world is
  quiet-compatible; the host joins are well formed.
- `sys-reach-rinv` (Z#77, LOC3): in every reachable system, a cell whose fork-local retirement is
  pending has processed no item.
- `sys-reach-fresh` (a one-state invariant): in every reachable system every live cell and every live
  publication is marked used (the ghost flag `used`), no live cell is index 0, and cell index 0 is used and
  its own parent, so `parent = 0` means a root world. That an index is allocated at most once follows from
  the transition rules, not from the theorem: `SysReach`'s fork, fork effect, instance and publish take an
  unused index, and no operation clears the flag (drop and dispose keep it).

`sys-reach-inv` assumes one logical cell space with global ids; concrete family-identity checks, gate
ordering and physical slot assignment are outside its conclusions.

The layer-1 model takes the ids of a T4 or T17 item as one contiguous block (gaps only between items); a body
fork's fourth id (the child world) is a spec requirement checked by traced replay, while the layer-2 fork
constructor takes the child index as an independent argument. The completion predicate
(k + 2) and the publication's wait edge (z + 2) rely on it. The theorems apply to an engine run only when the
engine's transitions match the model's in the number of ids, their roles and their assignment order. That
correspondence remains open in general. The engine reserves multi-id blocks atomically. Five strict
JVM histories check the edge IDs and states after nested reactivation (T8), including the case
where a later read invalidates the caller. The [trust boundary](#trust-boundary) describes the evidence.

**Physical representation.** `mv-refinement` (`spindel.layer2.mvcc`): in every MVCC state reachable by
`MReach` (whose premises are assumptions on the engine, not derived from `SysReach`), every active
physical world reads each id of its ghost domain exactly as the ghost value-copy tables (`dom`/`tab`) of
that state have it. These are MVCC's own ghost value-copy tables. Relating them to layer 2's cells and
publication bases needs the representation relation of `spindel.layer2.mvcc-refinement`, whose
preservation is open (see "Layer 2" below).

### Why validating an idle computation takes work

Suppose an observer returns to C, whose saved validity lists computation D
first and a signal second. The engine can reuse C's value only after checking
both entries. Checking D can itself wake a computation and restore an edge.
If the signal read
has gone stale, that earlier restoration has already consumed an edge ID. If
another root pins D, the edge can survive even when C reruns along a different
branch. A validator that merely returns the right Boolean can therefore leave
the wrong world for the next operation.

The [validator in the model](src/spindel/engine.clj) makes the suspended part
of each check explicit. A visit finds the computation, a scan selects its next
recorded read, and a check resumes after the debtor has been visited. Each job
either advances this work or changes the world by waking or restoring a row.
The [progress proof](proof/spindel/proof/progress/validation.clj) pays for these jobs
from the initial table. The budget starts at two jobs, adds one per computation
and three per recorded read, and suffices even when many reads share a debtor. The [I14 preservation
proof](proof/spindel/proof/inv/i14.clj) explains why restoring an edge into
an already awake debtor preserves the ordering that rules out cycles among
idle computations. The [root proof](proof/spindel/proof/inv/validation_root.clj) follows
the original request through the work queue and shows that, in a well-formed
world, its computation is awake when the queue drains. The model records
which computations it has expanded, so its fuel theorem holds even on a cyclic
input. For reachable worlds I14 proves acyclicity. The proof bounds the
model's work queue; the JVM and JavaScript have separate regressions for
deep chains. The model also checks that every debtor is awake before
restoring its caller. Agreement on all reachable worlds remains open.

Ordinary await, observe and host-await transitions use `demand-reactive`. Its
proof lifts the two possible row changes, restoration and invalidation, across
all the jobs in a demand. The world-step preservation and progress proofs
therefore cover the order used by the executable model.

The [strict replay tests](test/spindel/validation_test.clj) follow five JVM
histories through these transitions. A valid chain, a stale read and a pinned
debtor distinguish which restorations survive. A fourth history leaves one
member of an `await-any` unread. Demotion marks the whole saved list invalid,
so re-observation consumes no IDs restoring an earlier dependency. A fifth
history observes, withdraws and re-observes the same two-dependency
computation twice. Its third observation checks that edges restored on the
second observation still have the correct effect sites and allocation order.

## Invariants and their predicates

The status of every §6 item, P1–P12, D0 and G5, with its theorems (file:line) and its gap, is in
[`STATUS.md`](STATUS.md), generated from `dev/status/status.edn` and checked by `spindel.status-test`;
it is the one place that says what is proved. In short: I5, I9, I10, I13 (as guard theorems), I14,
I4, L1, L3, L4 and L5's safety half are proved for every world reachable by `Item`s; I8 under the model-only guard
`cur-closed` (P10 open); I1, I2, I3, I6, I7, I11a, I12, I15 and I16 are partial; I11b is a census
gate. This table only maps each item to the executable predicates that state it.

| Spec | Predicate |
|------|-----------|
| I1 ownership | `inv-i1`, `lit-i1-scope`, `lit-i1-own`, `lit-i1-runs` |
| I2 referential integrity | `edges-ref-ok` (in `well-formed`), `act-runs-alive`, member facts of `current-members`, `basis-target-present` |
| I3 liveness | `i3` |
| I4 work reachable | `normalized-runs`, `r3-ok` (in `i1-runs`) |
| I5 consumption | `wait-cred-ok`, `lit-i5-dep-final`, `i5-seen` |
| I6 continuation placement | sealed waiter dispatch |
| I7 idle shape | `inv-i7`; `dna` (in `i14-ordered`); `lit-i7-basis` |
| I8 closed scopes | `lit-i8-runs`, `lit-i8-sources` |
| I9 unwinding | `inv-i9`, `lit-i9-res`, `edge-kinds` |
| I10 runs | `lit-i10-current`, `inv-i10-comp`, `inv-i10-task`, `inv-i10-slice` |
| I11a retention from obligations | `inv-i11a` |
| I11b bounded fan-out | none |
| I12 rank | `ranks-ok` (in `i12-ranks`) |
| I13 coherence as guards | guard lemmas |
| I14 validity acyclic | `vsucc14`, `i14-ordered` |
| I15 coherence of results | `i15`, `i15-after` ([inv.i15](src/spindel/inv/i15.clj)), `verify/coherence-hook` records producer witnesses for `oracle/replay` |
| I16 / LOC1, run half: a run of a fork-local task has a fork-local run scope | `loc1-run` |
| I16 / LOC1, task half: a task owned by a fork-local scope is fork-local | `loc1-task` |
| I16 / LOC2: no fork marker is owned by a fork-local scope | `loc2` |
| I16 / LOC3: a pending retirement precedes every item | `rinv` |
| Z#77 `retire-clean` / `retire-quiet` | every run selected at T28 entry is absent from `runs` and `cleanup` after T28, and every surviving fork-local task has a result |
| Z#69 scope parents acyclic | `scopes-acyclic` |
| L1 prompt reclamation | — |
| L2 join | measure `mu-f`, bundle `l2-measure`, `retired-after` |
| L3 serial execution | `inv-i10-slice` |
| L4 no resurrection | `raw-token-ok` |
| L5 admission, safety half | `quiescent`, `comp-waiting` |
| L5 admission, liveness half | `l5-dispatchable`, `l5-fair-selection` |

**Layer 2.** `sys-reach-inv` (`layer2.top`) gives, in every reachable system: `sinv` (F5: every live
world satisfies `inv`), `pinv` (every live publication's basis does), `cinv` (completion soundness),
`qsinv`/`qpinv` (quiet-compatible), `jinv` (host joins). Host joins take typed task handles and
check the target cell and allocator range. A valid handle can still name a retired task.
System merges require a mergeable fork and its recorded parent. The fork's creation snapshot
supplies the inherited values and versions recorded by first touch in the engine
(`fork-records-merge-basis`, `merge-wrong-parent-refused`). A fork and a
fork effect of a released world are excluded by a premise of `SysReach`'s `fork` and `fork-effect`
(`(:released (:world (cells k)))` is false); `MReach`'s fork has no such premise (`MSt` has no
released flag). `layer2.mvcc` refines its ghost value-copy tables.
`layer2.mvcc-refinement` relates those tables to the row domains and encodings of active
incomplete cells and live publication bases. Under `mv-system-rep`, `mv-related-cell-read`
and `mv-related-publication-read` give physical read correspondence. Two facts are about the
one-world relation `mv-world-rep` only: the empty world is represented at slot 0
(`mv-initial-world-rep`), and a physical fork copy represents the source slot's world at the child
slot (`mv-related-fork-copy`). At system level, pruning preserves `mv-system-rep`
(`mv-related-system-prune`), and a semantic drop or ready completion corresponds to deactivating
its physical slot when the slot is unshared (`mv-related-system-drop`, `mv-related-system-finish`).
Full simulation still needs the reachable slot separation invariant and the correspondence for
semantic fork, row edits, own-copy, creation, collection, release, publication, instantiation,
merge and transfer.

### Runtime linearizability

**Open.** For every finite history generated by the runtime, show that the
completed operations, together with any pending operations whose effects have
already been observed, admit a legal history of the semantic model. Preserve
returned values, refusals, observable callback deliveries, and real-time order
between nonoverlapping operations. Match submission, commit, and terminal
acknowledgement to the distinct events specified in the
[public concurrency contract](../docs/engine-spec.md#what-a-caller-can-observe).

For one source write and a host fork, the physical model proves
that the child reads the new row value when the write precedes the cut,
and the pre-write value when the cut precedes the write
([`mv-fork-write-orders`](proof/spindel/proof/layer2/fork_write.clj)). The semantic
model proves both orders for a root-owned signal created in an otherwise
empty world, for arbitrary old and new payloads
([`host-fork-single-signal-write-orders`](proof/spindel/proof/layer2/fork_signal.clj)).
The [JVM conformance test](test/spindel/oracle/fork_write.clj) compares the
child's first read with executable MVCC for all three orders that put fork
before read. It tests each with ordinary and deliberately queued ingress.

1. Start with a signal write racing a host fork and the child's first read.
   Identify the source-world cut and show that one legal order accounts for
   the returned child and its inherited value. For fork-as-snapshot, carry
   the relation through parent mutation, handle drop (T19), and world release
   (T21). Include the case where a separately owned child survives its source.
   This requires the reachable slot separation and preservation of
   `mv-system-rep` described above.
2. Extend the history to a successful merge and a synchronous parent watch
   that re-enters the child. The first watch must see the whole adoption and
   find the child's close already requested. Account separately for the later
   physical close report. The [merge-watch regression](../test/org/replikativ/spindel/tests/multi_world_boundary_test.clj)
   gives a concrete history that an incorrect implementation admits.
3. Extend coverage to the remaining public operations and state the premises
   used for JVM and CLJS ingress, gates, callbacks, and collection. A history
   checker should record invocation and response as well as commit and callback
   events, so a misplaced acknowledgement is detectable even when the final
   row tables agree.

Completion requires a checked refinement for the stated runtime steps and an
explicit account of how the shipped implementations realize those steps. Keep
any assumed host primitives visible at the trust boundary. Strict replay and
forced schedules supply regression evidence while the proof is open.

### Progress obligations

| # | Obligation | Status | Theorem (namespace) |
|---|---|---|---|
| P1 | live worklist fuel sufficiency | proved | `live-converged-all` (`retain`) |
| P2 | normalization terminates and ends normalized | proved | `normalized-ok`, `rule-r-normalized-ok` (`progress.casc`) |
| P3 | Rule R's filter is safe | proved | `filter-safe-of-refs` (`inv.copier`), `step-rule-r-safe` (`inv.base`) |
| P4 | cascade completion | proved | `cascade-done-ok` (`progress.casc`) |
| P5 | I12 ranks kept | proved | `step-i12-ranks`, `step-ranks` (`inv.rank-step`) |
| P6 | §3.4 validation walk within fuel | proved | `validation-fuel-suffices` (`progress.validation`), `valid-done-ok` for the read-only predicate (`progress.react`) |
| P7 | settle worklist within fuel | proved | `settle-done-ok` (`progress.l5`) |
| P8 | reactivation worklist within fuel | proved | `validation-fuel-suffices` (`progress.validation`) |
| P9 | Rule R's loop ends with no orphans | proved | `rule-r-no-orphans` (`inv.i1-owners`) |
| P10 | the transition guard `cur-closed` never fires | **open**. Empty-subtree deletion preserves the run scope row lookup under the subtree emptiness premise. Preserving `rso` (an alive normal task run has an open scope) across close, detach, and cascade remains open. | `cur-open-of-run-scope`, `cur-open-of-rso`, `empty-subtree-keeps-run-scope` (`inv.i14`) |
| P11 | `h-mark` (marked edges are dep edges on waiting computations) and `h-mem2` (the unfilled members of current computation runs) are step invariants | proved | `step-h-mark-total` (`inv.marks-step`), `step-h-mem2-total`, `l5-safety-total` (`inv.members.step`) |
| P12 | I14 acyclic | proved | `step-i14-total` (`inv.i14`) |

Fuel with no sufficiency theorem (fuel is a parameter, convergence a checked flag): the I12 raise loop
(an exhausted raise refuses T6), the dirty cone and `cur-scope`. The Derive/blocked worklist always
converges (`blocked-converged-all`, `progress.measures`); its completeness against `Derive`
(`blocked-complete`, `engine`) still takes a closure premise (every non-leaf member debtor of a candidate
is a candidate), which is not proved for reachable worlds and which no headline theorem uses.

## Checking backpressure

Take the [capacity-two example](../docs/backpressure.md#let-several-readers-share-a-stream).
After A and B, a producer trying to append C waits. Reading A advances
the prefix and admits C. Replaying A cannot admit another element.
Checking only the final values would miss an implementation that released
the producer too early.

The [stream extension](src/spindel/stream.clj) models offers, waiting
appenders and prefix advances with refills. The [mailbox extension](src/spindel/mailbox.clj)
models offers, closure, takes, puts and choices. For a choice, the winning
arm and withdrawal of the losing arms belong to the same transition.

These extensions have their own item types, `StreamItem` and `MailItem`.
Theorems quantified over the base `Item` do not automatically cover them.
Kernel checking of concrete transitions and replay of recorded histories
provide evidence for the cases exercised. See the runtime tests for
[stream progress across forks and group waits](live/spindel/oracle/stream_test.clj)
and [mailbox choices and closure](live/spindel/oracle/mailbox_test.clj).

## Trust boundary

A machine-checked model of the engine in `src/org/replikativ/spindel/` and of its specification
`docs/engine-spec.md`, written in the [ansatz](https://github.com/replikativ/ansatz) DSL (Lean 4's
kernel and tactics in Clojure syntax). Every namespace is checked by the ansatz kernel when it loads;
there is no `sorry`, `admit` or axiom of its own, and only Lean's `Init` is used (no Mathlib).
`spindel.trust-test` walks the kernel dependency closure of the headline theorems: it holds no `sorryAx`
and only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`; `sys-reach-rinv` needs
`propext` only), and the test pins each headline's statement and the meaning of the definitions it
mentions. The model is not part of the spindel jar (`build.clj` packages `src/` only). The ansatz
version is pinned in `deps.edn`.

- **Kernel.** Every statement is checked by the ansatz kernel (a port of Lean 4's) when its namespace
  loads. Generated theorems (the tree's) are checked like hand-written ones.
- **Model against spec.** The model's predicates and transitions are read against
  `docs/engine-spec.md`; the namespaces' docstrings name the spec items they cover and list the
  readings where the model differs from the spec's wording (engine.clj's B1-B24, rule.clj's readings,
  inv.clj's predicates).
- **Model against engine: the oracle.** The engine is not verified. `test/spindel/oracle.clj` replays
  commit logs recorded from the engine (samples 1-92 in `test/spindel/oracle/`, generated by
  `oracle/gen/`) through `world-step` and the layer-2 operations, and compares every committed state
  (id-keyed tables) and every refusal. On every accepted step it checks Rule R's flags and the
  executable invariants `inv-all` and `lit-all` (tripwires). `inv` itself is evaluated on every world of
  samples 4, 5 and 13 (`top_test`), not on every replayed world. A divergence fails the test.
- **Ids: model-engine correspondence open** (`docs/readings.md` L2-1b). Ids are fresh and unique in the family.
  Each item's ids form one contiguous block in the item's stated order (T4: task, run, run scope; T17: resource,
  activation, wait edge); gaps between items are allowed (`skip`). The model relies on the block: a task's
  completion reads its run scope at k + 2 (`ledger/task-srow`), a publication names its wait edge z + 2.
  Contiguity is necessary but not sufficient. The theorems carry over to an engine run only when each of the
  engine's transitions matches the model's in the number of ids it takes, their roles and the order in which they
  are assigned. The engine reserves a multi-id block with one update of the family counter.
  For T6, the runtime counts a repeated debtor once and reserves the transient member id for a ready
  signal. For T8, strict replay checks the observer and restored edge ids when a debtor wakes
  before its caller. A later stale read can invalidate the caller after the debtor has spent an id.
  With a pin that debtor's restored edge can survive and a subsequent write can invalidate it.
  Re-observation also exercises the saved effect-site order and unread dependencies.
  The [model readings](docs/readings.md) describe the fixtures and the scope of the comparison.
- **Compiled model against kernel model.** The oracle runs the compiled `a/defn`s (ansatz codegen).
  `test/spindel/kernel_replay_test.clj` restates every model step of the recorded single-world samples
  (1,133 steps of 54 samples covering 44 of the 52 `Item` kinds, `rerun` included; worlds below 6k
  printed characters) as a kernel theorem `world-step W it = Outcome.mk W' a` by `rfl`, and `inv` of
  each sample's last kept world: on those traces the compiled and the kernel definitions agree. A
  perturbed output world fails `rfl` (`certificate-discriminates`). Never certified: `append`, `close`,
  `fire`, `own`, `owned-done`, `drain`, `retire-local`. Larger worlds, family logs and generated programs are not certified (ansatz gaps
  28, 29 in `notes/ansatz-fixes.md`).
- **Premises of the reachability inductives** (`SysReach`, `layer2.mvcc`'s `MReach`) are the guards the
  engine guarantees. They are assumptions about the engine, checked only through the oracle.

## Running

From this directory (ansatz comes from Clojars; the proofs need a large stack, set in the aliases):

```bash
clojure -M:oracle '{:fork-write? true}'          # the six fork/write histories above
clojure -M:test -n spindel.oracle-test          # engine logs against the model
clojure -M:test -n spindel.top-test             # layer-1 headline; loads all of layer 1
clojure -M:test -n spindel.layer2.sys-test      # layer 2; loads layer 1 and layer 2
clojure -M:test                                    # everything, tens of minutes
```

Loading the model alone takes about 20 seconds. Loading every proof namespace, and so
kernel-checking the whole model, takes about 4 minutes more on a desktop machine.

New log samples are generated from the engine by `test/spindel/oracle/gen/` (each generator's header
says how to run it).

## Further reading

- [`STATUS.md`](STATUS.md): one row per §6 item, P1–P12, D0 and G5 with its status, theorems and gap
  (generated, checked by `spindel.status-test`).
- [`docs/readings.md`](docs/readings.md): every place the model reads the spec non-literally, with its
  decision.
- [`docs/proof-guide.md`](docs/proof-guide.md): for working on the proofs: how the step proof works, a
  reading list, the layout, the namespaces and the naming grammar.
- `notes/LAYER2.md`: the design of layer 2. `notes/ansatz-fixes.md` and `notes/ansatz-gaps.md`: the ansatz
  gaps the model depends on, with repros. `notes/proof-layout.md` and `notes/generic-preservation.md`: the
  design of the generic preservation proofs, with measurements.

### Store completion and savepoint consumption

The [controller model](src/spindel/op_join.clj) covers one uncancelled
operation at engine item boundaries. A result can arrive before start
returns or while its acknowledgment is queued. In an ordinary wait,
the continuation can reach S8 while the operation still counts as an
additional S6 resource. The [proof](proof/spindel/proof/op_join.clj)
shows that joined delivery and acknowledgment coincide at every modeled
cut. This depends on firing and acknowledging in the same engine item.
It does not prove cancellation behavior, progress, or the absence of
other resources owned by the run.

From the Spindel root, replay result-first delivery against both modes
with `clojure -M:test:checkpoint-oracle -d integration/oracle -n org.replikativ.spindel.stores.op-join-oracle-test`.
