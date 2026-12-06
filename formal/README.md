# Formal model of the engine

A proof about Spindel starts with something a caller can observe. We describe
that observation in a model, give rules for how the model takes a step, and
ask whether the rules allow an outcome the specification forbids. A forked
signal gives us a small example that reaches all the way to a runtime test.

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
[how a step preserves the invariant](#how-the-step-proof-works). For the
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

## How the step proof works

The headline `inv-step` (every step keeps `inv`) is a large proof. This section gives its idea, then the
names, then a reading list. `notes/proof-layout.md` has the measurements behind the numbers and the plan
for making the proofs read the way this section describes them.

### The idea

Think of one world-step as a database transaction and of `inv` as its integrity constraints. `inv` must
hold at commit: in the world before the step and in the world after it. Nobody sees a world in the middle
of a step: the engine commits whole steps, no other world reads a half-done one, and the oracle compares
committed states only. So inside a step the proof may let a constraint fail for a few named ids, provided
the same step repairs them before it ends. That is a constraint declared `DEFERRABLE INITIALLY DEFERRED`,
or an `ON DELETE CASCADE` that deletes row by row and is consistent again only when the cascade is done.

The proof has four layers.

1. **A step is a raw transition followed by Rule R.** `world-step w it = then-rule-r (raw w it)`. `raw` applies
   the item (`transition`, a case split over the 52 constructors of `Item`; then `then-cancel-losers` cancels the losers of an
   accepted await). `then-rule-r` runs Rule R (`rule-r`: rounds of `normalize` then `rule-r-filter`, bounded
   by fuel) if the item was accepted, and keeps the input world if it was refused.
2. **Every transition is glue around primitive edits.** The glue is case splits on a lookup or a guard,
   sequencing, folds over a list, and loops bounded by fuel (the cancel cascade, normalization, Rule R's
   rounds, the finalizer loop). The primitive edits are 39 small table edits: insert, delete or update a
   row of one table; mark, unmark, remove or insert an edge; bump the allocator; `set-pins`,
   `set-released`, `set-pending-act`; and Rule R's `filter-world`. The base proof `step-well-formed` reaches them
   through about 220 composite lemmas, with 154 call sites of primitives.
3. **`inv` is a base plus parts.** The base is `well-formed` (`edits`): exact pending counts, every edge
   references existing rows of the right kind, ids are unique and below the allocator. On top of it sit
   about 45 *parts*, each a Bool predicate on a world, for example `i10-task-rest` (I10, task part) or
   `i8-closed-rest` (I8). A part together with the base is a *bundle*: `i10-task w = well-formed w && i10-task-rest w`.
4. **A part survives each primitive edit for one of four reasons.**
   - **Frame.** The edit does not change what the part reads. `i1-scopes` (I1, scope parents) reads only the
     scope table, so every edit of runs, tasks or edges keeps it, by `rfl`. About two thirds of the
     (edit, part) pairs are frames.
   - **Local obligation.** The edit changes what the part reads, and a short argument at that edit shows
     that the part still holds. The argument may use the base, the part itself, the facts on the path to
     the edit (a guard that was checked, a row that was found) and companion parts (below). Example: a new
     scope keeps `i1-scopes` if its parent exists (`i1-scopes-scope-ins-fresh`); at T16's open that premise comes from
     the guard `open-ok` on the path, at a run's new scope from `task-scope-parent`.
   - **Deferred within a step.** An edit breaks the part for a named set of ids, and a later edit of the
     same step repairs it. The part then has an *exempt form* with that set as a parameter: `Q[X]`, with
     `Q = Q[∅]`. The set holds the pending deferred violations and is empty at commit. Example: T14
     cancels a run, and for a moment its task has neither a result nor an alive run, which `i10-task` forbids.
     `i10-task-exempt-kill` weakens `i10-task` to `i10-task-exempt k` (task `k` exempt), and `i10-task-task-done-x` gives back `i10-task` when the
     task gets its result, in the same transition (`i10-task-cancel-run-local-hand`). In a loop the set is ghost
     state equal to the pending work: in the cancel cascade `i8-closed`'s escape list is the runs of the queued
     cancel jobs (`i8-closed-cascade`), and it is empty when the worklist is (P4, `i8-closed-cascade-done`). Deferral is
     per part and per transition, not one relaxed invariant for the whole step: each part has its own
     kind of exempt id (tasks, runs, computations, members), and each violation is repaired inside the
     composite that made it (a raw transition, or one round of Rule R). The literature analogue is seL4's
     `invs_except`.
   - **Companions.** The argument for one part may use other parts of the input world: `i8-closed` needs `acts-parked`
     for P4 (the cascade's worklist empties), `comp-facts` needs `i7-idle` and `i10-current`. No part is inductive on its own;
     the conjunction is, because the "uses" relation is acyclic (each part is inductive *relative to* the
     parts before it).

Each part has a step theorem `step-<part>`: from the part, its companions and `rule-r-safe (raw w it)`
(P3: Rule R's filter is safe), the part holds after the step. The chain links `chain-start` … `chain` (below)
conjoin the parts in one order that respects the companions, and `inv-step` is the last link plus the
invariants proved alongside the chain.

**Companions** (the premises of `step-<part>` besides the part itself and `rule-r-safe`; `rule-r-safe`
comes from `chain-start` by `step-rule-r-safe`):

| Part | Companions | Part | Companions |
|------|------------|------|------------|
| `acts-parked`, `i12-ranks`, `i9-res`, `marks-on-dep`, `refs-not-edges`, `root-scope-reserved`, `i1-scopes`, `i5-dep-final`, `i1-detached-closed`, `edge-kinds`, `i5-seen` | none | `comp-facts` | `i7-idle`, `i10-current` |
| `i10-task`, `i7-idle`, `act-runs-alive`, `i1-runs`, `i8-closed` | `acts-parked` | `i14-ordered` | `acts-parked`, `tombs-dormant`, `i7-idle`, `i12-ranks` |
| `tombs-dormant`, `alive-run-latest` | `acts-parked`, `i7-idle` | `marks-waiting` | `acts-parked`, `tombs-dormant`, `i7-idle`, `comp-facts`, `i10-current`, `i12-ranks`, `i14-ordered` |
| `i10-current` | `chain-start` (all of `acts-parked`, `i12-ranks`, `i10-task`, `i9-res`, `round-facts`) | `current-members` | `chain-to-edge-kinds` (every part above, with `alive-run-latest` and `edge-kinds`) |

### How the code expresses it today

The proofs are not written part by part and edit by edit. The base proof is checked once more over
an abstract part, and every part's lemmas are that generic proof applied to the part's cells
(`spindel.pres.part`, `spindel.pres.tree`):

- `mk-bundle` declares a bundle and its parameters (an exemption set such as `i8-closed`'s escape list `x8s`, or
  a fixed id that a helper bundle talks about).
- `prim!` fills one cell: the base lemma of one primitive edit, plus a proof of the part. `nil` means a
  frame, proved by `rfl`. Hand lemmas registered in the bundle (`swap! (:renames B) …`) fill cells that
  need an extra premise.
- `restate!` gives the part every composite lemma of the base proof that its step needs, as the
  generic lemma applied to the part's lemma for every callee.
- The part's table (`part!`) says where that is not enough: its own proofs (`:over`: a violation
  deferred within a step, an argument over edits), the row functions that need a lemma (`:sites`), and
  the facts a leaf needs that the base proof does not pass down (a guard, a found row, a companion),
  with the terms that pass them (`:ctx`, `:own`, `:pass`).

So the four reasons appear as: frames are the `nil` cells and the generated frame cells (`frame!`);
local obligations are the other cells and the sites; deferred violations are own proofs that use an
exempt form; companions are facts in a part's table.

Until stage 4 of `notes/proof-layout.md` this was done by a source-level lemma copier (`lcopy!`,
`override!`, `patch!`): the base proof's text was re-checked once per bundle, with a hand proof or a
source rewrite wherever a part needed more (337 overrides, 94 patches). It is deleted; the notes give
the counts before and after.

**Declarations.** A part is declared through a front end:

- `spindel.pres.frames` states what every primitive edit writes (`writes-<edit>`: the edited world is
  the input world with only those fields replaced) and, through `defview`, what a part reads
  (`<rest>-frame-<field>`: replacing a field outside the view leaves the part unchanged, by `rfl`).
- `defpart` (`pres.part`) declares a part's view and the cells that need an argument; every other
  primitive's cell is generated from the two lemmas above (`frame!`). So a part's declaration lists only
  the edits that write what it reads, e.g. `(defpart G1 :reads '[scopes] :cells {...})`.
- `spindel.pres.exempt` records each exemption form (`defexempt`): its exempt ids and its empty
  instance at commit, with uniform aliases `<part>-exempt-<role>` (`break`, `repair`, `mono`, `loop`,
  `exit`, `transport`) for the lemmas that open and close deferred violations.

- `spindel.pres.tree` checks every composite lemma of the base proof once, over an abstract part Q,
  by open recursion: `pres-<x>` proves x for Q from one hypothesis per lemma x's proof calls. An update
  primitive is one hypothesis per row function (a *site*: `run-upd` at `run-wake` is not `run-upd` at
  `run-tick`). `restate!` gives a part its generated lemmas as applications of the generic ones, with
  the part's own lemma for every callee. The part's table (`part!`) declares where its own proof
  replaces the generic one, and the facts it takes from the path (the run is a row, a guard, a
  companion) with the terms that pass them; the nodes on those paths get the part's own generic lemma
  (`pres-<x>@<part>`). Every part is on the tree: `i10-task` (`inv.i10-task`), `i9-res` (`inv.i9-res`), `i8-closed` (`inv.i8`),
  `i7-idle` (`inv.idle`), `comp-facts` (`inv.comp-facts`), `marks-waiting` (`inv.marks`), `tombs-dormant` (`inv.tomb`), `scope-parents-acyclic`
  (`inv.acyclic`), `i1-scopes` (`inv.i1-scopes`), `root-scope-reserved` (`inv.i11`), `marks-on-dep`, `refs-not-edges`, `act-runs-alive` and `i5-seen` (`inv.base`), `i10-current-exempt` and `i10-current` (`inv.i10`), `i5-dep-final` (`inv.i5`), `owner-count-at-most` and `i1-detached-closed`
  (`inv.i1-owners`), `i1-runs-exempt` and `i1-runs` (`inv.i1-runs`), `open-scopes-have-runs-exempt` and `open-scopes-have-runs`
  (`completion.open-scopes`), `i14-validity-raw` and `i14-validity-rule-r` (`inv.i14`), `l2-measure` (`progress.measures`), `stays-released`, `host-roots-revoked`, `savepoints-revoked`, `savepoint-owner-alive`, `cleanup-runs-exist` and `task-unheld-scope-absent`
  (`completion`), `acts-parked` and `acts-parked-exempt` (`inv.acts`), `alive-run-latest` (`inv.alive-runs`), `current-members`, `edge-kinds` and `members-round-frame`
  (`inv.members`) and the companions `comp-awake-owns-run`, `comp-exists`, `no-dep-edges-of`, `markers-gone`, `dispatch-epoch-kept`, `done-epoch-below`, `awaiting-run-alive`, `edge-kind-kept`, `alive-runs-listed`, `run-retirable`, `edge-debtor-kept`,
  `mark-targets-dep`, `no-act-of-run`, `run-gone`, `i10-current-transport` (notes/proof-layout.md sections 5b–5x).

`i10-task` (`inv.i10-task`), `i9-res` (`inv.i9-res`), `i1-scopes` (`inv.i1-scopes`) and `i8-closed` (`inv.i8`) carry a fixed comment block before
their declaration: the part in words, its view, its exempt form, its cells, where it is deferred within
a step, and its companions.

### Reading list: the whole proof in 14 stops

Kernel names are global; find a name with `grep -rn "(a/theorem NAME \["` (or `a/defn`) under `src/`.

1. `inv`, `inv-step`, `WorldReach`, `reach-inv` (`top`): the headline and its four-line induction.
2. `World` (`state`), `Item` (`step`): the state (11 row tables, `pins`, `pending-act`, `released`,
   `next-id`) and the 51 items.
3. `world-step`, `raw`, `then-cancel-losers`, `then-rule-r`, `transition` (`engine`), `rule-r`, `rule-r-round` (`rule`): what a
   step is.
4. `well-formed`, `well-formed-parts`, `well-formed-intro` (`edits`): the base every part sits on.
5. `step-well-formed` → `well-formed-transition` (`engine`) → `well-formed-cancel-run-local` (`rule`) → `well-formed-run-upd`: the base proof
   from an item down to one primitive edit.
6. `filter-safe-of-refs` (`inv.copier`), `step-rule-r-safe` (`inv.base`): P3, Rule R's filter is safe;
   the premise every part shares.
7. `chain-start`, `step-chain-start` (`inv.base`): how parts are assembled with their companions.
8. `step-i10-task` (`inv.i10-task`): one part's step theorem: a refused item, then raw, then Rule R, with the
   companion `acts-parked`.
9. `i10-task-rest`, `i10-task-keys-ok`, `i10-task-view`, `i10-task-rest-frame` (`inv.copier`): a part, its view (what it reads) and its frame.
10. `i10-task-exempt`, `i10-task-exempt-kill`, `i10-task-task-done-x` (`inv.copier`), `i10-task-cancel-run-local-hand` (`inv.i10-task`): a
    violation deferred within a step: its break and its repair.
11. `mk-bundle`, `prim-form` (`pres.part`): a part's record and its cells; `pres-form`, `restate!`,
    `part!` (`pres.tree`): how every part reuses the base proof, from the generic tree.
12. `i8-closed-close-local`, `i8-closed-cascade`, `i8-closed-cascade-done` (`inv.i8`), `cascade-done-acts-parked` (`inv.acts`): an
    exemption set as ghost state in a loop, emptied by P4.
13. `step-chain`, `l5-safety-total` (`inv.members.step`): the end of the chain and what it buys (L5's
    safety half). The `inv.members.bundle` docstring describes `current-members`, the most complex part.
14. `notes/generic-preservation.md` and its prototype: proving the glue once over an abstract part
    instead of once per bundle.

## Layout: the model and its proofs

The sources have two roots:

- `src/` is the executable model: definitions only (`a/defn`, `a/structure`, `a/inductive`). A
  namespace `spindel.<name>` is in `src/spindel/<name>.clj` (a `.` in the name is a directory, a `-` is
  `_` in the file name). It requires only other model namespaces and states no theorem.
- `proof/` holds the theorems. The theorems about `spindel.<name>` are in `spindel.proof.<name>`
  (`proof/spindel/proof/<name>.clj`), which requires `spindel.<name>` and the proof namespaces of what
  it builds on. The proof-layout machinery (`pres.*`) and the namespaces that are proofs throughout
  (`inv.i10-task`, `inv.i9-res`, `inv.members.react`, `-await-prep`, `-await-guard`, `-await-raw`,
  `-raw-lifts`) exist only here. A definition that takes a proof as an argument goes with the
  proofs too (`kcq` and `ncq` in `spindel.proof.inv.i10`).

Kernel names are global: a theorem is `step-chain`, not `spindel.inv.members.step/step-chain`. The
theorems therefore state facts about exactly the constants that the model namespaces define and that
the oracle runs. No definition is duplicated, and moving a namespace changes no statement.

`clojure -M:test` puts both roots on the classpath and kernel-checks every theorem:
`spindel.proof.all` requires every proof namespace. `spindel.proof-layout-test` checks that the
aggregator lists every file under `proof/` and that every `(a/theorem …)` written there is a kernel
constant. It also checks that nothing under `src/`, and nothing the oracle loads, states a
theorem or requires a proof namespace. `clojure -M:oracle` has only `src/` (and the tests) on its
classpath. It loads the model in about 20 seconds instead of re-checking every proof first.

## Map of the namespaces

The table names namespaces without the `spindel.` prefix. A model namespace has its theorems in the
`spindel.proof.` namespace of the same name.

| Part | Namespaces | What |
|------|------------|------|
| Transition system | `state`, `edits`, `reach`, `retain`, `step`, `rule`, `engine` | tables and rows; primitive table edits and the base invariant `well-formed`; least fixpoints and worklists; retention (`live`, storage, Rule R's filter); the `Item` type and raw transitions; Rule R and the cancel family; the transitions that create runs, `raw` and `world-step` |
| | `ledger`, `owned`, `world-close`, `cleanup` | the task/scope completion ledger (derived); owned forks as world operations; world close and the owned-child acknowledgement ledger (Z#66 slice 2); lexical finalizer control (Z#66 slice 1: tokens, waits, boundaries) |
| Predicates | `inv`, `local` | one executable Bool predicate per invariant of spec §6 (the tripwires the oracle runs), the spec's literal readings `lit-*`, I13 as guard lemmas, L1, I9 and I10's slice half; Z#77's LOC1/LOC2 |
| Headline, layer 1 | `top`, `skip` | `inv`, `inv-step`, `inv-bump` (an id taken by a sibling world), `WorldReach`, `reach-inv` |
| Layer-1 invariant proofs | `inv.*` | the bundle chain `chain-start ⊂ … ⊂ chain` (next section), one namespace per invariant |
| | `inv.members.*` | h-mem2 (the bundle `current-members`, P11), one namespace per group of transitions |
| Progress | `progress.*` | fuel sufficiency and termination (P1–P12), L2 measures, L5 safety; `progress.z59`, `progress.z59-step`: Z#59 (leaves, not on the headline) |
| I15 | `inv.i15`, `inv.i15-witness` | I15 coherence of results over a producer tape (not part of `inv`; universal preservation open) |
| Completion (C1, C1c) | `completion.*` | released and quiet worlds, completion stability, open scopes, draining of inherited markers |
| Layer 2 | `layer2.sys`, `layer2.top` | cells, publications and their operations; an id taken by a sibling world (`sys-skip`); `sysinv`, `SysReach`, `sys-reach-inv` |
| Physical | `layer2.mvcc` | the MVCC row representation (tokens, versions, copy maps), `mv-refinement` |
| Utilities | `util` | function update at a Nat key (`fupd`) |
| Proof layout | `proof.pres.part`, `proof.pres.frames`, `proof.pres.exempt`, `proof.pres.tree` (proof/ only) | part definitions: the base proof as data, the bundle record, the primitive cells, `defpart` (part); footprints of the primitive edits and views of the parts (frames); the exemption forms and their uniform names; the generic step tree (`pres-<x>`, `part!`, `restate!`) that gives every part its composite lemmas |
| Oracle (tests) | `test/spindel/oracle.clj`, `oracle_test.clj`, `oracle/` | replays commit logs recorded from the engine through the model, compares every committed state |

`inv.*`, in load order (each requires the ones before it that it uses):

| Namespace | Contents |
|-----------|----------|
| `inv.acts` | `acts-parked`: activations (each run's only one, its run parked), with `acts-parked-exempt` (the invariant inside T6 and take); both on the generic tree |
| `inv.copier` | the predicates, cells and lemmas of `i10-task` (I10 task part) and `i9-res` (I9 resources); P3's core `filter-safe-of-refs` |
| `inv.rank`, `inv.rank-step` | I12: the raise loop establishes `ranks-ok`; `i12-ranks` through every step (P5) |
| `inv.idle` | I7: bundle `i7-idle` (idle shape, no dep edge on an idle creditor) |
| `inv.tomb` | C1 Q6: tombstones are dormant (`tombs-dormant`) |
| `inv.i10-task`, `inv.i9-res` | `i10-task` and `i9-res` on the generic tree (`pres.tree`): their tables and steps |
| `inv.base` | P3's reference facts (`marks-on-dep`, `refs-not-edges`, `act-runs-alive`, the round invariant `round-facts`), the first link `chain-start`, I5 observe (`i5-seen`) |
| `inv.i10` | I10, computation part (`i10-current`), link `chain-to-i10-current` |
| `inv.i11` | I11a (`root-scope-reserved`, `inv-i11a`), link `chain-to-i11a` |
| `inv.i1-scopes` | I1 scope parents (`i1-scopes`), link `chain-to-i1-scopes` |
| `inv.i5` | I5 dep-final (`i5-dep-final`), link `chain-to-i5-dep-final` |
| `inv.i1-owners` | I1 owners (`i1-detached-closed`, `lit-i1-own`), P9, link `chain-to-i1-detached-closed` |
| `inv.i1-runs` | I1 resource owners, run entities and scopes (`i1-runs`), all of I1 (`inv-i1`), link `chain-to-i1-runs` |
| `inv.i8` | I8 closed scopes (`i8-closed`), link `chain-to-i8-closed` |
| `inv.comp-facts` | per-computation facts L5 needs (`comp-facts`), link `chain-to-comp-facts` |
| `inv.i14` | I14 validity acyclic (`i14-ordered`), P10 reduced to `rso`, link `chain-to-i14-ordered` |
| `inv.acyclic` | Z#69: scope parents acyclic (`scope-parents-acyclic`, `step-acyc`) |
| `inv.marks`, `inv.marks-step` | h-mark (`marks-waiting`, P11 first half), link `chain-to-marks-waiting` |
| `inv.alive-runs` | AR: an alive run of a computation is its C.run (`alive-run-latest`, `inv-i10-comp`) |
| `inv.members.bundle` | the h-mem2 bundle `current-members`, its transfer and primitive lemmas, first fires, `current-members-h-mem2` |
| `inv.members.fires` | every fire keeps `current-members` |
| `inv.members.track-take` | T7 track, new activations, take / T17 arm, first cascade pieces |
| `inv.members.cascade` | edge kinds `edge-kinds` (`step-edge-kinds`), freeness monotonicity, the cascade |
| `inv.members.base` | link `chain-to-edge-kinds` = chain-to-marks-waiting ∧ `alive-run-latest` ∧ `edge-kinds` |
| `inv.members.react` | reactivation |
| `inv.members.await-prep`, `-wire`, `-fill`, `-post`, `-guard`, `-raw` | T6 await: preparation, wiring, member installation and fast fills, finalization, the guarded transition, raw await through post and loser cancel |
| `inv.members.dispatch` | T11 dispatch |
| `inv.members.raw-lifts` | transition to raw, T22 host await, T8 observe |
| `inv.members.complete` | T12 complete and settle |
| `inv.members.raw` | release-world; `current-members` through every raw transition |
| `inv.members.step` | Rule R; `step-current-members`, link `chain`, `step-chain`, `l5-safety-total` |

`progress.*`: `casc` (P4 cascade completion, P2 normalization), `validation` (P6 and P8 for the demand transition),
`react` (read-only validity and row-cost lemmas), `measures` (L2 join measure, L5 safety under the three state facts), `l5` (L5 on step
worlds, P7 settle), `z59`, `z59-step` (Z#59: T11 selects after expiry. A fired dep after normalization implies the installed run is stale).

`completion.*`: `quiet` (released stays released; bundles `stays-released`, `host-roots-revoked` and its savepoint clause
`savepoints-revoked`: once released no armed savepoint), `savepoint-owner` (`savepoint-owner-alive`: an armed savepoint's
owner run is alive and no computation's run; T21's wind-down leaves no run alive), `quiet-world` (a quiet world
stays quiet; `quiet-world-inv`, I3's `i3`), `stable` (completion is stable, Z#70), `open-scopes` (every open
non-root scope is in a run's subtree), `drained` (`[:normalize]` leaves no inherited marker).

### Old namespace names

The namespaces were named after the proof campaign that produced them until 2026-11-18; notes, commit
messages and messages from that time use the old names. Kernel names did not change.

| Old | New | Old | New |
|-----|-----|-----|-----|
| `acts` | `inv.acts` | `hm3` | `inv.members.bundle` |
| `lit` | `inv.copier` | `hm4` | `inv.members.fires` |
| `rank` | `inv.rank` | `hm5` | `inv.members.track-take` |
| `rank-step` | `inv.rank-step` | `hm6` | `inv.members.cascade` |
| `idle` | `inv.idle` | `hm6-base` | `inv.members.base` |
| `tomb` | `inv.tomb` | `hm7` | `inv.members.react` |
| `p3` | `inv.base` | `hm8` | `inv.members.await-prep` |
| `i10` | `inv.i10` | `hm9` | `inv.members.await-wire` |
| `i11` | `inv.i11` | `hm10` | `inv.members.await-fill` |
| `i1` | `inv.i1-scopes` | `hm11` | `inv.members.await-post` |
| `i5` | `inv.i5` | `hm12` | `inv.members.await-guard` |
| `i1o` | `inv.i1-owners` | `hm13` | `inv.members.await-raw` |
| `i1r` | `inv.i1-runs` | `hm14` | `inv.members.dispatch` |
| `i8` | `inv.i8` | `hm15` | `inv.members.raw-lifts` |
| `hm` | `inv.comp-facts` | `hm16` | `inv.members.complete` |
| `i14` | `inv.i14` | `hm17` | `inv.members.raw` |
| `acyc` | `inv.acyclic` | `hm18` | `inv.members.step` |
| `marks-waiting` | `inv.marks` | `casc` | `progress.casc` |
| `hmk2` | `inv.marks-step` | `react` | `progress.react` |
| `alive-run-latest` | `inv.alive-runs` | `progress` | `progress.measures` |
| `quiet` | `completion.quiet` | `l5` | `progress.l5` |
| `qworld` | `completion.quiet-world` | `z59` | `progress.z59` |
| `lstab` | `completion.stable` | `sys` | `layer2.sys` |
| `oscope` | `completion.open-scopes` | `skip` | `skip` (was `layer2.skip`) |
| `drained` | `completion.drained` | `systop` | `layer2.top` |
| `cow` | retired (superseded by `layer2.mvcc`; `fupd` is in `util`) | `mvcc` | `layer2.mvcc` |

Unchanged: `state`, `edits`, `reach`, `retain`, `step`, `rule`, `engine`, `ledger`, `owned`, `inv`,
`local`, `top`. Test namespaces follow (`spindel.hm13-test` is `spindel.inv.members.await-raw-test`).

## Names

A name says what the thing is about, in the spec's words. The grammar:

| shape | reads as |
|---|---|
| `well-formed` | the base invariant of a world: ids fresh and unique, references resolve, pending counts exact |
| `well-formed-<x>` | edit or transition `<x>` keeps `well-formed` |
| `<part>` | one part of the top invariant, named after the spec item it states (`i10-task`, `i8-closed`, `i1-runs`) or after its content (`acts-parked`, `marks-waiting`, `current-members`) |
| `<part>-<x>` | `<x>` keeps the part. It is the copy of `well-formed-<x>` for the part, or the part's own proof under that name |
| `<part>-rest`, `<part>-intro`, `<part>-well-formed` | what the part adds to the base; the part from the base and its rest; the part implies the base |
| `<part>-exempt` | the part with some ids waived, for a violation that is opened and closed within one step |
| `<part>-exempt-<role>[-<site>]` | the lemmas that open and close it: `break`, `repair`, `mono`, `loop`, `exit`, `transport` |
| `<part>-view`, `<part>-keys-ok`, `<part>-<row>-key` | the fields the part reads, as a structure; the part over that view |
| `<x>-hand` | the part's hand proof of a composite, where the tree's generic one does not apply |
| `pres-<x>`, `pres-<x>@<part>` | the generic proof of `<x>` over an abstract part; the part's own instance of it |
| `chain-start`, `chain-to-<part>`, `chain` | the nested conjunctions of parts, up to and including `<part>`; `chain` is the last |
| `tN-<verb>` | transition N of the spec (§8); `t-<verb>` is a transition without a number |
| `<item>-refused` | the guard that refuses the item |
| `transition` | the table: one branch per item |
| `host-guarded-transition` | `transition` behind `host-item-refused` |
| `then-cancel-losers`, `then-rule-r` | what follows an accepted transition |
| `<x>-in-run`, `<x>-top` | `<x>` called from a run, or by the host at top level |
| `<x>-local` | the local part of a transition, without its cascade: `cancel-run-local` (T14), and `retire-run` is T13's local part (the item of T28 keeps its own name) |
| `<x>-total` | the statement for every item, accepted or refused |
| `lit-<item>` | the literal reading of a spec invariant, proved from the part of that name |
| `world-released` | the world's `released` flag |

`i1-runs`: its R3 clause is I4's cleanup-entry clause.

A part's name may end in the word its lemma's subject begins with: `i10-task-task-upd` is the part
`i10-task` and the edit `task-upd`, `comp-awake-owns-run-run-del` the part `comp-awake-owns-run` and
`run-del`. The repeated word is the rule `<part>-<x>` applied, and the name is found by it. 8 generated
and 19 hand-written names read this way.

The full old → new map is `notes/renames.edn`.

## Old kernel names

The naming pass (2026-11) renamed about 3,200 hand-written and 9,700 generated constants. By pattern:

| old | new |
|---|---|
| `inv-sample` | `well-formed` |
| `inv-<x>`, `<x>-inv`, `<x>-inv-sample` (base lemmas) | `well-formed-<x>` |
| `step-inv` | `step-well-formed` |
| `raw0`, `raw0-<item>-inv` | `transition`, `well-formed-transition-<item>` |
| `raw0g`, `raw0g-of` | `host-guarded-transition`, `host-guarded-transition-non-host` |
| `post`, `finish` | `then-cancel-losers`, `then-rule-r` |
| `root-shut`, `host-shut` | `world-released`, `host-item-refused` |
| `<item>-bad`, `body-shut`, `cc-shut`, `fin-shut` | `<item>-refused`, `create-in-scope-refused`, `create-refused`, `arm-refused` |
| `c0-gate` | `require-root-open` |
| `t1-body`, `t1-full`, `t1-stream`, `t1-top-full` | `t1-create-source`, `t1-create-nonstream`, `t1-create-stream`, `t1-create-source-top` |
| `t8-obs`, `t8-full` | `t8-observe`, `t8-observe-any-kind` |
| `t15-full`, `retire-full`, `t-cancel` | `t15-resource-ack`, `t13-retire`, `t14-host-cancel` |
| step.clj's `dispatch`, `run-items`, its `t1-create-source`, `t8-observe`, `t15-resource-ack`, `retire-check` and their lemmas | deleted (the first step function; `:deleted` in `notes/renames.edn`). The step is engine.clj's `transition` |
| `t2-…`, `t6-…`, `t12-…` (lemma stems) | `t2-write-…`, `t6-await-…`, `t12-complete-…` |
| `rr-loop`, `rr-fuel`, `rule-r-pre` | `rule-r-loop`, `rule-r-fuel`, `rule-r-last-input` |
| `norm-…`, `casc-…`, `fin-…` (Rule R) | `normalize-…`, `cascade-…`, `finalize-…` |
| `retire-local` (the definition) | `retire-run` |
| `p3b`, `p3c` … `p3la`, `p3m` | `chain-start`, `chain-to-<part>`, `chain` |
| `Reach1` | `WorldReach` |
| `ga`, `gx` | `acts-parked`, `acts-parked-exempt` |
| `gl`, `glx` | `i10-task`, `i10-task-exempt` |
| `g9`, `g7`, `g1`, `g5`, `g8` | `i9-res`, `i7-idle`, `i1-scopes`, `i5-dep-final`, `i8-closed` |
| `g10r`, `g10`, `nq` | `i10-current`, `i10-current-exempt`, `i10-current-transport` |
| `gso`, `gr0`, `grx` | `i1-detached-closed`, `i1-runs`, `i1-runs-exempt` |
| `gw`, `gd`, `hmk`, `ar`, `ekb` | `root-scope-reserved`, `comp-facts`, `marks-waiting`, `alive-run-latest`, `edge-kinds` |
| `h3`, `hm3-`, `h9-` … `h18-` | `current-members` |
| `svb`, `mdb`, `esb`, `aha`, `gy` | `i5-seen`, `marks-on-dep`, `refs-not-edges`, `act-runs-alive`, `tombs-dormant` |
| `vq`, `vr`, `v14` | `i14-validity-raw`, `i14-validity-rule-r`, `i14-ordered` |
| `ri`, `inv-rank`, `sok`, `qinv` | `round-facts`, `i12-ranks`, `slice-holder-ok`, `quiet-world-inv` |
| `mb`, `bc`, `bn` | `l2-measure`, `cascade-bound`, `round-bound` |
| `grel`, `gk`, `gc`, `gst`, `gos`, `gox`, `gnf`, `gcy` | `stays-released`, `host-roots-revoked`, `cleanup-runs-exist`, `task-unheld-scope-absent`, `open-scopes-have-runs`, `open-scopes-have-runs-exempt`, `markers-gone`, `scope-parents-acyclic` |
| `ch`, `na`, `kx`, `kc`, `mdk`, `ka` | `comp-exists`, `no-act-of-run`, `edge-debtor-kept`, `edge-kind-kept`, `mark-targets-dep`, `awaiting-run-alive` |
| `krb`, `neb`, `hkw`, `hsw`, `awo` | `run-retirable`, `run-gone`, `dispatch-epoch-kept`, `done-epoch-below`, `comp-awake-owns-run` |
| `kdb`, `edb`, `fb`, `nzb` | `alive-runs-listed`, `no-dep-edges-of`, `members-round-frame`, `owner-count-at-most` |
| `<prefix><x>`, `<x>-<pred>` (a part's copy of a base lemma) | `<part>-<x>` |
| `<pred>-sample`, `<pred>-kw`, `<x>-o` | `<part>-well-formed`, `<part>-frame`, `<x>-hand` |
| `rk-<x>`, `<x>-rk`; `bc-<x>`, `<x>-bc` | `i12-ranks-<x>`; `cascade-bound-<x>` |
| `KW`, `KW8`, `KW10`, `RKey`, `TKey` | `I10TaskView`, `I8ClosedView`, `I10CurrentView`, `RunKey`, `TaskKey` |
| `<x>-cur`, `<x>-h1`, `<x>-h0`, `<x>-h0-at` | `<x>-in-run`, `<x>-first-handle`, `<x>-no-handles`, `<x>-zero-handles` |
| `i1-own`, `i1-runs` (literal readings) | `lit-i1-own`, `lit-i1-runs` |

## The invariant: bundles and the chain

`well-formed w` (`edits`) is the base of every proof: exact pending counts, every edge's creditor and
debtor exist and have the right kind, ids are unique and below the allocator. A *bundle* is
`well-formed w && rest w`. Its step theorem is built from one lemma per primitive table edit (the rest
part under that edit) and then carried over every composite lemma of `step-well-formed` by the generic step
tree (`pres.part`: `mk-bundle`, `prim!`; `pres.tree`: `part!`, `restate!`; the part's table supplies
its own proof for a transition whose rest part is not compositional, and the facts a leaf needs).
Every generated lemma is kernel-checked.

The bundles form one chain, one link per proof campaign. Each link is `(Bool.and previous new)` and has
`step-<link> : link w -> link (world-step w it)` and `<link>-empty`:

| Link | Adds | Spec | Namespace |
|------|------|------|-----------|
| chain-start | `acts-parked` activations, `i12-ranks` ranks, `i10-task` task runs, `i9-res` resources, `round-facts` the facts every Rule R round needs: `i7-idle` idle shape, `marks-on-dep` marked edges are dep edges, `refs-not-edges` references are no edge ids, `act-runs-alive` activations' runs are alive, `tombs-dormant` tombstones are dormant | I12, I10 (tasks), I9 (resources), I7, P3 | `inv.base` (parts from `inv.acts`, `inv.rank-step`, `inv.copier`, `inv.idle`, `inv.tomb`) |
| chain-to-i10-current | `i10-current` computation runs (a run's epoch, the current run) | I10 | `inv.i10` |
| chain-to-i11a | `root-scope-reserved` root scope and fork markers, `inv-i11a` retention | I11a | `inv.i11` |
| chain-to-i1-scopes | `i1-scopes` scope parents | I1 | `inv.i1-scopes` |
| chain-to-i5-dep-final | `i5-dep-final` no armed dep edge on a final debtor | I5 | `inv.i5` |
| chain-to-i1-detached-closed | `i1-detached-closed`, `lit-i1-own` owners of tasks, computations, sources | I1 | `inv.i1-owners` |
| chain-to-i1-runs | `i1-runs` resource owners, run entities and scopes, a done run has a cleanup entry | I1, I4 | `inv.i1-runs` |
| chain-to-i8-closed | `i8-closed` closed scopes | I8 | `inv.i8` |
| chain-to-comp-facts | `comp-facts` per-computation facts (done-epoch, C.run) | L5 | `inv.comp-facts` |
| chain-to-i14-ordered | `i14-ordered` validity graph acyclic, no dep edge on an idle debtor | I14, I7 | `inv.i14` |
| chain-to-marks-waiting | `marks-waiting` h-mark: a marked edge is a dep edge on a waiting computation | L5 (P11) | `inv.marks-step` |
| chain-to-edge-kinds | `alive-run-latest` alive runs of a computation are its C.run, `edge-kinds` edge kinds | I10, I9 | `inv.members.base` |
| chain | `current-members` h-mem2: the unfilled members of current computation runs | L5 (P11), I2 | `inv.members.step` |

`inv = chain && i5-seen && inv-i9 && inv-i10-slice && i3` adds the invariants proved alongside the chain:
`i5-seen` I5 observe (`inv.base`), `inv-i9` I9 activations and `inv-i10-slice` D0 (`inv`), `i3` I3
(`completion.quiet-world`).

The links are named after the part they reach: `chain-to-<part>` is the conjunction of the parts up to
and including `<part>`. Until the naming pass they were named after obligation P3 and a campaign
letter, and the parts had two- and three-letter names; "Old kernel names" above has the table.

## Invariant table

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

For one source write and a host fork, the physical model now proves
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
| P11 | h-mark and h-mem2 are step invariants | proved | `step-h-mark-total` (`inv.marks-step`), `step-h-mem2-total`, `l5-safety-total` (`inv.members.step`) |
| P12 | I14 acyclic | proved | `step-i14-total` (`inv.i14`) |

Fuel with no sufficiency theorem (fuel is a parameter, convergence a checked flag): the I12 raise loop
(an exhausted raise refuses T6), the dirty cone and `cur-scope`. The Derive/blocked worklist always
converges (`blocked-converged-all`, `progress.measures`); its completeness against `Derive`
(`blocked-complete`, `engine`) still takes a closure premise (every non-leaf member debtor of a candidate
is a candidate), which is not proved for reachable worlds and which no headline theorem uses.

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

## Notes

- `STATUS.md`: one row per §6 item, P1–P12, D0 and G5 with its status, theorems and gap (generated,
  checked by `spindel.status-test`).
- `docs/readings.md`: every place the model reads the spec non-literally, with its decision.
- `notes/LAYER2.md`: the design note for layer 2.
- `notes/ansatz-fixes.md`: the ansatz gaps found by the model and the obligations tracker;
  `notes/ansatz-gaps.md`: their repros.
- `notes/history/PLAN.md`: the journal of the proof campaign in order (per branch: what was proved,
  model changes, questions to and answers from the engine session). It uses the old namespace names.
- `notes/proof-layout.md`: how to make the preservation proofs readable: the proof idea of "How the step
  proof works" with measurements, the options (views and frames, exemption forms for deferred
  violations, a generic step tree, transition summaries), the target layout, staging and risks.
- `notes/generic-preservation.md`: replacing the lemma copier by one generic preservation theorem over a
  structure of per-primitive obligations; a prototype (`notes/generic-preservation-proto.clj`) and the path.
- `notes/hm13-contracts.edn`, `notes/hm14-contracts.edn`: working contracts of two h-mem2 stages
  (`inv.members.await-raw`, `inv.members.dispatch`).
