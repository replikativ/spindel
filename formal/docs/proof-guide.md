# Working on the proofs

For contributors to the formal model. The [README](../README.md) says what is proved and how to run it;
this guide explains how the layer-1 step proof is built and where its pieces live. Paths are relative to
`formal/`.

## How the step proof works

The headline `inv-step` (every step keeps `inv`) is a large proof. This section gives its idea, then the
names, then a reading list. `../notes/proof-layout.md` has the measurements behind the numbers.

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

### How the code expresses it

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

## The invariant: bundles and the chain

`well-formed w` (`edits`) is the base of every proof: exact pending counts, every edge's creditor and
debtor exist and have the right kind, ids are unique and below the allocator. A *bundle* is
`well-formed w && rest w`. Its step theorem is built from one lemma per primitive table edit (the rest
part under that edit) and then carried over every composite lemma of `step-well-formed` by the generic step
tree (`pres.part`: `mk-bundle`, `prim!`; `pres.tree`: `part!`, `restate!`; the part's table supplies
its own proof for a transition whose rest part is not compositional, and the facts a leaf needs).
Every generated lemma is kernel-checked.

The bundles form one chain. Each link is `(Bool.and previous new)` and has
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
and including `<part>`.

## Reading list: the whole proof in 14 stops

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
| Layer-1 invariant proofs | `inv.*` | the bundle chain `chain-start ⊂ … ⊂ chain` (above), one namespace per invariant |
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

