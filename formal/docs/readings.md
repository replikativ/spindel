# Readings: where the model reads the spec non-literally

For reviewers of the formal model. Every entry is a place where the model (`formal/src/`) or the
oracle (`formal/test/spindel/oracle.clj`) states or implements something that differs from the wording
of `docs/engine-spec.md`. Paths are relative to the repository root. Code is cited by namespace and
definition or theorem name (`spindel.engine/cur-closed`, or "`cur-closed` in `spindel.engine`"); the
model's definitions live in `formal/src/`, their theorems in `formal/proof/` under the same name with a
`spindel.proof.` prefix.

A *reading* is a place where the model states or implements something that differs from the spec's
wording: a narrower or broader predicate, an extra guard, a field the spec does not have, or a choice
where the spec is silent. Each entry gives the spec clause, the model's reading, the decision or
justification the code cites, and an assessment:

- **sound**: the reading follows from other spec text, or it only fixes a representation, and the
  oracle compares its consequences;
- **needs sign-off**: the model and the spec wording disagree in substance, so either the spec text
  or the model has to change, and that is the user's decision;
- **unclear**: not settled from the code; the entry says what is missing;
- **partial**: the model's predicate is weaker than the §6 sentence; the gap is recorded as partial in
  `formal/STATUS.md`.

Open decisions and proof gaps are tracked in `formal/STATUS.md`. Where an entry says "documented",
the reading is listed in a docstring and the code was checked against the docstring. Not all of
`spindel.engine`'s readings B1–B24 are derived clause by clause from the spec text; the table says
which are not. A few entries are kept as one line because other documents cite their IDs; for those
the spec states the model's rule, and there is no difference left.

---

## §2 State: model-only fields

**S2-1. `CompRow.tomb`** (the `tomb` field of `spindel.state/CompRow`).
The spec defines the tombstone (§3.2, §3.3 step 1.3) but has no field for it.
- Model: a Boolean set by Rule R's demotion of a computation that has neither a result nor a handle
  (`comp-tomb-row`, `comp-demote-row` in `spindel.rule`).
- It is read by three decisions:
  - normalization does not demote a tombstone again (`spindel.rule/comp-normalized`);
  - the normalization measure (`spindel.rule/comp-active`);
  - `handle-new` refuses a tombstone (`spindel.engine/t-handle-new`).
- It is not projected (`spindel.oracle/world->proj` has no `:tomb`).

Decision cited: "C1 Q6" (the `spindel.rule` ns docstring, the field comment, and the ns docstring of
`spindel.proof.inv.tomb`).
Assessment:
- The representation is **sound** if `tomb` always equals the observable condition that the oracle's
  re-sync uses: not idle, no result, `handles = 0`, `C.run` set and `C.run` in `cleanup`
  (`spindel.oracle/proj->world`). No theorem states that.
- The `handle-new` refusal **needs sign-off**. No spec text refuses a new handle on a tombstone.
  Z#29 ([design history](../../docs/history/engine-design-history.md#history-and-tags)) only says when a new
  handle adds 1.

See finding F7.

**S2-2. `ActRow.spawned`** (the `spawned` field of `spindel.state/ActRow`).
The spec has no such field. The `mine` payload of the `await` item is stored in the activation
(`spindel.engine/await-pre`) and read only by the loser cancel (`spindel.engine/loser-runs`). See R-T6-1.

**S2-3. `Valid.stamp` and `Valid.crank`** (`spindel.state/Valid`).
These are model-only witness fields for I14.
- Written only when a validity entry is recorded (`edge-valid`, `validity-of` in `spindel.rule`), and
  by T27 with the allocator `next-id` as stamp (the sentinel `Valid 0 0 n 0 0`,
  `spindel.step/comp-invalidate-row`).
- Read only by the I14 predicates (`prec14`, `deb14`, `stamp-lt`, `i14-stamps-below` in
  `spindel.inv.i14`) and their proofs in `spindel.proof.inv.i14`.
- Transitions read the debtor, the version and the effect site, never the stamp or the rank
  (`spindel.engine/valid-loop`; `valid-edge`/`react-ok` in `spindel.engine`).
- Projection: `[debtor version]` only (`spindel.oracle/world->proj`).

Assessment: **sound**. This is pure ghost state.

**S2-4. Results are opaque Nats and `::cancelled` is the reserved Nat 1** (`cancelled-code`,
`res-cancelled` in `spindel.rule`).
Assessment: **sound**. It is a representation choice, the engine interns the same way, and the oracle
compares results.

---

## §3 Retention

### §3.1 Roots

**R3.1-2. Host-wait edges are roots through `is-observe = host-cred`.**
Model: `spindel.retain/is-observe`; `spindel.state/host-cred` includes a wait edge with creditor 0.
This matches root 7 (`docs/engine-spec.md` §3.1).
Assessment: **sound**. `host-cred` also exempts these edges from "creditor is an activation" in
`well-formed` (`cred-ok` in `spindel.edits`); §6 I5 names the same exception (I5-1).

**R3.1-3. Roots 5 and 6 key on the savepoint resource.**
Spec §3.1: root 5 is "`pending-activation`, until it is activated or abandoned", root 6 "publications
with `handles > 0` whose edge is armed".
- Model: T17 with kind `rk-savepoint` records one of the world's own publications in `World.pubs`,
  keyed by the resource id (`spindel.engine/arm-pub`). Root 6 (`spindel.retain/armed-pub`) holds while
  that resource is an armed savepoint; root 5 is `pending-act`, the instance's pending savepoint
  resource. An armed savepoint resource retains its owner run (`spindel.retain/res-contrib`), and the
  run retains its entity while it is alive (`run-contrib`). So both roots reach exactly the entity the
  engine holds (`savepoint-held?`: its alive run owns an armed `:savepoint` resource in `W-ARMED` or
  named by `W-PENDING-ACT`), the same set verify's `savepoint-roots` computes.
- Only a task run arms a savepoint (T17's `arm-allowed`, §8.2 S1 "Where"; the engine's
  `savepoint-effect!` refuses a computation body), so the owner run `res-contrib` retains is a task's,
  as in `savepoint-held?`. T17 inserts the row with handles 0; the host's handle count on it
  (`new-pub-handle`) is bookkeeping no retention reads: roots key on the armed resource, own
  publications are no §3.4 admission and are outside `all-ids` (publications are host data, §8.2).
- T21 abandons the pending activation (root 5) with the host's roots and keeps the own publication
  rows (the engine's `release-world*` keeps `W-ARMED`). Its wind-down cancels every run, the parked run
  of a pending publication included: its savepoint resource goes to cancelling, so `armed-pub` is false
  and root 6 is empty after T21 (`spindel.engine/release-world-raw`; samples 88 and 90 replay it
  strictly). GK (`host-roots-revoked-pending-rest`) states, once released, no pending activation, no pin
  and no host-creditor edge; GK's savepoint clause (`savepoints-revoked` in `spindel.completion.quiet`, a
  conjunct of `quiet-world-inv`) states, once released, that no resource is an armed savepoint, so root
  6 is empty. Its T21 case: the wind-down leaves no run alive (`t21-no-alive-run`), and an armed
  savepoint's owner run exists (I1's R1) and is alive (the step invariant `savepoint-owner-alive` in
  `spindel.completion.savepoint-owner`: every run row with the owner's id is alive, no computation's
  run and lists the resource), so none is left (`t21-no-held-savepoint`); after T21 no step arms one
  (T17's `arm-allowed`) and a resource edit only cancels, fires or deletes.
- A derived world (fork, fork effect, instance) starts with `Item.inherit z` (`t-inherit`): its own
  publications start empty (§8.1; the parent's savepoints are dormant there, root 6 stays with the
  parent) and its pending activation is z (the instance's savepoint resource, 0 for a fork); Rule R
  follows at once, as after every item. The engine runs that pass at the child's first gate entry,
  before its first item (§8.1 F6).
- T28 (`[:retire-local]`, Z#77, §8.1 F6): the engine retires a derived world's fork-local runs first
  and then collects what only the parent's publication held, in one commit. The model follows that
  order: when the base holds runs of fork-local tasks (`has-local`), `spindel.layer2.sys/derive-world`
  leaves it unchanged, and the cell's first entry `sys-retire` (`retire-cell`, `retire-world`) applies
  `[:retire-local]` and then `inherit z` (z is the cell's pending activation: 0 for a fork, the
  savepoint's resource for an instance, which is still unborn then: activation waits for `rpend` to
  clear). Every other derived world starts with `inherit` at once. The order matters when what only
  the parent's publication held waits on a fork-local task (sample 91: the engine delivers `::forked`
  to the collected computation's parked run before collecting it, so its validity is its dep edges,
  #{}; collecting first gives the sentinel).
- Oracle evidence: the savepoint fragments (`:savepoint-cycle`, `:savepoint-cycle-fork`,
  `:savepoint-cycle-instance`, in the default pool) and the three fidelity fixtures (a fork whose first
  item observes C; an instance's demotion epoch; a release with a pending publication), recorded as
  samples 88-90, replay strictly. Both projections carry root 6 (`:armed-pubs`: the own publications
  whose savepoint is armed, the engine's `W-ARMED`) and root 5 (`:pending-activation`, while it names
  an armed savepoint), so the oracle compares the roots themselves. The oracle replays the derived
  world's first commit as the two model items (`replay`'s `:first-items`, `first-commit-items`,
  `derive-world` in `spindel.oracle`; a mismatch at the first gate entry is a divergence, `t28-flag`,
  and a derived world never entered has an empty log). Sample 91's child and the fork-local samples
  51-60 replay strictly; 51-60 do not separate the two orders (none parks a computation that only the
  parent's roots hold on a fork-local task), so the discriminating checks are sample 91 and the
  generator fragment `:savepoint-cycle-local` (default and savepoint pools: sample 91's shape under
  random schedules, through a host fork or an instance released unborn or activated), which diverges at
  the derived world's `[:retire-local]` commit when the oracle collects at derivation (seed 20261214,
  program 2).

Assessment: **sound**, matches the engine and verify.

**R3.1-4 (guard). T17 refuses a savepoint arm in a released world, and in a computation run**
(`spindel.engine/arm-allowed`). The second is §8.2 S1 "Where": the engine's `savepoint-effect!`
refuses a computation body before any state change (`src/org/replikativ/spindel/impl/engine.cljc`,
"savepoint in a computation body is not supported"), so a model refusal is its counterpart. Spec §8.2
S1: "Not after T21: no savepoint is armed in a released world". The engine refuses it:
`savepoint-effect!` fails with `::released` in a released world and changes nothing (engine test
`savepoint_test/no-savepoint-is-armed-in-a-released-world`). T21's wind-down cancels every run, so no
normal run (T17 needs one, `run-normal`) survives T21, and a released world spawns none (spawns and
creations are refused once released, `create-in-scope-refused`): the released half of the guard is
unreachable after T21 in the model as in the engine. The guard stays as the spec's rule. GK's
savepoint clause uses it at T17 (`gks-arm-guard`) instead of carrying "no normal run" past T21; the
computation half gives `savepoint-owner-alive` its "no computation's run" at the arm (`sv-arm-task`).
Assessment: **sound** (faithful guard: the engine refuses the arm, spec §8.2 S1). The engine test
above is the evidence: the refusal throws in the body before any commit, so the engine's log has no
`[:arm …]` entry to replay, and an oracle sample of that test could not exercise `arm-allowed`.

**R3.1-5. A `with-scope`'s close after T21 finds its scope gone** (`close-absent`, `t-close-scope` in
`spindel.engine`). T21's wind-down closes every open explicit scope outside the kept region (the run
scopes of runs that are done or in a `finally`, and the explicit scopes below them) and removes it
once its subtree is empty. A run that was parked inside such a `with-scope` unwinds after T21 and
reaches the end of the block: the engine's `close-scope-fx!` accepts the `[:close-scope s]` and changes
nothing. The model accepts `t-close-scope` on an absent scope row as a no-op (`close-absent`) and
refuses it only on an existing scope that is not explicit. Spec T16 removes a scope row once its
subtree is empty and says nothing of a later close; the engine's acceptance is the counterpart.
Assessment: **sound** (matches the engine).

**R3.1-6. T21's wind-down rules and what discriminates them** (`wind-kept`, `kept-scopes`,
`wind-close`, `done-res-cancel` in `spindel.engine`). The kept region is the run scopes of runs that
are done or in a `finally` (the engine's R-ACT done or R-INFIN > 0), read once from the world T21
starts from (the engine's snapshot before anything closes), and `done-res-cancel` cancels the resources
of a completed (done, mode normal) run, as the engine's `cancel!` of a completed run does. Evidence
beyond the proofs, by ablation (the rule patched in the compiled model, then the generated fragment
`:wind-down` alone; `formal/dev/ablation/wind_down.clj`):
- *kept read live during a close's descent* (every run the close cancels is done when the descent
  reaches its run scope, so every run scope is kept): diverges at the first program's
  `[:release-world]` commit (seed 20261233, program 0: a closed task's run scope and the explicit scope
  below it stay open in the ablation). This is the engine's reason for the snapshot.
- *the `done` half of `wind-kept` dropped* (kept = in a `finally` only): diverges at seed 20261233,
  program 3, once the fragment cancels a task with a `finally` clause just before the release, so that
  T21 finds its run done and in cleanup but not yet in the clause (`:finally-task`); the engine keeps
  its run scope and the explicit scope in it open, the ablation closes them.
- *kept re-read between the closes, the closes cancelling inline* (the engine's order): equivalent in
  the model, and not discriminated (seed 20261233, 96 programs pass). A close cancels only runs of
  tasks owned in the closed subtree, whose run scopes lie in that subtree and close with it; a
  computation's run is not cancelled by a close; so no later scope in the list lies below a run an
  earlier close made done. The model folds every close before the one cancel cascade.
- *`done-res-cancel`*: not reached by the generator and, as far as we know, not reachable in the
  model. It needs a run that completes while it owns an armed resource. Every resource is armed by T17
  together with a park on it (`arm-park`), the run wakes when that resource fires or is cancelled (a
  group await's losers are tasks, `then-cancel-losers`), and a savepoint is refused in a computation
  body; T12's stale-computation branch skips `cancel-res` but its run owns no armed resource for the
  same reason. The rule stays as the engine's (an unfinished await-op of a completed run, C1, which the
  model's resources do not have); its proofs carry it.

Assessment: **sound** (the two discriminated rules diverge when ablated; the other two are argued
above).

### §3.2 Retention edges

**R3.2-1 to R3.2-5** (readings 1-5 of the `spindel.retain` ns docstring, documented):
1. `C.run` is the latest run, and needs-run is defined from `done-epoch`, `epoch` and `C.run` (Z#1).
2. A scope retains the *task* while it runs, not the run directly.
3. A run keeps no reason for its creations (Z#2).
4. Savepoint edges are retained explicitly and as members.
5. 0 means "none".

Assessment: **sound**. They are representation choices consistent with `docs/engine-spec.md` §3.2.

**R3.2-6. Prefix candidates are not retention edges.**
§3.2 lists "its `basis` (including candidates until release)" (`docs/engine-spec.md` §3.2), and I2 says
"Prefix candidate status adds no retention reference" (`docs/engine-spec.md` §6 I2). Model:
`spindel.retain/retain-succ` has no contribution from `prefix-creations` or `prefix-reads`, and the
field comment in `spindel.state/CompRow` says that candidates "identify existing basis entries and dep
edges. Rule R already retains both".
Assessment: **sound**, under the stated premise that every candidate is an existing basis entry or dep
edge. No invariant states that premise. See finding F5.

### §3.3 Rule R

These readings are documented in the `spindel.rule` ns docstring ("Readings", numbered 1-16).

**R3.3-1** (rule.clj reading 1). "Work owned by S" means the non-done runs of tasks owned in S's
subtree. Computations owned there are not cancelled.
Assessment: **sound** with §3.2 ("its owner scope does not keep it", `docs/engine-spec.md` §3.2).
§6 I8 reads "owns" the same way.

**R3.3-2** (readings 2, 3 and 6). These cover T14's children (the whole subtree), T16 closing run
scopes, and the definition of "subtree empty".
Assessment: **sound**. Not derived clause by clause from T16 (`docs/engine-spec.md` §5.1 T16).

**R3.3-3** (reading 4). A cancelled task without a result gets `err ::cancelled` and becomes final
(Z#39).
Assessment: **sound** ([design history](../../docs/history/engine-design-history.md#history-and-tags)).

**R3.3-4** (reading 5). "The head finalizer's cleanup slice is not represented: `slice` is unchanged
by cancel".
Assessment: **sound** for the ordinary items. The cleanup slice is modelled separately by
`finalize R` (B18).

**R3.3-5** (reading 7). Validity of an edge that never consumed a version is `(0, 0)`. Debtor 0 never
exists, so validation fails.
Assessment: **sound** (Z#24, `docs/engine-spec.md` §3.3).

**R3.3-7** (readings 8, 13 and 14). Detach is state-based and runs before the loop and in every round.
Detach also applies to computations (Z#23). Rule R repeats rounds until there are no orphans (Z#25).
Assessment: **sound** (`docs/engine-spec.md` §3.3).

**R3.3-8** (reading 16). Closing a source wakes its member edges and wait edges, and then T10 runs.
Tracks (non-member dep edges) are not invalidated by a close.
Assessment: **sound** per Z#53 ([design history](../../docs/history/engine-design-history.md#history-and-tags)).
The "tracks" clause is not derived from the spec text.

### §3.4 Admissions

**R3.4-1. Admission policy: keep while `held`; never drop by policy.**
Model: the §3.4 paragraph of the `spindel.retain` ns docstring and `admitted` there. Spec: an idle
computation "*must* be dropped when it is not `held`", and eviction of an otherwise eligible idle
cached result is implementation policy (`docs/engine-spec.md` §3.4).
Assessment: **sound**. The model picks one admissible policy. The oracle forces the engine to use the
same one. That is a property of the oracle, not of the spec.

**R3.4-2. Field trimming is not modelled** (`spindel.retain` ns docstring).
Assessment: **sound**. It does not affect retention.

### Storage and cleanup entries

**R3-S1. Storage = finalizer refs of live runs, closed upward under the current parent chain**
(`storage`, `anc-close` in `spindel.retain`).
Assessment: **sound** (`docs/engine-spec.md` §3.2, Z#38/Z#52).

**R3-S2. `CleanupRow.rows` is model state that feeds the filter, and the oracle compares only the
cleanup keys.**
- `spindel.retain/cleanup-rows` reads the recorded `rows` lists.
- `spindel.oracle/canon` keeps only the cleanup keys.

Assessment: **sound** as a representation, provided the recorded rows equal what the spec says an
entry retains (`docs/engine-spec.md` §3.2). The oracle checks this only through the
consequences, namely which rows survive the filter. The recorded rows are a snapshot (`cleanup-rows-of`
at T12/T14); `cleanup-base` reads them through `held-rows` (R3-S3).

**R3-S3. A done task with no run is not among the rows a cleanup entry retains**
(`held-rows`, `stored-held` in `spindel.retain`).
Spec: `cleanup[R]` retains "the rows it owns that have no other reason" (§3.2 cleanup table), and "a
done task leaves its owner scope when its run retires, not when it finishes" (Z#56). The entry's rows
are a snapshot of the run scope's subtree and the tasks and sources owned there. `cleanup-base` keeps a
stored id only while it names a scope, a source, or a task that has no result or still has its run
(`stored-held`, read from the tables at every Rule R pass, as the ancestor chain is; the tombstone
notion of rule.clj's `task-held-in` and ledger's `task-held`). An id with no row adds nothing either
way, so the filter does not change what it reads: `held-rows-filter`, and with it `cleanup-filter` and
`keep-filter`, keep their statements.
The alternative, T13 removing the task from every entry's rows (`cleanup-drop` at each retirement),
covers only a task stored before its run retires (a done task kept by its handle and stored when a
later entry is created would need a second filter at the snapshot), and adds a cleanup edit to
`retire-run`, so every per-invariant lemma of `t13-retire-with-subtree`/`clear-comp-run` and the
generated tree's sites would need a case for it. The filter changes two proofs (`cleanup-in-filter`,
`crows-in-ok`) and no transition.
Assessment: **sound** (matches the engine on samples 91 and 92).

---

## §4/§5 Transitions

### engine.clj readings B1–B24

These are documented in the `spindel.engine` ns docstring ("Readings", B1–B24).

| # | Reading (short) | Assessment |
|---|---|---|
| B1 | Demand inside the transition only revalidates. T5 and T11 are separate items. | sound (§5.1's "first slice is the next step"); not derived clause by clause from the spec text |
| B2 | T5 on an invalid idle computation steps its epoch. | not derived clause by clause from the spec text |
| B3 | T3 adoption keeps handles. An absent id must be `next-id`. | sound (Z#29) |
| B4 | Eligibility uses the least fixpoint `blocked-set`. | sound ("spec answer: the engine uses it") |
| B5 | Settle fires per Z#30. Demotion and removal do not settle. | not derived clause by clause from the spec text |
| B6 | T6 parks unless the fast path resumed. | sound |
| B7 | I12 by height adjustment. A reactivation edge whose raise fails is dropped (`react-add`). | **needs sign-off** for the drop branch: the spec has no "drop the reactivation edge" outcome. The docstring calls it "not expected". No theorem says it never happens. |
| B8 | T6 debtor kinds and fast-ready cases. Mailbox or semaphore members are refused (Z#54). | sound |
| B9 | `any`/`all` losers: the tasks of `mine` owned by the run's *scope* (`R.scope`) that still run and have no other out-edge. | **needs sign-off**, see R-T6-1 |
| B10 | T22 host-wait consumption. | sound (Z#27, Z#53) |
| B11 | T12 releases the adoption basis. | not derived clause by clause from the spec text |
| B12 | Scheduling choice. | sound |
| B13 | Computations are never final (Z#32). | sound |
| B14 | Re-spawn by `fresh` naming a basis task. Inputs are compared as lists. | sound (§5.2) |
| B15 | "Current scope" of a task run is the largest *open* explicit scope reachable from `R.scope` through open explicit children (`spindel.engine/cur-scope`). | **unclear**, see R-T4-2 |
| B16 | `deliver` only on an open, undelivered deferred. | sound (Z#36) |
| B17 | post/release/take waiter choice: smallest id, current parked run. | not derived clause by clause from the spec text |
| B18 | Finally regions, the cleanup slice, and Z#40/Z#43/Z#44. | sound; Z#44 is documented ("the model has no per-run attribution state") |
| B19 | Host cancel needs a run that is not done and holds no slice (Z#37). | sound |
| B20 | `open-scope` is a child of the run's current scope with no effect-index step. Detach re-parents (Z#41) and is refused into its own subtree (Z#69). | sound |
| B21 | `release-world` sets every handle count to 0 instead of removing the rows of released handles. | **needs sign-off**: the docstring itself says "spec: released handles' rows are removed; the engine keeps handle counts" |
| B22 | T1 in a body adopts a source of the basis by creation key (Z#82). | sound |
| B23 | Every demand on an idle computation clears `idle` in the demanding transition (Z#33/Z#34). | sound |
| B24 | `arm` is one item (Z#55). T15 is accepted any time after T14. | sound |

### Model-only guards (refusals the spec does not state)

**R-G1. `cur-closed`: spawn (T4) and `create-source` (T1) from a task run whose current scope is
closed are refused.**
- Definition: `spindel.engine/cur-closed` (with `run-cur-closed`).
- Used through `spindel.engine/create-in-scope-refused`, which `transition` applies to
  `create-source`, `spawn` and `router-create`.
- Spec T1 and T4 (`docs/engine-spec.md` §5.1, T1 and T4 rows) have no such refusal.
- Decision: "a reachable-equivalent guard … that keeps I8's proof local" (the comment above
  `run-cur-closed`).
- The obligation that the guard never fires is P10, which is open (`formal/STATUS.md` P10 row;
  `docs/engine-spec.md` §11).
- The engine has no such check: it creates the row under `current-scope!` unconditionally
  (`create-source-in-run!` for sources and `start-task-at!` for spawn, in
  `src/org/replikativ/spindel/impl/engine.cljc`).

Assessment: **needs sign-off until P10 is proved**. If the guard ever fired on an engine trace, the
oracle would report an acceptance divergence (`replay`'s `(not= accepted m-acc)`), because the
engine accepts. The oracle also checks the tripwire `cur-open-ok` (`spindel.inv.i8`) at every commit
(its `:cur-open-ok` flag).

**R-G2. T6 is refused when the I12 rank raise exhausts its budget.**
`formal/STATUS.md` I12 row ("T6 can also refuse on rank-raise exhaustion"). Spec I12
(`docs/engine-spec.md` §6 I12) names only the `::cycle` refusal.
Assessment: **needs sign-off**, for the same reason as R-G1. Proving that the budget suffices is open
(the spec says so). The oracle detects a firing as an acceptance divergence.

The precheck also follows a saved dependency. Suppose B previously read A,
then B lost its observer. If a new run of A now awaits B, the path B → A
would close a cycle. Both the runtime and `await-cycle` inspect B's saved
reads before modifying either computation. The 19-commit JVM history checks
the refusal and its unchanged allocator, effect index and cursor. Sample 44
covers a cycle over live edges.
[Idle-cycle history](../test/spindel/oracle/idle-cycle.edn)

**R-G3. `complete` with result tag `none` is refused** (`spindel.engine/complete-refused`).
Assessment: **sound**. Z#50 says a result is `ok` or `err`, never none
([design history](../../docs/history/engine-design-history.md#history-and-tags)), so the item is malformed.

**R-G4. `handle-new` on a tombstone is refused** (`spindel.engine/t-handle-new`).
See S2-1. Assessment: **needs sign-off**.

### Other transition readings

**R-T6-1. "Loser tasks created by R for this await" (T6, `docs/engine-spec.md` §5.1 T6; Z#61 in the
[design history](../../docs/history/engine-design-history.md#history-and-tags)).**
- Model: the losers are the tasks in the item's `mine` list (stored as `spawned`) that are owned by
  `R.scope`, whose run is alive, and on which no edge exists (`loser-task`, `loser-runs` in
  `spindel.engine`; B9).
- Engine: member debtors that are tasks owned by the run scope, with exactly one out-edge and a run
  (`cancel-losers!` in `src/org/replikativ/spindel/impl/engine.cljc`).
- The oracle's re-sync reconstructs `spawned` the same way (`spindel.oracle/proj->world`).
- "Created for this await" is therefore read as "an operand owned by R's run scope and awaited only
  here". `mine` is not checked against the await's operands (`spindel.engine/await-ok`).
- A task spawned inside an explicit scope that R opened is owned by that scope, not by `R.scope`
  (B15), so it is never a loser.

Assessment: **needs sign-off**. The engine and the model agree with each other, so the oracle cannot
show a deviation from the spec sentence.

**R-T4-1. The run scope of a task owned by a computation has parent 0.**
- Spec T4: "run scope with parent `K.owner`" (`docs/engine-spec.md` §5.1 T4).
- Model: `task-scope-parent w owner = if (scope-has w owner) owner 0`
  (`spindel.engine/task-scope-parent`), used by `spindel.engine/spawn-rows`.

Assessment: **sound** as a representation, since a computation id names no scope. §6 I1 names this
case as an exception. See I1-1.

**R-T4-2. "Current scope" (B15).**
- Model: the largest id among `R.scope` and the open explicit scopes reachable from it through open
  explicit children (`spindel.engine/cur-scope`).
- Engine: the top of the run's own scope stack (`R-SCOPES`), else the run scope (`current-scope!` in
  `src/org/replikativ/spindel/impl/engine.cljc`).
- Spec: "Owner is the current scope" (`docs/engine-spec.md` §5.1 T1).

Assessment: **unclear**. The two agree when every open explicit child of a run's scope chain was opened
by that run and ids grow with nesting. That this holds in every reachable world is not established.
The oracle compares owners, so a disagreement would show as a divergence. Fuel sufficiency of
`cur-scope` is also listed as open (`docs/engine-spec.md` §11).

**R-T9-1. Savepoint edges do nothing when they fire in layer 1.**
`fire-savepoint-todo w e = w` (`spindel.step/fire-savepoint-todo`, with a "TODO" comment; the
`spindel.step` ns docstring has the same TODO).
Assessment: **sound, dead branch**. No layer-1 transition creates an edge of kind `ek-savepoint`
(the constant is used only by `fire-savepoint-todo`'s dispatch and `sp-edge-of`): layer 1 represents
a savepoint as a resource of its own kind with a wait edge (`rk-savepoint`, `spindel.state`).
The TODO should say so. Roots 5 and 6 key on the savepoint resource instead (R3.1-3).

**R-T2-1. Deltas are not modelled (A#1). Rerun sources are implicit, not created by T1**
(the T1 and T2 lines of the `spindel.step` ns docstring).
Assessment: **sound** (documented representation choices).

---

### §4.3 router readings

**R-RT-1. A router is retained through roots, not through `retain-succ` edges.**
- Spec §3.2: a router is kept by its registered obligation and by the `Router` values that hold an
  allowance in its generation; `W.routers` is a lookup index, not a root.
- Model: a router row R has no node in the id space (`all-ids`), so nothing can point at it. A kept R
  (running, or `held` through `handles`) contributes its control stream, topic streams, pending replies
  and T as roots (`spindel.retain/router-roots`), and the Rule R filter keeps exactly the kept routers
  (`tbl-filter (router-kept ...)` in `spindel.retain/filter-world`).
- Engine: R is held by its `Router` handles and by its registered obligation (`ref-inc!` on the
  obligation's edge in `router-create!`, `src/org/replikativ/spindel/impl/engine.cljc`). No row stores
  R's id as a successor.
- Assessment: **sound**. The reachable set is the same as with R as a node whose only predecessors are
  those two roots. Edges into R would need a model node that no row can name.

**R-RT-2. In T12 and in the cancelled debtor side, the obligation follows the worker's completion.**
- Engine: the worker's end calls `router-transition!` before `finish-task!` and `retire-check!`
  (`complete!` in `engine.cljc`); cancellation calls it before `finish-task!` (`cancel!`).
- Model: `t12-complete` is `oblig-done (complete-raw ...)` (`spindel.engine/t12-complete`), and the
  `debtor-side` of a task is `oblig-worker (clear-rtasks (fire-task-cancelled ...))`
  (`spindel.rule/debtor-side`).
- The two orders touch disjoint rows. The worker has no handle and no await edge (B2), so its
  completion settles nothing that the obligation reads. The obligation reads only R's row, its
  streams, T and its pending replies, none of which the completion changes.
- Assessment: **sound** (the strict replay of `log-sample-router.edn` and the router pool agree).

**R-RT-3. A sealed creation inserts R before T.**
- `spindel.engine/t-router-sealed` inserts R's row (id x, `:failed`), then T (x + 1) by
  `terminal-link`, then ends T with `::sealed`. This is the engine's id order: R's id is allocated
  before T's.
- Assessment: **sound**. The ids and the journal are unchanged. In the reordered form, the proofs can
  use T's freshness after R's bump.

**R-RT-4. T28's fork-local obligations run after the retired runs.**
- Model: `t28-retire-local` retires the runs, then raises the obligation of each router whose worker is
  fork-local (`oblig-locals` through `oblig-raise`, `spindel.engine`), `:cancelled` in phase `:live`.
  In a fork it runs; in an unborn instance it is owed (R-RT-8).
- Engine: T16's backstop runs as the fork-local scopes close inside `[:retire-local]`
  (`router-backstop!`). The supply sits on that `[:retire-local]` item (`router-test`
  `retire-local-carries-the-supply-of-a-fork-local-router`).
- Assessment: **sound** for the outermost-item supply rule (§4.3). Within the item, the model runs the
  obligations after all runs retired, the engine as each scope closes. The obligation's rows are disjoint
  from the retired runs' rows (R-RT-2), and it counts no handle on an inherited row (`alias-count`).

**R-RT-5. I1's closed half allows a running router's streams.**
- A source with owner 0 is closed, or it is a stream of a router that holds it
  (`spindel.inv.i1-owners/src0-ok`). The router's close obligation closes it.
- I1's rest part also carries `routers-ok` (`spindel.inv.i1-owners`): router ids are below the
  allocator and distinct. Without that, the obligation's `router-upd` would not name exactly one router.
- Assessment: **sound**. The spec states I1 for sources owned by a scope. §4.3 gives a router's streams
  owner 0 and makes R responsible for them. `docs/engine-spec.md` I1 has the router clause.

**R-RT-6. A released world counts no alias allowance, in the model and in the engine.**
- Model: `alias-count` adds T's +1 handle only on a world that is not released
  (`spindel.rule/alias-count`). The engine's `fresh-alias!` has the same test: on a released world an
  own row's alias starts no generation and adds no handle (`engine.cljc`, `fresh-alias!`).
- Neither path is reached. A late or sealed `sub` is refused once the world is released (transition's
  `world-released`). In phase `:release`, an obligation delivers no aliases. After T21 no router runs:
  the sweep at the end of the wind-down (R-RT-7) runs every obligation left.
- Removing the guard from the model does not work as the proofs stand. GK (`host-roots-revoked`:
  every count is 0 once released) is proved per primitive edit. At `alias-count` it then needs "not
  released" from the path. That holds there only because a running router's obligation runs before
  T21 or inside its wind-down. The obligation takes R's row, not a lookup in the world, so that fact
  would have to be threaded from all five obligation callers (T12, the cancelled debtor side, T28, the
  sweep) through `oblig-run`. GK's router clause (`routers-revoked`, R-RT-7) does not reach a row passed
  in that way. The guard stays, and the engine has the same guard, so the two take the same step.
- Assessment: **sound**. The guard changes no reachable state: the oracle's replays agree.

**R-RT-7. T21 ends with a sweep of the routers still running.**
- Model: `release-world-raw` runs `oblig-sweep` after the cancel cascade, inside `winding` (phase
  `:release`): every router still running runs its obligation, `:cancelled`, in ascending ID
  (`oblig-running`, `oblig-sweep` in `spindel.engine`). Engine: `router-sweep!` at the end of
  `wind-down!`, after the runs are cancelled, under the same `W-PHASE :release` (`engine.cljc`).
- On reachable worlds both are no-ops: the wind-down cancels every worker, and a worker's cancel runs
  its obligation. If the engine ever left a router running past T21, its sweep would supply an
  obligation the model's cascade did not, and the oracle replay would diverge. In verify mode the
  engine's sweep also records a Rule R reference-check failure (`verify-checks` `:sweep`), so a
  regression is reported, not repaired silently.
- The model's sweep takes the first running row of each ID (`router-running-of`). Router IDs are
  distinct on reachable worlds (R-RT-5), as the engine's `W-ROUTERS` keys are. The lookup keeps the
  sweep's postcondition, "no router is running", provable without that fact.
- With the sweep, GK gets its router clause (`routers-revoked` in `spindel.completion.quiet`): once
  released, no router is running and none holds a `Router` allowance, so `router-roots` is empty in a
  quiet world. The stronger invariant, a running router has a live worker run (or the world is unborn
  and owes its obligation), is `routers-live` (R-RT-9).
- `router-ev` is refused once released (`t-router-ev`), and the oracle reports a refused one as a
  supply divergence: after T21 no obligation is live, so there is no alias evidence to deliver.
- Assessment: **sound**. The model and the engine take the same steps. The strict replays agree.

**R-RT-8. An unborn world executes no router obligation.**
- Rule (`docs/engine-spec.md` §4.3, §5.1 T28, §8.1 F6): T28 and the inherited collection run at the
  first gate entry, also in an unborn instance. An obligation raised while the world is unborn is
  owed: R stays `:running`. At the activation (S4) the owed obligations run before the pending
  savepoint fires, `:cancelled` in phase `:live`, their supply on the activation's `[:resource-fire]`
  entry. At the discard (E4) they are dropped unexecuted: no settle, no alias, no supply, and T21's
  sweep does not run (E4 runs no wind-down).
- Engine: `router-transition!` records an obligation raised under `W-UNBORN` in `W-OWED` (router id →
  router) instead of running it; `activate!` clears `W-UNBORN` and runs them (`run-owed!`, ascending
  ID) before `sp-fire!`; the E4 branch of `release-world*` clears `W-OWED`.
- Model: the same steps. The world carries `unborn` (set by layer 2's `inst-world`) and the owed set
  `owed` (ascending router IDs). Every trigger raises through `oblig-raise`: T12's worker completion
  (`oblig-done`), T14's cancelled debtor (`oblig-worker`, also a host `cancel-task!` of a non-fork-local
  owner rebound into the instance) and T28 (`oblig-locals`). While `unborn` it inserts the router's ID
  into `owed`, else it runs the obligation. `t-resource-fire` on the armed pending activation of an unborn
  world (`act-due`) first runs `act-owed`: it clears `unborn`, empties `owed` and runs each owed
  obligation in ascending ID (`oblig-running`), then fires as T18 (refused with the world unchanged).
  `release-unborn` sets the flag and empties `owed`. T21's sweep is not gated: an unborn world never
  runs T21 (E4 runs no wind-down). The oracle projects `:unborn` and `:owed` on both sides and compares
  them strictly.
- Layer 2 follows E4 and a refused activation. `SysReach.step` goes through `sys-item`: a
  `release-world` of an unborn cell is its E4 release (`sys-release-unborn`), never T21 and its sweep, as
  the engine's `release-world*` takes E4 while `W-UNBORN`. The fire of an unborn cell's pending savepoint
  is refused there (`pending-fire`): only `sys-activate` fires it, with the owed obligations, the cleared
  unborn flag and the birth together, as the engine's `activate!` does under its gate, so a release after
  the activation is T21 (`sys_test` `c1-the-pending-savepoint-fires-only-by-activation`). `act-ok`
  requires the engine's guard (`activate!`: unborn and the pending savepoint armed, `sp-res`, else
  `:missing`) through `act-due`; then T18 accepts the fire. A refused activation leaves the cell unborn
  and the world's `unborn` and `owed` intact (`sys_test` `c1-unborn-release-world-is-e4`,
  `c1-activation-needs-an-armed-pending-savepoint`; the router sample `:cancel-refused`: the router in
  the savepoint-taking task, its rebound handle cancelled before activation).
- The routers of a discarded instance stay as they are in the model: its release of an unborn instance
  sets the flag and empties `owed`, and GK does not cover an E4-released instance (layer 2: a live cell
  is an E4-released unborn instance or holds `quiet-world-inv`). The engine reclaims them physically
  (F3, no semantics): after the E4 commit, `reclaim-discarded-routers!` drops the run rows, each router
  scope's `S-OBLIG` and the router index; each own worker leaves its owner scope's `S-TASKS` and drops
  its `K-BODY`; each own Router row drops its `T`, worker, scope and cell slots, `T` its owner, and the
  `Router` cell (reached through the row's weak `RT-CELL`) its pin on `T`. Nothing is settled (no
  supply, no alias). A held instance, reply and Router together reach none of the worker's captures; the
  reply reads `::released`, and a `sub` on the Router is refused with `::released` (`router-test`
  `a-discarded-instance-reclaims-its-router-graph`).
- A T19 queued behind the discard is refused inside its item (`gen-drop!` rechecks `W-RELEASED`), the
  model's refusal of a host item in a released world (`host-item-refused`); E4 keeps the counts, so the
  count check alone would accept it (`router-test` `a-t19-queued-behind-an-e4-discard-is-refused`).
- Assessment: **sound** on the oracle's replays (the trace of seed 20261129 program 12, and the router
  samples `:cancel-unborn`, `:cancel-activate` and `:cancel-refused`: T14 before the discard, before the
  activation, and before a refused activation).

**R-RT-9. The running routers' workers are distinct.**
- The property (s2, `workers-distinct`): two running routers of distinct IDs have distinct workers
  (`routers-live-workers-distinct`). With `routers-ok` (no two routers share an ID, a separate part on
  reachable worlds) any two running routers have distinct workers. So the lookup by worker that a
  worker's end uses (`router-of-worker`, from T12's `oblig-done` and T14's `oblig-worker`) can find only
  the router that allocated that worker. This is a reading of the two facts, not a theorem of its own.
  T28's `oblig-locals` looks routers up by ID, not by worker. The model has no `S-OBLIG` table: outside
  an E4-released instance, a router's obligation is registered exactly while its row is `:running`.
- The invariant (`spindel.inv.routers-live/routers-live`, a conjunct of `quiet-world-inv`): a running
  router's worker is its ID + 4 (s3), and either the worker task exists and has a run that is not done
  (s1), or the world is unborn and the router's ID is owed (R-RT-8). A router that is not running
  names worker 0 (its transition and a sealed creation write 0).
- s3 is the proof device. A router's creation allocates its worker as ID + 4 (`router-rows`). From s3,
  the repair after a worker's run ends finds its router by the worker (ID = worker - 4), and s2 follows
  at once. The spec does not state s3, but `routers-live` is a conjunct of `quiet-world-inv` and so of
  layer 2's `sys-reach-inv` (through `cq`): a change to how a router's creation allocates its worker
  changes what that headline states.
- The proof (`step-routers-live`) goes through the generic tree with an exempt form: inside a step a
  running router may lack its witness while its worker's ended run waits for the obligation (T14's local
  part raises it at once, T12 after its cascade), while T28 retires the fork-local runs before
  `oblig-locals` visits the routers, and while the activation runs the owed obligations or a new router
  waits for its worker task. `oblig-run`'s tails and replies only wake runs (`run-wake` keeps the run
  key), so no other worker's run ends inside an obligation. Rule R keeps every run that is not done and
  the task it runs: normalized, both are live.
- Layer 2: an E4-released instance is exempt through `cq` (its owed obligations are dropped unexecuted
  and its routers stay running with no worker run). `quiet-world-inv-set-unborn` is one way: marking a
  world unborn (`inst-world`) keeps `routers-live`; the activation clears the mark inside the step.
- Not established: removing T21's sweep (R-RT-7) and the `alias-count` guard (R-RT-6), both kept.
  `routers-live` is a fact of committed states; it does not say the sweep finds nothing. Removing the
  sweep needs a result about the world just before it, for every admitted T21 call: after the
  wind-down's cancels, no router is running. `routers-live` is one input to that argument, not the
  argument. It is also not enough as it stands: an unborn world with an owed router satisfies it with
  no worker run, and the layer-1 T21 transition, called directly, still sweeps that router (layer 2
  sends a release of an unborn cell to E4 instead). Removing the released-world guard in `alias-count`
  needs a separate argument that no obligation delivers an alias once released, at the `oblig-run`
  call sites.
- Assessment: **sound**, proved for Item steps (`step-routers-live`, `routers-live-workers-distinct`).

## §6 Invariants and temporal laws

This section covers the readings where the model's predicate differs from the §6 wording. The item
table in `formal/STATUS.md` lists which predicates are proved and which are partial.

**I1-1. Scope parents: parent 0 is allowed for every non-root scope.**
- Spec §6 I1: "every non-root scope has an existing parent, except a computation run's scope and the
  run scope of a task owned by a computation, which have none (Z#26; R-T4-1)".
- Model: `spindel.inv/lit-scope-parent` accepts root kind, `parent = 0`, or an existing parent.
- The comment above it justifies the 0 case by "Z#26 computation run scope". The predicate does not
  restrict the exemption to the two kinds of scope §6 names.

Assessment: **partial**. The model's predicate is weaker (parent 0 for any kind of scope), so I1 is
listed as partial (`formal/STATUS.md`, G5); narrowing the predicate is model work.

**I1-2. Tasks may have owner 0 (detached) with no cleanup entry.**
- Spec §6 I1: "Every resource, non-detached task and non-detached source has an existing owner, or
  belongs to a cleanup entry … a detached task only finishes its cleanup (§3.3 step 2)".
- Model: `task-owner-ok` accepts owner 0 for every task (`spindel.inv/task-owner-ok`;
  `spindel.inv.i1-owners/lit-i1-own`) and does not state the cleanup-only clause.

Assessment: **partial**. I1 is listed as partial (`formal/STATUS.md`, G5); narrowing the predicate is
model work.

**I1-3. Computations may have owner 0** (Z#23, `spindel.inv/comp-owner-ok`).
Assessment: **sound**. The spec's I1 does not mention computation owners.

**I1-4. Runs: the entity and the run scope exist** (`spindel.inv/run-entity-ok`).
The model is stronger than "belongs to an existing entity (possibly a tombstone …)".
Assessment: **sound**.

**I4-1. Model I4 = "an alive run is in live after an accepted step" plus "a done run has a cleanup
entry".**
The second half is `r3-ok` in `i1-runs` (`spindel.inv.i1-runs/r3-ok`), a conjunct of `inv`. The first
half is `step-i4-p3` (`spindel.proof.inv.base`), which needs `(:accepted (raw w it)) = true` and is not
a conjunct of `inv`; `reach-i4` (`spindel.proof.top`) states it for every world reachable by `Item`s.
Assessment: **sound**. §11 item 2 states the same split.

**I5-1. Host waits are wait edges without an activation** (`spindel.inv/wait-cred-ok` accepts
creditor 0, the host). §6 I5 states this exception (a pending host wait, T22); no difference.

**I7-1. Idle shape.**
- Spec: "an idle computation has no edges, no run, an empty `basis`, no adoption and no prefix
  candidates" (`docs/engine-spec.md` §6 I7).
- Model, in `inv`: `idle-clean` (no run, empty adoption basis and baselines, empty basis), `dm-one`
  (no dep or marked edge with an idle creditor) (both in `spindel.inv.idle`), and the "no dep edge
  with an idle debtor" part of `spindel.inv.i14/i14-ordered`.

Not stated anywhere:
- incoming wait and observe edges on an idle debtor (acknowledged in the `formal/STATUS.md` I7 row);
- empty `prefix-creations`/`prefix-reads`. No predicate in `formal/src/spindel/inv/`, `completion/` or
  `progress/` mentions these fields. `spindel.rule/comp-make-idle` clears them, but no invariant says
  so.

Assessment: **needs sign-off** on whether to close or narrow. See finding F5.

**I9-1. An unwinding run has no activations at all** (`spindel.inv/unwinding-acts-ok`), and *all* its
resources are cancelling or fired (`spindel.inv/lit-i9-res`). The spec says "no ordinary activations"
and "its ordinary resources" (`docs/engine-spec.md` §6 I9).
Assessment: **sound**. The model is stronger. This is consistent because the Z#66 sealed waiter lives
in the finalizer boundary, not in an activation. It holds for ordinary items only. The lexical items
have separate lemmas (`formal/STATUS.md` I9 row).

**I10-1. "Stale and retiring"** is stated through `i10-current` (`spindel.inv.i10`),
`alive-run-latest` and `inv-i10-task`. The exemption lists `gxz`/`gkz` are empty at the top level.
Assessment: **sound**. Not derived clause by clause from the spec text.

**I10-2. E2 allows a wound-down current run.** `i10-current`'s E2 (`cur-fin` in `spindel.inv.i10`), a
model strengthening of §6 I10 (a computation's current run is alive, or C's result is of its epoch), has
the further disjunct `wu`: the run is unwinding and the world is released. T21's wind-down cancels every
run, a computation's current run included; when that run has a `finally` region or an unacknowledged
resource it stays in cleanup until T13, and Rule R does not demote C (the cleanup entry keeps it live),
so C.run names a cancelled run with C.done-epoch < C.epoch, as the engine's C-RUN does. Before release
no cancel reaches a current computation run of a kept computation (the cascade's job condition is
`ncr = ncw or released`).
Scope of the exemption: it is not limited to the runs T21 cancels. Once the world is released, E2
exempts every current computation run that is unwinding, whichever cancel made it so: T21's wind-down,
and any later cancel in the released world, by a cascade of Rule R or of a later transition (the key's
`wu` is `run-unwinding r and released`, read at every step, not recorded at T21). Before release E2 is
unchanged. So the text of the `inv` headlines (`inv-step`, `reach-inv`, and through `sinv`/`pinv`,
`sys-reach-inv`) does not mention it, but `inv` says less in a released world: there, a computation's
current run may be a cancelled run still in cleanup, with C.done-epoch < C.epoch. L5's safety half
takes `released w = false` for the same reason (L5-2).
Assessment: **sound**: §6 I10 does not state E2, and the engine leaves exactly this state (C-RUN names
the cancelled run until T13); the weakening is confined to released worlds.

**I11a-1. Obligations.**
- Model: `spindel.inv/obligations` = runs with open finalizers, open explicit scopes, alive runs, every
  resource, host-creditor edges, pins, rows with `handles > 0`, `pending-act`, and cleanup rows.
- Spec: also "pending world close and owned-child acknowledgements (Z#66 slice 2)"
  (`docs/engine-spec.md` §6 I11a).
- Layer 1 has no world-close state in `spindel.state/World`; the close ledger is in
  `spindel.world-close`, not in `World`.

Assessment: **sound** for layer 1. Those obligations belong to layer 2 and are not covered by the
layer-1 I11a; the `formal/STATUS.md` I11a row says so.

**I16-1. LOC1, run half: holds by definition.**
`spindel.engine/scope-local` counts a run's own scope, so `loc1-runs` (`spindel.proof.local`) is proved
for every world with no premise.
Assessment: **sound**, and it matches the spec's definition of fork-local scope
(`docs/engine-spec.md` §1). The `formal/STATUS.md` I16 row lists it among the proved halves; it holds
by definition.

**I16-2. "A world with `retire ≠ ⊥` has processed no item"** (`docs/engine-spec.md` §6 I16) is
`rinv: rpend → world = rworld` (`spindel.layer2.sys/rinv`). It is proved by `sys-reach-rinv`
(`spindel.proof.layer2.top`). Every `SysReach` constructor that changes a cell's world requires
`rpend = false` as a premise (`hr0`, `spindel.layer2.top/SysReach`).
Assessment: **sound** as stated, but the clause is assumed of the engine (a `SysReach` premise), not
derived. It belongs to the engine contract that `SysReach`'s premises state (`formal/STATUS.md`). See
finding F9.

**L1-1. Prompt reclamation includes "in storage"** (`step-l1-total` in `spindel.proof.inv.base`;
`reach-l1`). §6 L1 lists "in storage (§3.2)" among the outcomes; no difference.

**L5-1. The third disjunct of the safety half** ("a parked task in the cone that is not blocked",
`l5-safety-total` in `spindel.proof.inv.members.step`).
Assessment: **sound**, consistent with the spec text (`docs/engine-spec.md` §6 L5).

**L5-2. L5's safety half is stated for unreleased worlds** (`l5-safety-total` takes
`(:released w) = false`; the model quantifies over every waiting computation, which after T21 includes
one whose current run was cancelled and is still in cleanup, I10-2). §6 L5 states "In a released world
L5 is vacuous"; the premise states that vacuity explicitly; no difference.

---

## §8 Layer 2 and the oracle bridge

**L2-1. One allocator per world vs. one per family.**
- The engine draws a family's ids from one allocator.
- Layer 2 keeps one `next-id` per cell.
- The oracle bridges the two with `skip-to` (iterated `bump`) before every item
  (`skip-to`; applied in `replay` before every item that records `:allocator-before`).
- `inv-bump` (`spindel.proof.top`) proves `inv (bump w)` from `inv w`, from the per-part lemmas of
  `spindel.skip`. `WorldReach` has the constructor `skip` (`bump w`) and `SysReach` the constructor
  `skip` (`spindel.layer2.sys/sys-skip`), which needs no premise: while a fork-local retirement is
  pending, the cell's creation snapshot `rworld` moves with the skip, so `rinv` still says that no
  item reached the world.

Assessment: **sound**.

**L2-1b. The ids one item takes form one contiguous block.**
- The model allocates the ids of one item from `next-id` upward: T17 (`arm`) takes the resource Z =
  fresh, its activation fresh + 1 and the wait edge fresh + 2 (`spindel.engine`, the T17 comment and
  `arm-pub-rows`, whose own-publication row names the edge as z + 2); T4 takes task, run and run scope
  at fresh, fresh + 1 and fresh + 2; a fork effect takes the child's resource, activation and wait
  edge, then the child world's id. The fourth id is the spec's requirement and the oracle's traced
  check (`fork-effect`, `body-fork-ids`); the layer-2 fork constructor takes the child index `m` as an
  independent argument, so it cannot be derived from `SysReach`; the other multi-id items do the same.
  Between items a world's `next-id` may jump (`bump`, L2-1): sibling worlds of the family draw from
  the same counter.
- The specification (§2, "Ids") requires this: an id is fresh (never allocated before in the family,
  so different from every id any world of the family holds, and never reused); an item that takes
  several ids takes them as one contiguous block, in the order its transition states; gaps between
  items are allowed (`skip`).
- The model relies on per-item contiguity beyond freshness. A task's completion consults its run scope
  at k + 2 (`spindel.ledger/task-srow`, used by `task-complete`, which decides immediate host-join
  delivery in `spindel.layer2.sys/join-new`; `task-complete-stable` assumes k + 2 < `next-id`), and
  T17's own-publication row names the wait edge as z + 2 (`arm-pub-rows`). The oracle reconstructs the
  same pairs (`ledger-obs`).
- The model compares ids by order in five places, each over the ids of one world: T11's tie-break by
  least edge id and the Z#59 cut of same-site siblings with a greater id (`earliest`, `site-before`,
  `suffix-edge`), the first armed waiter of a source (`oldest-waiter`, `min-id`), the innermost open
  explicit scope as the largest id (`cur-scope`), the stable run order of close failures
  (`report-failure`), and a join handle's task between the reserved root scope id and the target
  world's `next-id` (`join-ok`). Block allocation keeps the model's order: an item's block is above
  every id allocated before it in the family.
- A renaming of ids does not reconcile a non-contiguous engine allocation with the model ("ids are
  opaque" is not a valid reading). Within one T17 item a sibling could allocate between the item's
  draws, and the world can later hold that sibling-allocated id between its own ids: siblings A and B;
  A arms a timer (resource 10); B host-forks a child C (id 11); A takes activation 12 and edge 13; C is
  then transferred to A, which then holds C's id (the transfer's reservation token names it; the model
  adds C to A's kids). No order-preserving map of A's ids puts C between A's resource and activation,
  which are adjacent canonical ids. Likewise, for a task 20 whose run took 21, a sibling 22 and the run
  scope 23, the completion predicate would consult the absent scope 22.

The engine reserves multi-id items in one allocator update (`alloc-ids!`, a family
`AtomicLong.getAndAdd` on the JVM). Fixed-size items reserve directly. T6, T8 and T22 stage edges in
item order under the world gate before stamping them with the reserved ids. Contiguous reservations
address physical allocation. The model also requires agreement on the count, roles and assignment
order, and the other reachability premises (L2-2).
- *T6 counting.* A task's `await-all [d d]` on a delivered deferred `d`, at base 20: the model wires
  one member per distinct debtor and both slots share it (`await-wire` over `nat-distinct`): 20 and
  21, ending at 22. The runtime remembers the first slot even when its edge is consumed. A task
  awaiting a non-deferred signal takes the transient member id in both `await-one!` and `await-group!`
  without constructing an edge row. `allocation-task-signal.edn` strictly replays a single signal await
  and a group with the same signal twice, spending two ids per item and retaining no activation or
  edge.
- *T8 nested restoration order.* In `allocation-restore-valid.edn`, observing C
  takes ID 14. C's cached debtor D reads signal S. D→S takes 15 and C→D takes 16.
  The model visits D before it commits C's restoration and the next ID is 17.
- *T8 invalid parent after a valid debtor.* In `allocation-restore-stale.edn`,
  the observer takes 16. D's edge takes 17 before a later stale signal invalidates C.
  Rule R demotes D in the same item and consumes that edge. The counter ends at 18.
- *T8 retained restoration.* In `allocation-restore-pinned.edn`, a pin retains D
  and the edge D→S. A subsequent write to S dirties D. Its run count stays one
  because a pin alone does not demand a rerun. C's new branch skips D and returns 9.
- *T8 demotion and a later observation.* `allocation-restore-unread.edn` leaves a
  member of `await-any` unread. Its entire certificate is invalid, so other reads
  in it cause no restorations. `allocation-restore-repeated.edn` demotes a
  restored computation again and checks that its reads retain their effect-site
  order on its third observation.

The five JVM histories strictly replay 116 commits with the ordinary model. The ordered model
preserves a restored edge's effect site (`restored-edge-site`). The runtime interval witness tracks
two signals, demotes and re-observes the computation, then writes the second signal. Its second
interval is `[7 8]`. An isolated runtime variant restoring the edge at site zero produced `[nil 8]`.
Archived idle projections record only `(debtor, version)` and reconstruct the site as zero. The full
replays start before demotion, so they carry the actual site.

What the oracle checks. It compares exact ids where it reads them, so it checks contiguity only through
the fields and allocator cuts it reaches: `align` (recorded family logs: the item ends at the
projection's `next-id` from the allocator found), `allocator-trace` and `:allocator-before` (generated
programs: the family's previous commit ends where the next one starts), the `[:fork-host c]` and
`[:fork r c]` bump checks (in traced replay a host fork's child id is the pre-item counter and a body
fork's the counter + 3; archived replay checks them only as lower bounds;
`spindel.oracle-test/body-fork-pre-counter`), the `:next-id` of a refused await's snapshot,
`fork-effect`'s child ids from the fork commit's counter, and the `track` adapter's `fresh`. The
generated programs and the determinism gate run on the controlled executor
(`formal/test/spindel/oracle/generated/driver.cljc`, `scheduler`: one runnable per turn, a commit does
not yield inside it), where allocation is serialized; they cannot reach a sibling allocation inside an
item. The recorded samples are fixed logs. A scan of `formal/test/spindel/oracle/*.edn` (186 files with
commit entries) found 56 accepted `[:arm ...]` commits in 37 files, each with its activation at z + 1
naming the wait edge z + 2, and that edge naming the activation and the resource z. Of those 37 files,
31 (49 arms) were recorded with the engine's default executor (`host/executor`: a virtual thread per
task on the JVM), 2 (26a, 84; 2 arms) with an executor that queues its runnables for the generator to
drain by hand (`gen/samples-c1.clj`, `gen/sample-pending-ack.clj`), and 4 (88, 89, 90; 5 arms) by the
generated driver on the controlled executor (`gen/samples-savepoint-roots.clj`). Observed contiguous
triples do not certify that a family's execution was serialized, and a projection does not show ids
allocated and released within an item; archived replay even infers the pre-item counter from the
post-item one (`align`). What the samples support: the recorded fields agree with replay, and the
scanned arms show the stated triples. A recording exposes an allocation gap only when the gap changes a
checked field or an allocator cut. For example, an archived body fork with previous counter 20, child
24 and post-counter 25 passes the parent check (24 is at least the lower bound 23), whether a sibling
took 20 before the fork or 21 between its first two draws: the check reads neither the transient
carrier's id nor its resource and edge ids.

Assessment: **unclear**. The tested T6 signal and deferred cases and all five T8 histories agree on
their observed IDs and worlds. General correspondence, including parallel execution, still requires
matching transition counts, roles and assignment order and satisfying the reachability premises
(L2-2).

**L2-2. Fork and fork-effect premises** ("not released", fresh ids, `family-enumerated`) are
assumptions on the engine, not theorems (the constructor premises of `spindel.layer2.top/SysReach`).
`formal/STATUS.md` records them as assumptions about the engine, checked by the oracle.

**L2-3. A publication's pending state is its savepoint's resource** (`pub-pending`, `sys-resume`,
`sys-abandon`, `pubs-dispose` in `spindel.layer2.sys`; `SysReach`'s `dispose` in `spindel.layer2.top`).
The engine's publication holds a state (`:pending`, `:resumed`, `:abandoned`, `:consumed`) that leaves
`:pending` exactly when its savepoint resource is fired (S2) or cancelled (any T14 of the parked run:
S7, a closed scope, T21's wind-down), and a resume or abandon of a publication that is not pending is a
nil no-op (`resume!`, `abandon-act!`). The model keeps no state: a publication is pending while its
savepoint is armed in its cell's world (`pub-pending`, the engine's `sp-res`), and
`sys-resume`/`sys-abandon` change nothing otherwise. Abandon keeps the basis: an ended publication
still instantiates (S3; the engine's S8 of an `:abandoned` publication is S3 per instance, and
`instantiate` needs only the basis); S9 `dispose` abandons a pending one and then drops the basis
(`pubs-dispose`, the publication no longer live). `consume` of a pending publication (S8 proper) is not
a layer-2 operation of the model.
Oracle evidence: the generated fragment `:wind-down` calls S7 or S9 before the release (an instance of
the abandoned publication; a refused instantiation of the disposed one) and S2, S7 or S9 after it,
racing T21's commit or after it. Before each call the driver records the engine's publication state and
the world's log length; `pub-op-failure` (`spindel.oracle.generated`) requires `pub-pending` of the
replayed model world at that commit to equal the engine's `:pending`, so the guards of `sys-resume`,
`sys-abandon` and `dispose` act exactly when the engine does; the commits themselves (`[:cancel r]`)
replay strictly as T14. With `pub-pending` patched to true the check fails at once (seed 20261233,
program 1: an abandon after T21; `formal/dev/ablation/wind_down.clj`). The engine's refused
`[:cancel z]` (pending, but the savepoint no longer armed at the item) is not reached from the host
after T21: the item checks `:pending` first, and T21's cancel of the parked run has already ended the
publication, so an S7 after the release commits nothing.
Assessment: **sound** (matches the engine).

### Oracle comparison readings (not spec readings, but they decide what "no divergence" means)

**O-1.** `spindel.oracle/canon` reads a run scope that owns nothing as closed, in strict mode too. The
decision is the engine's lazy materialization of run scopes. Assessment: **sound**, but it hides
`:open` of unused run scopes.

**O-2.** Fork markers are not compared row by row (`spindel.oracle/row-tables` and the comment above
it). The sidecar counts are compared instead. Assessment: **sound** with that sidecar check. LOC2 and
`fk-ok` read the `forks` table, so they are checked only through the counts.

**O-3.** `diff` compares exactly `projected-fields` on both sides: a field one side lacks is a
difference, unless the engine side is a recorded sample older than the field (`*legacy-absent*`:
`comps :started`, `tasks :local`, `tasks :inputs`). The generated oracle binds `*legacy-absent*` to
`#{}`. Assessment: **sound**; `spindel.oracle-fields-test` pins it.

**O-4.** For an `await-finalization` item the oracle feeds resource rows from the *engine projection*
into the model's lexical step (`native-resources`, an argument of `replay` passed to `lexical-step` in
`spindel.oracle`). Assessment: **unclear**. This is engine data used as model input. It is outside
`world-step` anyway (lexical items are not `Item`s).

**O-5.** `align` picks the allocator before an item of a family log that records no
`:allocator-before` (logs recorded without the generated oracle's allocator trace): the largest value
in `[next-id − 8, next-id]` of the committed projection, at or above the model's, from which the model
accepts the item and ends at the projection's `next-id`. The siblings' allocations are not in such a
log, so some choice is needed; but it fits the model's allocator to the engine's, so a difference of up
to 8 allocated ids in one item is absorbed rather than reported. Generated runs record
`:allocator-before` from the family's actual commit order (`allocator-trace`, `generated.clj`), so
`align` is not used there. Assessment: **sound** for the legacy samples, and the reason new samples
should carry the allocator trace.

**O-6.** T12's `=` cutoff (§3.4) is the engine's recorded decision, not a comparison of value IDs. The
model item is `complete st tag val chg` with `chg` = the engine recorded `:changed`; the current
computation run keeps its version and settles unchanged iff `res-keep chg res old` (not `chg` and the
value Nats agree, `spindel.engine/res-keep`). Value IDs are identities (§11.4), so two distinct objects
can share one: the engine's cancelled and closed signals (IDs 1 and 2, the item's control field `ctl`),
and a JS NaN, which `=` does not equate with itself. `[:complete r tag v ctl ev]` adapts to `val` = the
model's cached value of r's computation when `ev = :equal`, else `ctl` when it is a control signal,
else `v`; `chg = (ev = :changed)`; `ev = :none` (task and stale runs) gives `chg = false`, which those
runs ignore. Unmarked items of older logs take `chg = false`. Outcomes are a table-format feature: a
marked item in a log read as `:legacy` is a format error. Assessment: **sound**; the engine's equality
is trusted (§11.4), and a wrong decision is visible only downstream (version, cache identity,
deliveries).

**O-7.** Tasks carry no version (§2), so the model's `deb-version` of a task is 0. The engine counts a
task's completion in its own `K.VERSION` (0, then 1), which the observe edge records at delivery.
`spindel.oracle/canon` reads a delivered observe edge on a task debtor as `seen = 0`.
Assessment: **sound**. Replay still compares whether delivery occurred (has-seen), at registration
(T8) or when the task settles (T12 or its cancellation). A task's version has no other reader.

---

## Findings referred to above

Open findings, most severe first. F5 and F6 need a spec or model decision; F7–F10 are small.

- **F5 (medium).** I7: no predicate states that an idle computation has no prefix candidates; incoming
  wait/observe edges on idle computations are open (I7-1, R3.2-6).
- **F6 (medium).** `ActRow.spawned` is the engine's `mine` payload, unchecked against the await's
  operands; the loser rule is shared by engine and model, so the oracle cannot test it against the
  spec (R-T6-1).
- **F7 (low).** `CompRow.tomb` is decision state with no invariant tying it to observable fields (S2-1).
- **F8 (low).** No theorem states `inv → inv-all ∧ lit-*`.
- **F9 (low).** LOC3 is assumed through `SysReach`'s `hr0` premises (I16-2); the LOC1 run half holds by
  definition (I16-1).
- **F10 (low).** Two more model-only outcomes: T6 refused on raise exhaustion (R-G2), a reactivation
  edge dropped (B7).
