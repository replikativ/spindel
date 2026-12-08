# Readings: where the model reads the spec non-literally

For reviewers of the formal model. Every entry is a place where the model (`formal/src/`) or the
oracle (`formal/test/spindel/oracle.clj`) states or implements something that differs from the wording
of `docs/engine-spec.md`. Paths are relative to the repository root; line numbers are those of branch
`formal/hardening` on 2026-12-01 and drift with edits (search for the quoted name). Written from a
statement review of every §6 item against the model's predicates and the headline theorems; the
findings that need a decision are collected in `formal/STATUS.md` (gaps) and in the hand-back of that
review. The entries marked "not re-verified" were taken from the documented readings without
re-deriving them from the spec text.

A *reading* is a place where the model states or implements something that differs from the spec's
wording: a narrower or broader predicate, an extra guard, a field the spec does not have, or a choice
where the spec is silent. Each entry gives the spec clause, the model's reading with `file:line`, the
decision or justification the code cites, and an assessment:

- **sound**: the reading follows from other spec text, or it only fixes a representation, and the
  oracle compares its consequences;
- **needs sign-off**: the model and the spec wording disagree in substance, so either the spec text
  or the model has to change, and that is the user's decision;
- **unclear**: not settled from the code; the entry says what is missing;
- **spec aligned**: the spec wording was changed to the intended behaviour the model already had
  (branch `docs/spec-wording-formal`, 2026-12-01); the entry quotes the new wording.

Where an entry says "documented", the reading is listed in a docstring and the code was checked
against the docstring. Engine.clj's B1–B24 were not all re-derived from the spec text; those are marked "not re-verified".

---

## §0 G5 (proof gate)

**G5-1. "Safety (I1–I13, L1, L4 and the safety half of L5) is a proof gate".**
Spec: `docs/engine-spec.md` §0. §11 item 2 says "Covered by `inv`: I1, I3, I4, I5, I8, I9 …, I10,
I11a, I12 …, I14" (`docs/engine-spec.md` §11).
Model: `inv w := chain w && i5-seen w && inv-i9 w && inv-i10-slice w && i3 w`
(`formal/src/spindel/top.clj:15-15`). The I-by-I comparison is summarized in `formal/STATUS.md`. In short:
- I2, I6, I7 and I13 are partial or are guard lemmas;
- I11b is a census gate;
- I8 holds under a model-only guard;
- I4's first half is not a conjunct of `inv`, but `reach-i4` proves it for every reachable world;
- `WorldReach` excludes the lexical cleanup items (T27 is an `Item` since 2026-12-01).

Assessment: **spec aligned**. G5 now states what the gate proves, per `formal/STATUS.md`: what is
proved for every world reachable by `Item`s (I4's first half and L1 through `reach-i4`/`reach-l1`, for
layer-1 worlds only, since `sysinv` carries only `inv`), I8 under the `cur-closed` guard, the partial
items (I1 as the model states it, I2, I6, I7, I11a's lexical and world-close parts, I12's
budget, I15, I16), I11b as a census gate, and what lies outside the inductions (T23–T26; T27 is an `Item`
and the allocator skips are reachability steps since formal/kind2-proofs). §11 item 2 says the same.

---

## §2 State: model-only fields

**S2-1. `CompRow.tomb`** (`formal/src/spindel/state.clj:121-135`, the field at :128).
The spec has no such field. §3.2 says only that a cleanup entry retains "its body entity as a
tombstone when the entity has no other reason" (`docs/engine-spec.md` §3.2).
- Model: a Boolean set by Rule R's demotion of a computation that has neither a result nor a handle
  (`comp-tomb-row`, `formal/src/spindel/rule.clj:181-185`; `comp-demote-row`, :191-196).
- It is read by three decisions:
  - normalization does not demote a tombstone again (`comp-normalized`, `formal/src/spindel/rule.clj:613`);
  - the normalization measure (`comp-active`, :630);
  - `handle-new` refuses a tombstone (`t-handle-new`, `formal/proof/spindel/proof/engine.clj:899-900`).
- It is not projected (`world->proj`, `formal/test/spindel/oracle.clj:97-113` has no `:tomb`).

Decision cited: "C1 Q6" (`formal/src/spindel/rule.clj:36-39`, `formal/proof/spindel/proof/inv/tomb.clj:1-13`).
Assessment:
- The representation is **sound** if `tomb` always equals the observable condition that the oracle's
  re-sync uses: not idle, no result, `handles = 0`, `C.run` set and `C.run` in `cleanup`
  (`formal/test/spindel/oracle.clj:245-247`). No theorem states that.
- The `handle-new` refusal **needs sign-off**. No spec text that refuses a new handle on a
  tombstone. Z#29 ([design history](../../docs/engine-design-history.md#history-and-tags)) only says when a new handle adds 1.

See finding F7.

**S2-2. `ActRow.spawned`** (`formal/src/spindel/state.clj:146-148`).
The spec has no such field. The `mine` payload of the `await` item is stored in the activation
(`await-pre`, `formal/proof/spindel/proof/engine.clj:755-757`) and read only by the loser cancel
(`loser-runs`, `formal/src/spindel/engine.clj:1139-1140`). See R-T6-1.

**S2-3. `Valid.stamp` and `Valid.crank`** (`formal/src/spindel/state.clj:99-100`).
These are model-only witness fields for I14.
- Written only when a validity entry is recorded (`formal/src/spindel/rule.clj:536-548`), and as 0 by
  T27 as the allocator `next-id` (the sentinel `Valid 0 0 n 0`, `comp-invalidate-row`, `formal/src/spindel/step.clj`).
- Read only by the I14 predicates (`formal/src/spindel/inv/i14.clj:62-89`, formal/proof/spindel/proof/inv/i14.clj:726, formal/proof/spindel/proof/inv/i14.clj:1323-1360).
- Transitions read only `:debtor` and `:version` (`valid-loop`, `formal/src/spindel/engine.clj:243-256`;
  `valid-edge`/`react-ok`, :316-318).
- Projection: `[debtor version]` only (`formal/test/spindel/oracle.clj:104-106`).

Assessment: **sound**. This is pure ghost state.

**S2-4. Results are opaque Nats and `::cancelled` is the reserved Nat 1** (`formal/src/spindel/rule.clj:155-158`).
Assessment: **sound**. It is a representation choice, the engine interns the same way, and the oracle
compares results.

---

## §3 Retention

### §3.1 Roots

**R3.1-1. The root scope is a root even after release.**
Spec: root 1 is "the world root scope while the world is not released" (`docs/engine-spec.md` §3.1).
Model: every root-kind scope is a root (`roots`, `formal/src/spindel/retain.clj:211-217`). The docstring
says "Z#56: also after release-world, the root scope is never removed; T21 revokes the host's roots
below" (`formal/src/spindel/retain.clj:39-40`).
Assessment: **spec aligned**. §3.1 root 1 now reads "the world root scope, also after the world is
released: it is never removed (Z#56), and T21 revokes the host's roots instead", matching I11a's
administrative allowance.

**R3.1-2. Host-wait edges are roots through `is-observe = host-cred`.**
Model: `formal/src/spindel/retain.clj:201-202`; `host-cred` includes a wait edge with creditor 0
(`formal/src/spindel/state.clj:212-213`). This matches root 7 (`docs/engine-spec.md` §3.1).
Assessment: **sound**. Note that `host-cred` also exempts these edges from "creditor is an activation"
in `well-formed` (`formal/src/spindel/edits.clj:108-110`). That is the source of reading I5-1.

**R3.1-3. Roots 5 and 6 key on the savepoint resource (branch `formal/savepoint-roots`).**
Spec: root 5 "the pending activation" and root 6 "a publication with handles whose savepoint edge is armed"
(`docs/engine-spec.md` §3.1); §3.2 "the savepoint edge's debtor is the parked run's body entity".
Model: T17 with kind `rk-savepoint` records one of the world's own publications in `World.pubs`, keyed by the
resource id (`arm-pub`, `formal/src/spindel/engine.clj`). `armed-pub` (root 6) holds while that resource is an
armed savepoint; root 5 is `pending-act`, the instance's pending savepoint resource. An armed savepoint resource
retains its owner run (`res-contrib`, `formal/src/spindel/retain.clj`), and the run retains its entity while it
is alive (`run-contrib`). So both roots reach exactly the entity the engine holds (`savepoint-held?`: its alive
run owns an armed `:savepoint` resource in `W-ARMED` or named by `W-PENDING-ACT`), the same set verify's
`savepoint-roots` computes. Only a task run arms a savepoint (T17's `arm-allowed`, §8.2 S1 "Where"; the engine's
`savepoint-effect!` refuses a computation body), so the owner run `res-contrib` retains is a task's, as in
`savepoint-held?`. T17 inserts the row with handles 0; the host's handle count on it (`new-pub-handle`) is
bookkeeping no retention reads: roots key on the armed resource, own publications are no §3.4 admission and are
outside `all-ids` (publications are host data, §8.2). T21 abandons the pending activation
(root 5) with the host's roots and keeps the own publication rows (the spec's T21 row revokes observe callbacks,
pins and `pending-activation`; the engine's `release-world*` keeps `W-ARMED`), but since spindel#405 its wind-down
cancels every run, the parked run of a pending publication included: its savepoint resource goes to cancelling,
so `armed-pub` is false and root 6 is empty after T21 (`release-world-raw`, `formal/src/spindel/engine.clj`;
samples 88 and 90, regenerated against engine-v2 e98a3a1d, replay it strictly; before #405 the engine kept the
parked run and its savepoint armed, decided 2026-12-01). GK (`host-roots-revoked-pending-rest`) states, once
released, no pending activation, no pin and no host-creditor edge; GK's savepoint clause (`savepoints-revoked`,
`formal/src/spindel/completion/quiet.clj` Part C, a conjunct of `quiet-world-inv`) states, once released, that no
resource is an armed savepoint, so root 6 is empty. Its T21 case: the wind-down leaves no run alive
(`t21-no-alive-run`), and an armed savepoint's owner run exists (I1's R1) and is alive (the step invariant
`savepoint-owner-alive`, `formal/src/spindel/completion/savepoint_owner.clj`: every run row with the owner's id is
alive, no computation's run and lists the resource), so none is left (`t21-no-held-savepoint`); after T21 no step
arms one (T17's `arm-allowed`) and a resource edit only cancels, fires or deletes.
A derived world (fork, fork effect, instance) starts with `Item.inherit z` (`t-inherit`): its own publications
start empty (§8.1; the parent's savepoints are dormant there, root 6 stays with the parent) and its pending
activation is z (the instance's savepoint resource, 0 for a fork); Rule R follows at once, as after every item.
The engine runs that pass at the child's first gate entry, before its first item (§8.1 F6, spindel#396).
Checked by strict replay against engine-v2 9a2cd9b8: the oracle's savepoint fragments (`:savepoint-cycle`,
`:savepoint-cycle-fork`, `:savepoint-cycle-instance`, now in its default pool) and the three fidelity fixtures
(a fork whose first item observes C; an instance's demotion epoch; a release with a pending publication), recorded
as samples 88-90 with T21 meeting a pending publication. Both projections carry root 6 (`:armed-pubs`: the own
publications whose savepoint is armed, the engine's `W-ARMED`) and root 5 (`:pending-activation`, while it names an
armed savepoint), so the oracle compares the roots themselves. Roots 5 and 6 are closed. Sample 91's root replays
strictly since #405 (both detach K, §3.3 step 2; the pin of that known gap is a strict-replay assertion now).
T28 (`[:retire-local]`, Z#77, §8.1 F6): the engine retires a derived world's fork-local runs first and then collects
what only the parent's publication held, in one commit. The model follows that order (decided 2026-12-02, branch
`formal/sample-91`): when the base holds runs of fork-local tasks (`has-local`), `derive-world`
(`formal/src/spindel/layer2/sys.clj`) leaves it unchanged, and the cell's first entry `sys-retire` (`retire-cell`,
`retire-world`) applies `[:retire-local]` and then `inherit z` (z is the cell's pending activation: 0 for a fork,
the savepoint's resource for an instance, which is still unborn then: activation waits for `rpend` to clear).
Every other derived world starts with `inherit` at once, as before. The order matters when what only the parent's
publication held waits on a fork-local task (sample 91: the engine delivers `::forked` to the collected
computation's parked run before collecting it, so its validity is its dep edges, #{}; collecting first gave the
sentinel). The oracle replays the derived world's first commit as the two model items (`replay`'s `:first-items`,
`first-commit-items`, `derive-world` in `formal/test/spindel/oracle.clj`; a mismatch at the first gate entry is a
divergence, `t28-flag`, and a derived world never entered has an empty log). Sample 91's child and the fork-local
samples 51-60 (regenerated against engine-v2 c6cf776d) replay strictly; 51-60 do not separate the two orders (none parks a
computation that only the parent's roots hold on a fork-local task; review of spindel#407), so the discriminating
checks are sample 91 and the generator fragment `:savepoint-cycle-local` (default and savepoint
pools: sample 91's shape under random schedules, through a host fork or an instance released unborn or activated),
which diverges at the derived world's `[:retire-local]` commit when the oracle collects at derivation (seed
20261214, program 2).
Assessment: **sound**, matches the engine and verify.

**R3.1-4 (guard). T17 refuses a savepoint arm in a released world, and in a computation run** (`arm-allowed`,
`formal/src/spindel/engine.clj`). The second is §8.2 S1 "Where": the engine's `savepoint-effect!` refuses a
computation body before any state change (`impl/engine.cljc`, "savepoint in a computation body is not supported"), so
a model refusal is its counterpart. Spec §8.2 S1: "Not after T21 (2026-12-01): no savepoint is armed in a released
world". The engine refuses it: `savepoint-effect!` fails with `::released` in a released world and changes nothing
(spindel#402, `fix/release-settles-waiters` dda08554; engine test
`savepoint_test/no-savepoint-is-armed-in-a-released-world`). Before #402 the arm was reachable: T21's root-scope
cascade did not reach a task owned by a computation's run scope (parent nil), whose run could stay alive after
T21 and arm. Since #405 T21's wind-down cancels every run, so no normal run (T17 needs one, `run-normal`) survives
T21 and a released world spawns none (spawns and creations are refused once released, `create-in-scope-refused`):
the released half of the guard is unreachable after T21 in the model as in the engine. The guard stays as the
spec's rule. GK's savepoint clause uses it at T17 (`gks-arm-guard`) instead of carrying "no normal run" past T21;
the computation half gives `savepoint-owner-alive` its "no computation's run" at the arm (`sv-arm-task`).
Assessment: **sound** (faithful guard: the engine refuses the arm, spec §8.2 S1, #402; approved 2026-12-01).
The engine test above is the evidence: the refusal throws in the body before any commit, so the engine's log has
no `[:arm …]` entry to replay, and an oracle sample of that test could not exercise `arm-allowed`.

**R3.1-5. A `with-scope`'s close after T21 finds its scope gone** (`close-absent`, `t-close-scope`,
`formal/src/spindel/engine.clj`). T21's wind-down (spindel#405) closes every open explicit scope outside the kept
region (the run scopes of runs that are done or in a `finally`, and the explicit scopes below them) and removes
it once its subtree is empty. A run that was parked inside such a `with-scope` unwinds after T21 and reaches the
end of the block: the engine's `close-scope-fx!` accepts the `[:close-scope s]` and changes nothing. The model
accepts `t-close-scope` on an absent scope row as a no-op (`close-absent`) and refuses it only on an existing scope
that is not explicit, as before. Spec T16 removes a scope row once its subtree is empty and says nothing of a
later close; the engine's acceptance is the counterpart. Found by the generated fragment `:wind-down` (seed
20261221, program 0, before the change).
Assessment: **sound** (matches the engine; approved 2026-12-02).

**R3.1-6. T21's wind-down rules and what discriminates them** (`wind-kept`, `kept-scopes`, `wind-close`,
`done-res-cancel`, `formal/src/spindel/engine.clj`). The kept region is the run scopes of runs that are done or in a
`finally` (the engine's R-ACT done or R-INFIN > 0), read once from the world T21 starts from (the engine's
snapshot before anything closes), and `done-res-cancel` cancels the resources of a completed (done, mode normal)
run, as the engine's `cancel!` of a completed run does. Evidence beyond the proofs, by ablation (the rule patched in
the compiled model, then the generated fragment `:wind-down` alone; `formal/dev/ablation/wind_down.clj`):
- *kept read live during a close's descent* (every run the close cancels is done when the descent reaches its run
  scope, so every run scope is kept): diverges at the first program's `[:release-world]` commit (seed 20261233,
  program 0: a closed task's run scope and the explicit scope below it stay open in the ablation). This is the
  engine's reason for the snapshot.
- *the `done` half of `wind-kept` dropped* (kept = in a `finally` only): diverges at seed 20261233, program 3, once
  the fragment cancels a task with a `finally` clause just before the release, so that T21 finds its run done and
  in cleanup but not yet in the clause (`:finally-task`); the engine keeps its run scope and the explicit scope in
  it open, the ablation closes them.
- *kept re-read between the closes, the closes cancelling inline* (the engine's order): equivalent in the model, and
  not discriminated (seed 20261233, 96 programs pass). A close cancels only runs of tasks owned in the closed
  subtree, whose run scopes lie in that subtree and close with it; a computation's run is not cancelled by a
  close; so no later scope in the list lies below a run an earlier close made done. The model folds every close before the one cancel cascade.
- *`done-res-cancel`*: not reached by the generator and, as far as we know, not reachable in the model. It needs a
  run that completes while it owns an armed resource. Every resource is armed by T17 together with a park on it
  (`arm-park`), the run wakes when that resource fires or is cancelled (a group await's losers are tasks,
  `then-cancel-losers`), and a savepoint is refused in a computation body; T12's stale-computation branch skips
  `cancel-res` but its run owns no armed resource for the same reason. The rule stays as the engine's (an
  unfinished await-op of a completed run, C1, which the model's resources do not have); its proofs carry it.
Assessment: **sound** (the two discriminated rules diverge when ablated; the other two are argued above).

### §3.2 Retention edges

**R3.2-1 to R3.2-5** (`formal/src/spindel/retain.clj:25-36`, documented):
1. `C.run` is the latest run, and needs-run is defined from `done-epoch`, `epoch` and `C.run` (Z#1).
2. A scope retains the *task* while it runs, not the run directly.
3. A run keeps no reason for its creations (Z#2).
4. Savepoint edges are retained explicitly and as members.
5. 0 means "none".

Assessment: **sound**. They are representation choices consistent with `docs/engine-spec.md` §3.2.

**R3.2-6. Prefix candidates are not retention edges.**
§3.2 lists "its `basis` (including candidates until release)" (`docs/engine-spec.md` §3.2), and I2 says
"Prefix candidate status adds no retention reference" (`docs/engine-spec.md` §6 I2). Model:
`retain-succ` has no contribution from `prefix-creations` or `prefix-reads`
(`formal/src/spindel/retain.clj:189-196`), and the field comment says that candidates "identify
existing basis entries and dep edges. Rule R already retains both" (`formal/src/spindel/state.clj:131`).
Assessment: **sound**, under the stated premise that every candidate is an existing basis entry or dep
edge. No invariant states that premise. See finding F5.

### §3.3 Rule R

These readings are documented in `formal/src/spindel/rule.clj:72-110`.

**R3.3-1** (rule.clj reading 1, :73-74). "Work owned by S" means the non-done runs of tasks owned in
S's subtree. Computations owned there are not cancelled.
Assessment: **sound** with §3.2 ("its owner scope does not keep it", `docs/engine-spec.md` §3.2).
It is the basis of reading I8-1 (spec aligned).

**R3.3-2** (readings 2, 3 and 6, :75-77 and :84-86). These cover T14's children (the whole subtree),
T16 closing run scopes, and the definition of "subtree empty".
Assessment: **sound**. Not re-verified clause by clause against T16 (`docs/engine-spec.md` §5.1 T16).

**R3.3-3** (reading 4, :78-81). A cancelled task without a result gets `err ::cancelled` and becomes
final (Z#39).
Assessment: **sound** ([design history](../../docs/engine-design-history.md#history-and-tags)).

**R3.3-4** (reading 5, :82-83). "The head finalizer's cleanup slice is not represented: `slice` is
unchanged by cancel".
Assessment: **sound** for the ordinary items. The cleanup slice is modelled separately by
`finalize R` (B18).

**R3.3-5** (reading 7, :87-89). Validity of an edge that never consumed a version is `(0, 0)`. Debtor
0 never exists, so validation fails.
Assessment: **sound** (Z#24, `docs/engine-spec.md` §3.3).

**R3.3-6. A third demotion outcome: the tombstone.**
Spec §3.3 step 1.3: idle if it has a result or `handles > 0`, "otherwise it is removed"
(`docs/engine-spec.md` §3.3). Model: idle, *or a tombstone when it is the body entity of a cleanup
entry*, or removed (`formal/src/spindel/rule.clj:36-39`, :181-196). §3.3's proof-shape sentence says
"no non-done run or non-idle computation outside `live`" (`docs/engine-spec.md` §3.3). The model
exempts tombstones (`normalized`, `formal/src/spindel/rule.clj:613-617`).
Assessment: **spec aligned**. §3.2 defines the tombstone once (kept until its computation's last
unretired run retires; idle if the demotion found a result or handles, otherwise not idle with no edges
and no validity), §3.3 step 1.3 demotes only computations that are not tombstones and names the
tombstone outcome, the termination measure counts non-idle computations that are not tombstones
(`comp-active`), the proof shape exempts them (`comp-normalized`), and §3.4 keeps an idle tombstone
with `handles = 0` (`run-stored`).

**R3.3-7** (readings 8, 13 and 14, :90-91 and :101-105). Detach is state-based and runs before the loop
and in every round. Detach also applies to computations (Z#23). Rule R repeats rounds until there are
no orphans (Z#25).
Assessment: **sound** (`docs/engine-spec.md` §3.3).

**R3.3-8** (reading 16, :106-110). Closing a source wakes its member edges and wait edges, and then T10
runs. Tracks (non-member dep edges) are not invalidated by a close.
Assessment: **sound** per Z#53 ([design history](../../docs/engine-design-history.md#history-and-tags)). Not re-verified for the "tracks"
clause.

### §3.4 Admissions

**R3.4-1. Admission policy: keep while `handles > 0`; never drop by policy.**
Model: `formal/src/spindel/retain.clj:59-63` and :285-299. Spec: an idle computation "may be dropped at
any time" and "must be dropped when `handles = 0`" (`docs/engine-spec.md` §3.4).
Assessment: **sound**. The model picks one admissible policy. The oracle forces the engine to use the
same one. That is a property of the oracle, not of the spec.

**R3.4-2. Field trimming is not modelled** (`formal/src/spindel/retain.clj:62-63`).
Assessment: **sound**. It does not affect retention.

### Storage and cleanup entries

**R3-S1. Storage = finalizer refs of live runs, closed upward under the current parent chain**
(`formal/src/spindel/retain.clj:50-51`, :281-282).
Assessment: **sound** (`docs/engine-spec.md` §3.2, Z#38/Z#52).

**R3-S2. `CleanupRow.rows` is model state that feeds the filter, and the oracle compares only the
cleanup keys.**
- `cleanup-rows` reads the recorded `rows` lists (`formal/src/spindel/retain.clj:53-57`, :260-263).
- `canon` keeps only the cleanup keys (`formal/test/spindel/oracle.clj:417`).

Assessment: **sound** as a representation, provided the recorded rows equal what the spec says an
entry retains (`docs/engine-spec.md` §3.2). The oracle checks this only through the
consequences, namely which rows survive the filter. The recorded rows are a snapshot (`cleanup-rows-of` at T12/T14);
`cleanup-base` reads them through `held-rows` (R3-S3).

**R3-S3. A done task with no run is not among the rows a cleanup entry retains** (`held-rows`,
`formal/src/spindel/retain.clj`; decided 2026-12-02, branch `formal/sample-91`).
Spec: `cleanup[R]` retains "the rows it owns that have no other reason" (§3.2 cleanup table), and "a done task
leaves its owner scope when its run retires, not when it finishes" (Z#56). Model before: the entry's rows are a
snapshot of the run scope's subtree and the tasks and sources owned there, so a task whose run retired kept being
retained by every entry that stored it (sample 91's root at T21, sample 92: the engine drops T's row, the model kept
it and, through it, K's run scope open). Now `cleanup-base` keeps a stored id only while it names a scope, a source,
or a task that has no result or still has its run (`stored-held`, read from the tables at every Rule R pass, as the
ancestor chain is; the tombstone notion of rule.clj's `task-held-in` and ledger's `task-held`). An id with no row
adds nothing either way, so the filter does not change what it reads: `held-rows-filter`, and with it
`cleanup-filter` and `keep-filter`, keep their statements.
The other shape, T13 removing the task from every entry's rows (`cleanup-drop` at each retirement), was not taken:
(1) it covers only a task stored before its run retires; a done task kept by its handle and stored when a later
entry is created would need a second filter at the snapshot; (2) it adds a cleanup edit to `retire-run`, so every
per-invariant lemma of `t13-retire-with-subtree`/`clear-comp-run` and the generated tree's sites would need a case
for it, while the stored rows are read only by Rule R's keep set (and I11a's obligations through it). The filter
changes two proofs (`cleanup-in-filter`, `crows-in-ok`) and no transition.
Assessment: **sound** (matches the engine on samples 91 and 92; K's owner, the remaining difference there, is an
engine bug fixed in spindel#405).

---

## §4/§5 Transitions

### engine.clj readings B1–B24

These are documented in `formal/src/spindel/engine.clj:75-192`. 

| # | Where | Reading (short) | Assessment |
|---|---|---|---|
| B1 | :76-80 | Demand inside the transition only revalidates. T5 and T11 are separate items. | sound (§5.1's "first slice is the next step"); not re-verified |
| B2 | :81-83 | T5 on an invalid idle computation steps its epoch. | not re-verified |
| B3 | :84-86 | T3 adoption keeps handles. An absent id must be `next-id`. | sound (Z#29) |
| B4 | :87-88 | Eligibility uses the least fixpoint `blocked-set`. | sound ("spec answer: the engine uses it") |
| B5 | :89-92 | Settle fires per Z#30. Demotion and removal do not settle. | not re-verified |
| B6 | :93-94 | T6 parks unless the fast path resumed. | sound |
| B7 | :95-100 | I12 by height adjustment. A reactivation edge whose raise fails is dropped (`react-add`). | **needs sign-off** for the drop branch: the spec has no "drop the reactivation edge" outcome. The docstring calls it "not expected". No theorem says it never happens. |
| B8 | :101-108 | T6 debtor kinds and fast-ready cases. Mailbox or semaphore members are refused (Z#54). | sound |
| B9 | :109-112 | `any`/`all` losers: the tasks of `mine` owned by the run's *scope* (`R.scope`) that still run and have no other out-edge. | **needs sign-off**, see R-T6-1 |
| B10 | :113-116 | T22 host-wait consumption. | sound (Z#27, Z#53) |
| B11 | :117-122 | T12 releases the adoption basis. | not re-verified |
| B12 | :123-124 | Scheduling choice. | sound |
| B13 | :125-126 | Computations are never final (Z#32). | sound |
| B14 | :127-131 | Re-spawn by `fresh` naming a basis task. Inputs are compared as lists. | sound (§5.2) |
| B15 | :132-135 | "Current scope" of a task run is the largest *open* explicit scope reachable from `R.scope` through open explicit children (`cur-scope`, `formal/proof/spindel/proof/engine.clj:243-246`). | **unclear**, see R-T4-2 |
| B16 | formal/src/spindel/engine.clj:136-138 | `deliver` only on an open, undelivered deferred. | sound (Z#36) |
| B17 | formal/src/spindel/engine.clj:139-146 | post/release/take waiter choice: smallest id, current parked run. | not re-verified |
| B18 | formal/src/spindel/engine.clj:147-163 | Finally regions, the cleanup slice, and Z#40/Z#43/Z#44. | sound; Z#44 is documented ("the model has no per-run attribution state") |
| B19 | formal/src/spindel/engine.clj:164-165 | Host cancel needs a run that is not done and holds no slice (Z#37). | sound |
| B20 | formal/src/spindel/engine.clj:166-171 | `open-scope` is a child of the run's current scope with no effect-index step. Detach re-parents (Z#41) and is refused into its own subtree (Z#69). | sound |
| B21 | formal/src/spindel/engine.clj:172-176 | `release-world` sets every handle count to 0 instead of removing the rows of released handles. | **needs sign-off**: the docstring itself says "spec: released handles' rows are removed; the engine keeps handle counts" |
| B22 | formal/src/spindel/engine.clj:177-180 | T1 in a body adopts a source of the basis by creation key (Z#82). | sound |
| B23 | formal/src/spindel/engine.clj:181-184 | Every demand on an idle computation clears `idle` in the demanding transition (Z#33/Z#34). | sound |
| B24 | formal/src/spindel/engine.clj:185-192 | `arm` is one item (Z#55). T15 is accepted any time after T14. | sound |

### Model-only guards (refusals the spec does not state)

**R-G1. `cur-closed`: spawn (T4) and `create-source` (T1) from a task run whose current scope is
closed are refused.**
- Definition: `formal/src/spindel/engine.clj:1500-1507`.
- Used at `formal/proof/spindel/proof/engine.clj:1835` (`create-source`) and :1850 (`spawn`).
- Spec T1 and T4 (`docs/engine-spec.md` §5.1, T1 and T4 rows) have no such refusal.
- Decision: "a reachable-equivalent guard … that keeps I8's proof local" (`formal/src/spindel/engine.clj:1500-1503`).
- The obligation that the guard never fires is P10, which is open (`formal/STATUS.md` P10 row;
  `docs/engine-spec.md` §11).
- The engine has no such check: it creates the row under `current-scope!` unconditionally
  (`src/org/replikativ/spindel/impl/engine.cljc:4021-4023` for sources, :1703-1705 for spawn).

Assessment: **needs sign-off until P10 is proved**. If the guard ever fired on an engine trace, the
oracle would report an acceptance divergence (`replay`'s `(not= accepted m-acc)`), because the
engine accepts. See finding F3 for the tripwire, which does not run where the docstrings say it does.

**R-G2. T6 is refused when the I12 rank raise exhausts its budget.**
`formal/STATUS.md` I12 row ("T6 can also refuse on rank-raise exhaustion"). Spec I12 (`docs/engine-spec.md` §6 I12)
names only the `::cycle` refusal.
Assessment: **needs sign-off**, for the same reason as R-G1. Proving that the budget suffices is open
(the spec says so). The oracle detects a firing as an acceptance divergence.

The precheck also follows a saved dependency. Suppose B previously read A,
then B lost its observer. If a new run of A now awaits B, the path B → A
would close a cycle. Both the runtime and `await-cycle` inspect B's saved
reads before modifying either computation. The 19-commit JVM history checks
the refusal and its unchanged allocator, effect index and cursor. Sample 44
covers a cycle over live edges.
[Idle-cycle history](../test/spindel/oracle/idle-cycle.edn)

**R-G3. `complete` with result tag `none` is refused** (`complete-refused`,
`formal/proof/spindel/proof/engine.clj:1441-1442`).
Assessment: **sound**. Z#50 says a result is `ok` or `err`, never none ([design history](../../docs/engine-design-history.md#history-and-tags)),
so the item is malformed.

**R-G4. `handle-new` on a tombstone is refused** (`formal/proof/spindel/proof/engine.clj:900`).
See S2-1. Assessment: **needs sign-off**.

### Other transition readings

**R-T6-1. "Loser tasks created by R for this await" (T6, `docs/engine-spec.md` §5.1 T6; Z#61 in the [design history](../../docs/engine-design-history.md#history-and-tags)).**
- Model: the losers are the tasks in the item's `mine` list (stored as `spawned`) that are owned by
  `R.scope`, whose run is alive, and on which no edge exists (`loser-task`,
  `formal/proof/spindel/proof/engine.clj:953-955`; B9, formal/src/spindel/engine.clj:109-112).
- Engine: member debtors that are tasks owned by the run scope, with exactly one out-edge and a run
  (`cancel-losers!`, `src/org/replikativ/spindel/core.cljc:2335-2346`).
- The oracle's re-sync reconstructs `spawned` the same way (`formal/test/spindel/oracle.clj:211-213`,
  :121-129).
- "Created for this await" is therefore read as "an operand owned by R's run scope and awaited only
  here". `mine` is not checked against the await's operands (`await-ok`,
  `formal/src/spindel/engine.clj:975-979`).
- A task spawned inside an explicit scope that R opened is owned by that scope, not by `R.scope`
  (B15), so it is never a loser.

Assessment: **needs sign-off**. The engine and the model agree with each other, so the oracle cannot
show a deviation from the spec sentence.

**R-T4-1. The run scope of a task owned by a computation has parent 0.**
- Spec T4: "run scope with parent `K.owner`" (`docs/engine-spec.md` §5.1 T4).
- Model: `task-scope-parent w owner = if (scope-has w owner) owner 0`
  (`formal/src/spindel/engine.clj:427`), used by `spawn-rows` (:430-431).

Assessment: **sound** as a representation, since a computation id names no scope. The spec sentence
and I1 (`docs/engine-spec.md` §6 I1) do not cover this case. See I1-1.

**R-T4-2. "Current scope" (B15).**
- Model: the largest id among `R.scope` and the open explicit scopes reachable from it through open
  explicit children (`formal/proof/spindel/proof/engine.clj:243-246`).
- Engine: the top of the run's own scope stack (`R-SCOPES`), else the run scope
  (`src/org/replikativ/spindel/impl/engine.cljc:1317-1323`).
- Spec: "Owner is the current scope" (`docs/engine-spec.md` §5.1 T1).

Assessment: **unclear**. The two agree when every open explicit child of a run's scope chain was opened
by that run and ids grow with nesting. That this holds in every reachable world is not established.
The oracle compares owners, so a disagreement would show as a divergence. Fuel sufficiency of
`cur-scope` is also listed as open (`docs/engine-spec.md` §11).

**R-T9-1. Savepoint edges do nothing when they fire in layer 1.**
`fire-savepoint-todo w e = w` (`formal/src/spindel/step.clj:506-507`, used at :518; docstring :172-173,
"TODO").
Assessment: **sound, dead branch**. No layer-1 transition creates an edge of kind `ek-savepoint`
(the constant is used only by `fire-savepoint-todo`'s dispatch and `sp-edge-of`): layer 1 represents
a savepoint as a resource of its own kind with a wait edge (`rk-savepoint`, `formal/src/spindel/state.clj`).
The TODO should say so. Roots 5 and 6 key on the savepoint resource
instead (R3.1-3).

**R-T2-1. Deltas are not modelled (A#1). Rerun sources are implicit, not created by T1**
(`formal/src/spindel/step.clj:137-141`).
Assessment: **sound** (documented representation choices).

**R-T27-1. `rerun!` in a released and in a sealed world (resolved).**
- Model (before the alignment): the `Item` `rerun` was neither a host item nor a seal item
  (`host-item`, `formal/src/spindel/engine.clj`; `seal-item`, `formal/src/spindel/layer2/sys.clj`).
- Spec: T27 is a host write to `C`'s rerun source (`docs/engine-spec.md` §5.1 T27, §4.1). A released world
  refuses host writes (Z#56, Z#68: only cleanup effects and resource completions are still admitted), and a
  sealed world refuses host source changes outside a slice (C2, §9, Z#74).
- Engine (before #401): `rerun!` checked neither, and the model copied it to keep the oracle in lockstep.

Assessment: **engine and model aligned** (engine #401, `fix/rerun-refusals`). `rerun!` now refuses as
`write!` does: at the call in a sealed world (`admit-change!`) and in a released one (ingress admission,
in-gate host callers included, a run's own slice exempt, Z#40), and in its item, with `{:accepted false}` and
nothing committed, when the seal or release landed while it was queued; an unbound handle that is not a
computation is refused in its item. The model has the same refusal shape: `host-item (rerun c)` and
`seal-item (rerun c)` are true, and `t27-rerun` refuses an id that is no computation, the world
unchanged. Sample 87 replays a rerun queued before a release and refused in its item.

---

### §4.3 router readings (PR 10(b))

**R-RT-1. A router is retained through roots, not through `retain-succ` edges.**
- Design (pr10b §8): "router edges in `retain-succ`".
- Model: a router row R has no node in the id space (`all-ids`), so nothing can point at it. A kept R
  (running, or `held` through `handles`) contributes its control stream, topic streams, pending replies
  and T as roots (`router-roots`, `formal/src/spindel/retain.clj:219-228`), and the Rule R filter keeps
  exactly the kept routers (`tbl-filter (router-kept ...)`, :347).
- Engine: R is held by its `Router` handles and by its registered obligation (`ref-inc!` on the
  obligation's edge, `src/org/replikativ/spindel/impl/engine.cljc:8282`). No row stores R's id as a
  successor.
- Assessment: **sound**. The reachable set is the same as with R as a node whose only predecessors are
  those two roots. Edges into R would need a model node that no row can name.

**R-RT-2. In T12 and in the cancelled debtor side, the obligation follows the worker's completion.**
- Engine: the worker's end calls `router-transition!` before `finish-task!` and `retire-check!`
  (`engine.cljc:2580-2586`); cancellation calls it before `finish-task!` (:2368-2370).
- Model: `t12-complete` is `oblig-done (complete-raw ...)` (`formal/src/spindel/engine.clj:984-987`),
  and the `debtor-side` of a task is `oblig-worker (clear-rtasks (fire-task-cancelled ...))`
  (`formal/src/spindel/rule.clj:417-419`).
- The two orders touch disjoint rows. The worker has no handle and no await edge (B2), so its
  completion settles nothing that the obligation reads. The obligation reads only R's row, its
  streams, T and its pending replies, none of which the completion changes.
- Assessment: **sound** (the strict replay of `log-sample-router.edn` and the router pool agree).

**R-RT-3. A sealed creation inserts R before T.**
- `t-router-sealed` (`formal/src/spindel/engine.clj:1986-1990`) inserts R's row (id x, `:failed`), then
  T (x + 1) by `terminal-link`, then ends T with `::sealed`. This is the engine's id order: R's id is
  allocated before T's.
- Assessment: **sound**. The ids and the journal are unchanged. In the reordered form, the proofs can
  use T's freshness after R's bump.

**R-RT-4. T28's fork-local obligations run after the retired runs.**
- Model: `t28-retire-local` retires the runs, then raises the obligation of each router whose worker is
  fork-local (`oblig-locals` through `oblig-raise`, `formal/src/spindel/engine.clj`), `:cancelled` in
  phase `:live`. In a fork it runs; in an unborn instance it is owed (R-RT-8).
- Engine: T16's backstop runs as the fork-local scopes close inside `[:retire-local]`
  (`router-backstop!`). The supply sits on that `[:retire-local]` item (`router-test`
  `retire-local-carries-the-supply-of-a-fork-local-router`).
- Assessment: **sound** for the outermost-item supply rule (pr10b §8). Within the item, the model runs the
  obligations after all runs retired, the engine as each scope closes. The obligation's rows are disjoint
  from the retired runs' rows (R-RT-2), and it counts no handle on an inherited row (`alias-count`).

**R-RT-5. I1's closed half allows a running router's streams.**
- A source with owner 0 is closed, or it is a stream of a router that holds it (`src0-ok`,
  `formal/src/spindel/inv/i1_owners.clj:53-55`). The router's close obligation closes it.
- I1's rest part also carries `routers-ok`: router ids are below the allocator and distinct (:58-62).
  Without that, the obligation's `router-upd` would not name exactly one router.
- Assessment: **sound**. The spec states I1 for sources owned by a scope. §4.3 gives a router's streams
  owner 0 and makes R responsible for them. `docs/engine-spec.md` I1 has the router clause.

**R-RT-6. A released world counts no alias allowance, in the model and in the engine.**
- Model: `alias-count` adds T's +1 handle only on a world that is not released
  (`formal/src/spindel/rule.clj`, `alias-count`). The engine's `fresh-alias!` has the same test: on a
  released world an own row's alias starts no generation and adds no handle (`engine.cljc`,
  `fresh-alias!`).
- Neither path is reached. A late or sealed `sub` is refused once the world is released (transition's
  `world-released`). In phase `:release`, an obligation delivers no aliases. After T21 no router runs:
  the sweep at the end of the wind-down (R-RT-7) runs every obligation left.
- Removing the guard from the model was tried and not kept. GK (`host-roots-revoked`: every count is 0
  once released) is proved per primitive edit. At `alias-count` it then needs "not released" from the
  path. That holds there only because a running router's obligation runs before T21 or inside its
  wind-down. The obligation takes R's row, not a lookup in the world, so that fact would have to be
  threaded from all five obligation callers (T12, the cancelled debtor side, T28, the sweep) through
  `oblig-run`. GK's router clause (`routers-revoked`, R-RT-7) does not reach a row passed in that way.
  The guard stays, and the engine has the same guard, so the two take the same step.
- Assessment: **sound**. The guard changes no reachable state: the oracle's replays agree.

**R-RT-7. T21 ends with a sweep of the routers still running.**
- Model: `release-world-raw` runs `oblig-sweep` after the cancel cascade, inside `winding` (phase
  `:release`): every router still running runs its obligation, `:cancelled`, in ascending ID
  (`formal/src/spindel/engine.clj`, `oblig-running`, `oblig-sweep`). Engine: `router-sweep!` at the end
  of `wind-down!`, after the runs are cancelled, under the same `W-PHASE :release` (`engine.cljc`).
- On reachable worlds both are no-ops: the wind-down cancels every worker, and a worker's cancel runs
  its obligation. If the engine ever left a router running past T21, its sweep would supply an
  obligation the model's cascade did not, and the oracle replay would diverge. In verify mode the
  engine's sweep also records a Rule R reference-check failure (`verify-checks` `:sweep`), so a
  regression is reported, not repaired silently.
- The model's sweep takes the first running row of each ID (`router-running-of`). Router IDs are
  distinct on reachable worlds (R-RT-5), as the engine's `W-ROUTERS` keys are. The lookup keeps the
  sweep's postcondition, "no router is running", provable without that fact.
- With the sweep, GK gets its router clause (`routers-revoked`, `formal/src/spindel/completion/quiet.clj`
  Part D): once released, no router is running and none holds a `Router` allowance, so
  `router-roots` is empty in a quiet world. The stronger invariant, a running router has a live worker
  run (or the world is unborn and owes its obligation), is `routers-live` (R-RT-9).
- `router-ev` is refused once released (`t-router-ev`), and the oracle reports a refused one as a
  supply divergence: after T21 no obligation is live, so there is no alias evidence to deliver.
- Assessment: **sound**. The model and the engine take the same steps. The strict replays agree.

**R-RT-8. An unborn world executes no router obligation.**
- Rule (pr10b decision on the B3 review item, `docs/engine-spec.md` §4.3, §5.1 T28, §8.1 F6): T28 and
  the inherited collection run at the first gate entry, also in an unborn instance. An obligation raised
  while the world is unborn is owed: R stays `:running`. At the activation (S4) the owed obligations run
  before the pending savepoint fires, `:cancelled` in phase `:live`, their supply on the activation's
  `[:resource-fire]` entry. At the discard (E4) they are dropped unexecuted: no settle, no alias, no
  supply, and T21's sweep does not run (E4 runs no wind-down).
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
  the activation is T21 (`sys_test` `c1-the-pending-savepoint-fires-only-by-activation`). `act-ok` requires the engine's guard
  (`activate!`: unborn and the pending savepoint armed, `sp-res`, else `:missing`) through `act-due`; then
  T18 accepts the fire. A refused activation leaves the cell unborn and the world's `unborn` and `owed`
  intact (`sys_test` `c1-unborn-release-world-is-e4`, `c1-activation-needs-an-armed-pending-savepoint`;
  the router sample `:cancel-refused`: the router in the savepoint-taking task, its rebound handle
  cancelled before activation).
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
- Assessment: **sound** on the oracle's replays (the B3 trace, seed 20261129 program 12, and the router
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
- The invariant (`routers-live`, `formal/src/spindel/inv/routers_live.clj`, a conjunct of `quiet-world-inv`):
  a running router's worker is its ID + 4 (s3), and either the worker task exists and has a run that is
  not done (s1), or the world is unborn and the router's ID is owed (R-RT-8). A router that is not running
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
- Future work after the release, not established here: removing T21's sweep (R-RT-7) and the
  `alias-count` guard (R-RT-6), both kept for 0.2. `routers-live` is a fact of committed states; it
  does not say the sweep finds nothing. Removing the sweep needs a result about the world just before
  it, for every admitted T21 call: after the wind-down's cancels, no router is running. `routers-live`
  is one input to that argument, not the argument. It is also not enough as it stands: an unborn world
  with an owed router satisfies it with no worker run, and the layer-1 T21 transition, called directly,
  still sweeps that router (layer 2 sends a release of an unborn cell to E4 instead). Removing the
  released-world guard in `alias-count` needs a separate argument that no obligation delivers an alias
  once released, at the `oblig-run` call sites.
- Assessment: **proved** for Item steps (`step-routers-live`, `routers-live-workers-distinct`).

## §6 Invariants and temporal laws

This section covers the readings where the model's predicate differs from the §6 wording. The full
coverage table (which predicates are conjuncts of `inv`) is in `tier2-findings.md`.

**I1-1. Scope parents: parent 0 is allowed for every non-root scope.**
- Spec (before 2026-12-01): "every non-root scope has an existing parent" (§6 I1).
- Model: `lit-scope-parent` accepts root kind, `parent = 0`, or an existing parent
  (`formal/src/spindel/inv.clj:42-43`).
- The docstring justifies the 0 case by "Z#26 computation run scope" (`formal/proof/spindel/proof/inv.clj:37`).
  The predicate does not restrict the exemption to that kind of scope, and the model does create other
  parent-0 scopes: run scopes of tasks owned by a computation (R-T4-1).

Assessment: **spec aligned** for the wording: I1 now reads "every non-root scope has an existing
parent, except a computation run's scope and the run scope of a task owned by a computation, which have
none (Z#26; R-T4-1)". The model's predicate is weaker (parent 0 for any kind of scope), so I1 is listed
as partial (STATUS.md, G5); narrowing the predicate is model work, not done.

**I1-2. Tasks may have owner 0 (detached) with no cleanup entry.**
- Spec I1: "Every task, resource and non-detached source has an existing owner, or belongs to a cleanup
  entry" (`docs/engine-spec.md` §6 I1).
- Model: `task-owner-ok` accepts owner 0 (`formal/src/spindel/inv.clj:25-26`; `lit-i1-own`,
  `formal/src/spindel/inv/i1_owners.clj:60-62`).
- Spec §3.3 step 2 itself detaches tasks: "every source or task that survives and whose owner is removed
  gets `owner := ⊥`" (`docs/engine-spec.md` §3.3).

Assessment: **spec aligned** for the wording: I1 now reads "Every resource, non-detached task and
non-detached source has an existing owner, or belongs to a cleanup entry … a detached task only finishes
its cleanup (§3.3 step 2)". The model's `task-owner-ok` accepts owner 0 for every task and does not
state the cleanup-only clause, so I1 is listed as partial.

**I1-3. Computations may have owner 0** (Z#23, `formal/src/spindel/inv.clj:30-31`).
Assessment: **sound**. The spec's I1 does not mention computation owners.

**I1-4. Runs: the entity and the run scope exist** (`run-entity-ok`, `formal/src/spindel/inv.clj:32-33`).
The model is stronger than "belongs to an existing entity (possibly a tombstone …)".
Assessment: **sound**.

**I4-1. Model I4 = "an alive run is in live after an accepted step" plus "a done run has a cleanup
entry".**
The second half is `r3-ok` in `i1-runs` (`formal/src/spindel/inv/i1_runs.clj:29-30`), a conjunct of
`inv`. The first half is `step-i4-p3` (`formal/proof/spindel/proof/inv/base.clj:2119-2123`), which needs
`(:accepted (raw w it)) = true` and is not a conjunct of `inv`.
Assessment: **sound** in substance. A refused step does not change the world, so the clause holds in
every reachable world by a two-line meta argument. No theorem states it, and §11's "Covered by `inv`:
… I4" (`docs/engine-spec.md` §11) is not literally true. See finding F8.

**I5-1. Host waits are wait edges without an activation.**
- Spec: "no `wait` edge exists without its activation" (`docs/engine-spec.md` §6 I5).
- Model: `wait-cred-ok` accepts creditor 0, the host (`formal/src/spindel/inv.clj:47-48`). The same
  exemption is built into `well-formed` (`cred-ok`/`host-cred`, `formal/src/spindel/edits.clj:108-110`,
  `formal/src/spindel/state.clj:212-213`).
- §3.1 root 7 makes host waits wait edges whose creditor is the host (`docs/engine-spec.md` §3.1).

Assessment: **spec aligned**. I5 now reads "no `wait` edge exists without its activation, except a
pending host wait (T22), whose creditor is the host".

**I7-1. Idle shape.**
- Spec: "an idle computation has no edges, no run, an empty `basis`, no adoption and no prefix
  candidates" (`docs/engine-spec.md` §6 I7).
- Model, in `inv`: `idle-clean` (no run, empty adoption basis and baselines, empty basis), `dm-one`
  (no dep or marked edge with an idle creditor) (`formal/src/spindel/inv/idle.clj:25-32`), and the
  "no dep edge with an idle debtor" part of `i14-ordered`.

Not stated anywhere:
- incoming wait and observe edges on an idle debtor (acknowledged in the `formal/STATUS.md` I7 row);
- empty `prefix-creations`/`prefix-reads`. No predicate in `formal/src/spindel/inv/`, `completion/` or
  `progress/` mentions these fields. `comp-make-idle` clears them
  (`formal/src/spindel/rule.clj:173-177`), but no invariant says so.

Assessment: **needs sign-off** on whether to close or narrow. See finding F5.

**I8-1. "Owns no run with `act ≠ done`" is read as runs of *tasks* owned by the closed scope.**
- Model: `run-of-owned-task` (`formal/src/spindel/inv.clj:73-74`); docstring
  `formal/proof/spindel/proof/inv/i8.clj:5-6`.
- A computation owned by a closed scope may still have an alive run. This follows rule.clj reading 1
  (R3.3-1).
- Spec: `docs/engine-spec.md` §6 I8.

Assessment: **spec aligned**. I8 now reads "a closed scope owns no task whose run has `act ≠ done`,
and no open source. A computation the scope owns is neither retained nor cancelled by its owner scope
(§3.2), so it may keep a run". Separately, I8 is proved only under R-G1.

**I9-1. An unwinding run has no activations at all** (`unwinding-acts-ok`,
`formal/src/spindel/inv.clj:84-86`), and *all* its resources are cancelling or fired (`lit-i9-res`,
:150-154). The spec says "no ordinary activations" and "its ordinary resources"
(`docs/engine-spec.md` §6 I9).
Assessment: **sound**. The model is stronger. This is consistent because the Z#66 sealed waiter lives
in the finalizer boundary, not in an activation. It holds for ordinary items only. The lexical items
have separate lemmas (`formal/STATUS.md` I9 row).

**I10-1. "Stale and retiring"** is stated through `i10-current` (`formal/src/spindel/inv/i10.clj`),
`alive-run-latest` and `inv-i10-task`. The exemption lists `gxz`/`gkz` are empty at the top level.
Assessment: **sound**. Not re-verified clause by clause.

**I10-2. E2 allows a wound-down current run.** `i10-current`'s E2 (`cur-fin`), a model strengthening of §6 I10
(a computation's current run is alive, or C's result is of its epoch), has the further disjunct `wu`: the run is
unwinding and the world is released. T21's wind-down (spindel#405) cancels every run, a computation's current
run included; when that run has a `finally` region or an unacknowledged resource it stays in cleanup until T13,
and Rule R does not demote C (the cleanup entry keeps it live), so C.run names a cancelled run with C.done-epoch <
C.epoch, as the engine's C-RUN does. Before release no cancel reaches a current computation run of a kept
computation (the cascade's job condition `ncw`; it is `ncr = ncw or released` now). The spec and the engine are
unchanged (decided 2026-12-02).
Scope of the exemption: it is not limited to the runs T21 cancels. Once the world is released, E2 exempts every
current computation run that is unwinding, whichever cancel made it so: T21's wind-down, and any later cancel in
the released world, by a cascade of Rule R or of a later transition (the cascade's job condition is `ncw or
released`; the key's `wu` is
`run-unwinding r and released`, read at every step, not recorded at T21). Before release E2 is unchanged. So the
text of the `inv` headlines (`inv-step`, `reach-inv`, and through `sinv`/`pinv`, `sys-reach-inv`) is unchanged, but
`inv` says less in a released world: there, a computation's current run may be a cancelled run still in cleanup,
with C.done-epoch < C.epoch. L5's safety half takes `released w = false` for the same reason (L5-2).
Assessment: **sound**: §6 I10 does not state E2, and the engine leaves exactly this state (C-RUN names the
cancelled run until T13); the weakening is confined to released worlds.

**I11a-1. Obligations.**
- Model: `obligations` = runs with open finalizers, open explicit scopes, alive runs, every resource,
  host-creditor edges, pins, rows with `handles > 0`, `pending-act`, and cleanup rows
  (`formal/src/spindel/inv.clj:120-137`).
- Spec: also "pending world close and owned-child acknowledgements (Z#66 slice 2)"
  (`docs/engine-spec.md` §6 I11a).
- Layer 1 has no world-close state in `World` (`formal/src/spindel/state.clj:154-157`; the close
  ledger is in `formal/src/spindel/world_close.clj`, not in `World`).

Assessment: **sound** for layer 1. Those obligations belong to layer 2 and are not covered by the
layer-1 I11a; the `formal/STATUS.md` I11a row says so.

**I16-1. LOC1, run half: holds by definition.**
`scope-local` counts a run's own scope (`formal/proof/spindel/proof/engine.clj:313-317`), so `loc1-runs` is
proved for every world with no premise (`formal/proof/spindel/proof/local.clj:79`).
Assessment: **sound**, and it matches the spec's definition of fork-local scope
(`docs/engine-spec.md` §1). The `formal/STATUS.md` I16 row lists it among the proved halves; it holds by definition.

**I16-2. "A world with `retire ≠ ⊥` has processed no item"** (`docs/engine-spec.md` §6 I16) is
`rinv: rpend → world = rworld` (`formal/src/spindel/layer2/sys.clj:770-770`). It is proved by
`sys-reach-rinv` (`formal/proof/spindel/proof/layer2/top.clj:163`). Every `SysReach` constructor that changes
a cell's world requires `rpend = false` as a premise (`hr0`, `formal/src/spindel/layer2/top.clj:32-60`).
Assessment: **sound** as stated, but the clause is assumed of the engine (a `SysReach` premise), not
derived. It belongs to the engine contract of open-questions item 4.

**L1-1. Prompt reclamation adds "in storage".**
- Spec L1: "removed, demoted, admitted by §3.4, or in a cleanup entry" (`docs/engine-spec.md` §6 L1).
- Model `step-l1-total`: after an accepted step, a row outside live is in cleanup rows, admitted, *or
  in storage* (`formal/proof/spindel/proof/inv/base.clj:2132-2140`). The model's statement is a post-state
  property (I3 at the post-state); it does not mention which transition removed the last reason.

Assessment: **spec aligned**. L1 now lists "in storage (§3.2)" among the outcomes, as I3 does;
`reach-l1` states it for every reachable world.

**L5-1. The third disjunct of the safety half** ("a parked task in the cone that is not blocked",
`l5-safety-total`, `formal/proof/spindel/proof/inv/members/step.clj:936-938`).
Assessment: **sound**, consistent with the spec text (`docs/engine-spec.md` §6 L5).

**L5-2. L5's safety half is stated for unreleased worlds.** `l5-safety-total` (and the `l5-*` lemmas that derive
`h-cur` from `i10-current`) take `(:released w) = false`. Spec §6 L5: "In a released world L5 is vacuous: T21's
wind-down leaves no run with `act ≠ done`". The spec quantifies over demanded computations, and a released world
demands none; the model quantifies over every waiting computation, which after T21 includes one whose current run
was cancelled and is still in cleanup (I10-2), so the premise states the spec's vacuity explicitly.
Assessment: **spec aligned** (decided 2026-12-02).

---

## §8 Layer 2 and the oracle bridge

**L2-1. One allocator per world vs. one per family.**
- The engine draws a family's ids from one allocator.
- Layer 2 keeps one `next-id` per cell.
- The oracle bridges the two with `skip-to` (iterated `bump`) before every item
  (`skip-to`; applied in `replay` before every item that records `:allocator-before`).
- `inv-bump` (`formal/src/spindel/top.clj`) proves `inv (bump w)` from `inv w`, from the per-part lemmas
  of `formal/src/spindel/skip.clj`. `WorldReach` has the constructor `skip` (`bump w`) and `SysReach` the
  constructor `skip` (`sys-skip`, `formal/src/spindel/layer2/sys.clj`), which needs no premise: while a
  fork-local retirement is pending, the cell's creation snapshot `rworld` moves with the skip, so `rinv`
  still says that no item reached the world.

Assessment: **sound**, closed 2026-12-01 (finding F1).

**L2-1b. The ids one item takes form one contiguous block.**
- The model allocates the ids of one item from `next-id` upward: T17 (`arm`) takes the resource Z = fresh, its
  activation fresh + 1 and the wait edge fresh + 2 (`formal/src/spindel/engine.clj`, the T17 comment and `arm-pub-rows`,
  whose own-publication row names the edge as z + 2); T4 takes task, run and run scope at fresh, fresh + 1 and
  fresh + 2; a fork effect takes the child's resource, activation and wait edge, then the child world's id. The
  fourth id is the spec's requirement and the oracle's traced check (`fork-effect`, `body-fork-ids`); the layer-2
  fork constructor takes the child index `m` as an independent argument, so it cannot be derived from `SysReach`; the other multi-id items do the same. Between items a world's `next-id`
  may jump (`bump`, L2-1): sibling worlds of the family draw from the same counter.
- The specification (§2, "Ids") requires this: an id is fresh (never allocated before in the family, so different
  from every id any world of the family holds, and never reused); an item that takes several ids takes them as one
  contiguous block, in the order its transition states; gaps between items are allowed (`skip`).
- The model relies on per-item contiguity beyond freshness. A task's completion consults its run scope at k + 2
  (`spindel.ledger/task-srow`, used by `task-complete`, which decides immediate host-join delivery in
  `spindel.layer2.sys/join-new`; `task-complete-stable` assumes k + 2 < `next-id`), and T17's own-publication row
  names the wait edge as z + 2 (`arm-pub-rows`). The oracle reconstructs the same pairs (`ledger-obs`).
- The model compares ids by order in five places, each over the ids of one world: T11's tie-break by least edge id
  and the Z#59 cut of same-site siblings with a greater id (`earliest`, `site-before`, `suffix-edge`), the first armed
  waiter of a source (`oldest-waiter`, `min-id`), the innermost open explicit scope as the largest id (`cur-scope`),
  the stable run order of close failures (`report-failure`), and a join handle's task between the reserved root scope
  id and the target world's `next-id` (`join-ok`). Block allocation keeps the model's order: an item's block is
  above every id allocated before it in the family.
- A renaming of ids does not reconcile a non-contiguous engine allocation with the model (the earlier reading of
  2026-12-02, "ids are opaque", is withdrawn). Within one T17 item a sibling can allocate between the item's draws,
  and the world can later hold that sibling-allocated id between its own ids: siblings A and B; A arms a timer
  (resource 10); B host-forks a child C (id 11); A takes activation 12 and edge 13; C is then transferred to A, which
  then holds C's id (the transfer's reservation token names it; the model adds C to A's kids). No order-preserving map
  of A's ids puts C between A's resource and activation, which are adjacent canonical ids. Likewise, for a task 20
  whose run took 21, a sibling 22 and the run scope 23, the completion predicate would consult the absent scope 22.

The engine previously drew an item's ids one at a time from the family's shared counter. For example,
`arm-and-park!` allocated its resource, activation and edge under only the world's gate, so a sibling
on a parallel executor could allocate between any two draws. The engine now reserves multi-id items
in one allocator update (`alloc-ids!`, a family `AtomicLong.getAndAdd` on the JVM). Fixed-size items
reserve directly. T6, T8 and T22 stage edges in item order under the world gate before stamping them
with the reserved ids. Contiguous reservations address physical allocation. The model also requires
agreement on the count, roles and assignment order, and the other reachability premises (L2-2).
- *T6 counting.* A task's `await-all [d d]` on a delivered deferred `d`, at base 20: the engine at
  `4b225627` took the activation 20 and consumed 21 and 22, one per slot, because `await-group!`
  remembered only retained edges. The model wires one member per distinct debtor and both slots share
  it (`await-wire` over `nat-distinct`): 20 and 21, ending at 22. The runtime remembers the first slot
  even when its edge is consumed. A task awaiting a non-deferred signal previously omitted the
  transient member id. The runtime now takes it in both `await-one!` and `await-group!` without
  constructing an edge row. `allocation-task-signal.edn` strictly replays a single signal await and a
  group with the same signal twice, spending two ids per item and retaining no activation or edge.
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

The five JVM histories strictly replay 116 commits with the ordinary model.
Earlier versions validated a parent against an unchanged world before restoring
its debtors, which reversed edge IDs or skipped a restoration. The ordered model
preserves a restored edge's effect site (`restored-edge-site`). The runtime
interval witness tracks two signals, demotes and re-observes the computation,
then writes the second signal. Its second interval is `[7 8]`. An isolated
runtime variant restoring the edge at site zero produced `[nil 8]`. Archived
idle projections record only `(debtor, version)` and reconstruct the site as
zero. The full replays start before demotion, so they carry the actual site.

What the oracle checks. It compares exact ids where it reads them, so it checks contiguity only through the fields
and allocator cuts it reaches: `align` (recorded
family logs: the item ends at the projection's `next-id` from the allocator found), `allocator-trace` and
`:allocator-before` (generated programs: the family's previous commit ends where the next one starts), the
`[:fork-host c]` and `[:fork r c]` bump checks (in traced replay a host fork's child id is the pre-item counter and a body fork's the
counter + 3; archived replay checks them only as lower bounds; `spindel.oracle-test/body-fork-pre-counter`), the `:next-id` of a refused await's snapshot, `fork-effect`'s child
ids from the fork commit's counter, and the `track` adapter's `fresh`. The generated programs and the determinism
gate run on the controlled executor (`formal/test/spindel/oracle/generated/driver.cljc`, `scheduler`: one runnable
per turn, a commit does not yield inside it), where allocation is serialized; they cannot reach a sibling allocation
inside an item. The recorded samples are fixed logs. A scan of `formal/test/spindel/oracle/*.edn` (2026-12-02: 186
files with commit entries) found 56 accepted `[:arm ...]` commits in 37 files, each with its activation at z + 1
naming the wait edge z + 2, and that edge naming the activation and the resource z. Of those 37 files, 31 (49 arms)
were recorded with the engine's default executor (`host/executor`: a virtual thread per task on the JVM), 2 (26a,
84; 2 arms) with an executor that queues its runnables for the generator to drain by hand
(`gen/samples-c1.clj`, `gen/sample-pending-ack.clj`), and 4 (88, 89, 90; 5 arms) by the generated driver on the
controlled executor (`gen/samples-savepoint-roots.clj`). Observed contiguous triples do not certify that a family's
execution was serialized, and a projection does not show ids allocated and released within an item; archived replay
even infers the pre-item counter from the post-item one (`align`). What the samples support: the recorded fields
agree with replay, and the scanned arms show the stated triples. A recording exposes an allocation gap only when the
gap changes a checked field or an allocator cut. For example, an archived body fork with previous counter 20, child 24
and post-counter 25 passes the parent check (24 is at least the lower bound 23), whether a sibling took 20 before the
fork or 21 between its first two draws: the check reads neither the transient carrier's id nor its resource and edge
ids. Recordings of such gaps in earlier engines remain evidence of the allocator behavior at the time.

Assessment: **open**. The tested T6 signal and deferred cases and all five T8
histories agree on their observed IDs and worlds. General correspondence,
including parallel execution, still requires matching transition counts, roles
and assignment order and satisfying the reachability premises (L2-2).

**L2-2. Fork and fork-effect premises** ("not released", fresh ids, `family-enumerated`) are
assumptions on the engine, not theorems (`formal/src/spindel/layer2/top.clj:30-61`). Known:
open-questions item 4.

**L2-3. A publication's pending state is its savepoint's resource** (`pub-pending`, `sys-resume`, `sys-abandon`,
`pubs-dispose`, SysReach's `dispose`; `formal/src/spindel/layer2/sys.clj`, `top.clj`). The engine's publication
holds a state (`:pending`, `:resumed`, `:abandoned`, `:consumed`) that leaves `:pending` exactly when its savepoint
resource is fired (S2) or cancelled (any T14 of the parked run: S7, a closed scope, T21's wind-down since
spindel#405), and a resume or abandon of a publication that is not pending is a nil no-op (`resume!`,
`abandon-act!`). The model keeps no state: a publication is pending while its savepoint is armed in its cell's world
(`pub-pending`, the engine's `sp-res`), and `sys-resume`/`sys-abandon` change nothing otherwise. Abandon keeps the
basis: an ended publication still instantiates (S3; the engine's S8 of an `:abandoned` publication is S3 per
instance, and `instantiate` needs only the basis); S9 `dispose` abandons a pending one and then drops the basis
(`pubs-dispose`, the publication no longer live). `consume` of a pending publication (S8 proper) is not a layer-2
operation of the model.
Oracle evidence: the generated fragment `:wind-down` calls S7 or S9 before the release (an instance of the
abandoned publication; a refused instantiation of the disposed one) and S2, S7 or S9 after it, racing T21's commit
or after it. Before each call the driver records the engine's publication state and the world's log length;
`pub-op-failure` (`formal/test/spindel/oracle/generated.clj`) requires `pub-pending` of the replayed model world
at that commit to equal the engine's `:pending`, so the guards of `sys-resume`, `sys-abandon` and `dispose` act
exactly when the engine does; the commits themselves (`[:cancel r]`) replay strictly as T14. With `pub-pending`
patched to true the check fails at once (seed 20261233, program 1: an abandon after T21;
`formal/dev/ablation/wind_down.clj`). The engine's refused `[:cancel z]` (pending, but the savepoint no longer
armed at the item) is not reached from the host after T21: the item checks `:pending` first, and T21's cancel of the
parked run has already ended the publication, so an S7 after the release commits nothing.
Assessment: **sound** (matches the engine after #405; decided 2026-12-02).

### Oracle comparison readings (not spec readings, but they decide what "no divergence" means)

**O-1.** `canon` reads a run scope that owns nothing as closed, in strict mode too
(`formal/test/spindel/oracle.clj:392-401`). The decision is the engine's lazy materialization of run
scopes. Assessment: **sound**, but it hides `:open` of unused run scopes.

**O-2.** Fork markers are not compared row by row (`row-tables`, `formal/test/spindel/oracle.clj:426-429`).
The sidecar counts are compared instead. Assessment: **sound** with that sidecar check. LOC2 and
`fk-ok` read the `forks` table, so they are checked only through the counts.

**O-3.** `diff` compares exactly `projected-fields` on both sides: a field one side lacks is a
difference, unless the engine side is a recorded sample older than the field (`*legacy-absent*`:
`comps :started`, `tasks :local`, `tasks :inputs`). The generated oracle binds `*legacy-absent*` to
`#{}`. Before 2026-12-01 `diff` compared only the fields both projections had, so `comps :started` was
never compared on recorded samples. Assessment: **sound**; `spindel.oracle-fields-test` pins it.

**O-4.** For an `await-finalization` item the oracle feeds resource rows from the *engine projection*
into the model's lexical step (`native-resources`, `formal/test/spindel/oracle.clj:1230-1235`, used at
:840). Assessment: **unclear**. This is engine data used as model input. It is outside `world-step`
anyway (lexical items are not `Item`s).

**O-5.** `align` picks the allocator before an item of a family log that records no
`:allocator-before` (logs recorded before the generated oracle's allocator trace): the largest value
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
value Nats agree, `formal/src/spindel/engine.clj` `res-keep`). Value IDs are identities (§11.4), so two
distinct objects can share one: the engine's cancelled and closed signals (IDs 1 and 2, the item's
control field `ctl`), and a JS NaN, which `=` does not equate with itself. `[:complete r tag v ctl ev]`
adapts to `val` = the model's cached value of r's computation when `ev = :equal`, else `ctl` when it is
a control signal, else `v`; `chg = (ev = :changed)`; `ev = :none` (task and stale runs) gives
`chg = false`, which those runs ignore. Unmarked items of older logs take `chg = false`. Outcomes are a
table-format feature: a marked item in a log read as `:legacy` is a format error. Assessment:
**sound**; the engine's equality is trusted (§11.4), and a wrong decision is visible only downstream
(version, cache identity, deliveries).

**O-7.** Tasks carry no version (§2), so the model's `deb-version` of a task is 0. The engine counts a task's
completion in its own `K.VERSION` (0, then 1), which the observe edge records at delivery.
`canon` reads a delivered observe edge on a task debtor as `seen = 0` (`formal/test/spindel/oracle.clj`).
Assessment: **sound**. Replay still compares whether delivery occurred (has-seen), at registration
(T8) or when the task settles (F14). A task's version has no other reader.

---

## Findings referred to above

Most severe first. F1–F3 change what the headline theorems can be relied on for (F1 is closed); F4–F6 need a spec or
model decision; F7–F12 are small.

- **F1 (closed 2026-12-01).** The oracle's family replay raises a world's allocator between items (`skip-to`,
  iterated `bump`, applied in `replay`). That skip is now a step of both reachability relations
  (`WorldReach.skip`, `SysReach.skip`), and `inv-bump` proves `inv` stable under it (L2-1); `reach-i4` and
  `reach-l1` have the skip case too. The lexical items are still replayed outside `world-step` (item 10 of
  `notes/hardening-2026-12.md`); T27 is an `Item` (F13). A generated run never re-syncs (strict, fail-fast;
  asserted by `generated.clj`).
- **F2 (high, spec aligned).** G5 and §11 item 2 claimed more than `inv` and the headline theorems state;
  both now state what is proved (G5-1). Closed since on the model side: I4's first half (`reach-i4`) and T27
  (an `Item`, F13).
- **F3 (medium).** I8 rests on the model-only guard `cur-closed`; its tripwire `cur-open-ok` ran only in unit
  tests. It is now an oracle flag.
- **F4 (medium, spec aligned).** Predicates weaker than the §6 sentences: I1 parent 0, I1 tasks with owner 0,
  I5 host waits, I8 "owns", L1 storage (entries I1-1, I1-2, I5-1, I8-1, L1-1). The sentences now say what
  was intended; I1-1's predicate is still wider than the two cases the spec names.
- **F5 (medium).** I7: no predicate states that an idle computation has no prefix candidates; incoming
  wait/observe edges on idle computations are open.
- **F6 (medium).** `ActRow.spawned` is the engine's `mine` payload, unchecked against the await's operands;
  the loser rule is shared by engine and model, so the oracle cannot test it against the spec (R-T6-1).
- **F7 (low).** `CompRow.tomb` is decision state with no invariant tying it to observable fields (S2-1).
- **F8 (low).** No theorem `inv → inv-all ∧ lit-*`; no `reach-*` corollaries beyond `reach-d0` (I4-1).
- **F9 (low).** LOC3 is assumed through `SysReach`'s `hr0` premises; the LOC1 run half holds by definition.
- **F10 (low).** Two more model-only outcomes: T6 refused on raise exhaustion (R-G2), a reactivation edge
  dropped (B7).
- **F11 (low).** Stale documentation (the README's "B1-B10"; fixed).
- **F12 (low).** `Valid.stamp`/`crank` are pure ghost state (S2-3): no action needed.
- **F13 (closed 2026-12-01).** T27 on an idle computation wrote the sentinel `Valid 0 0 0 0`
  (`rerun-row`, `formal/src/spindel/rerun.clj`), which breaks the I14 witness: an idle computation whose
  validity entry names the rerun computation needs that computation's entries ordered below the entry
  (`deb14`/`prec14`, `formal/src/spindel/inv/i14.clj`), and stamp 0 is below none with stamp ≥ 1. Checked on
  a two-computation world: `i14-idle-entries-ok` is true before `t27-rerun` and false after, so `inv` does
  not survive T27 there. The semantics is unaffected (an invalid entry names debtor 0, which adds no
  validity arc); the witness choice was wrong. The oracle's flags include `:i14` (`i14-ordered`); it did not
  fire on the recorded samples nor on 400 generated programs with 171 reruns of an idle computation (seed
  20261202). Fixed with item 8 (`notes/hardening-2026-12.md`): T27 is the `Item` `rerun`, replayed through
  `world-step`; its sentinel takes the allocator as stamp (`Valid 0 0 n 0`, crank 0), and
  `i14-validity-raw-t27-invalidate` proves I14 through it (outside the strict window, which every step is).
- **F14 (fixed).** T8 on a running task leaves the observe edge unseen. The engine calls
  `finish-task!` → `settle!` → `deliver-observe!` when the task completes or is cancelled. The
  model now includes observe edges in `on-task` for T12 and the cancellation paths. T16 also
  includes observe edges in `close-wakes`, so closing an undelivered deferred delivers its
  first result, `err ::closed`. In both folds `fire-observe` keeps the edge and checks its
  seen version. Strict oracle replays exercise normal task completion, task cancellation,
  and an undelivered deferred closed by its scope.
