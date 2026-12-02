# Hardening 2026-12: designs and estimates for the open gaps

Tier-3 notes of the formal/hardening pass (2026-12-01): one design and estimate per gap, written from
the sources without running new proofs. Line numbers are those of this branch at the time and drift.
Status of every item: `STATUS.md`; readings and findings: `docs/readings.md`.

## Item 7: roots 5 and 6 in layer 1 (open-questions 3)

Status (2026-12-01): done on `formal/savepoint-roots`. Roots 5 and 6 key on the savepoint resource (readings
R3.1-3); a derived world starts with `Item.inherit`; T21 keeps the own publications (spec T21 row), so GK states
no pending activation once released; T17's released guard is spec §8.2 S1 (R3.1-4, #402). The savepoint fragments
replay strictly against engine-v2 9a2cd9b8 (#396's first-gate-entry cleanup) and are in the default pool. The
design below is the original plan; where it says T21 clears the publications, the spec decided otherwise.

Decision already taken: the spec stays (§3.1 roots 5 and 6); a pending publication or a pending
activation retains the parked entity; the model catches up.

### What the engine does (cycles branch `fix/rule-r-cycles`, core.cljc `savepoint-held?` ~:3638)

A task entity K is a root when its alive run owns a resource of kind `:savepoint`, phase armed, that is
either in the world's own armed set `W-ARMED` (root 6: published in this world, not inherited) or is
`W-PENDING-ACT` (root 5: an unborn instance's pending activation). Inherited savepoints of a fork or
instance are dormant (`W-DORMANT`) and are not roots. Computations cannot publish (2026-11-30), so only
tasks are held. `verify/live` (commit 0a99f0a6 there) has the same roots for the reference check.

### What the model has

- `roots` (retain.clj:211) already contains `nz pending-act` and `armed-pub` over `World.pubs`, and every
  retention lemma is stated for arbitrary worlds, so the proofs already handle non-empty `pubs` and
  `pending-act` *as defined*. They are vacuous only because nothing writes them: no transition inserts a
  `PubRow`, `pending-act` is only cleared (T21), and layer 2's `inst-cell` leaves the world's
  `pending-act` at 0.
- Layer 1 represents a savepoint as an *offload*-kind resource plus a wait edge (`rk-savepoint = rk-offload`,
  layer2/sys.clj:87); the oracle maps the engine's `:savepoint` kind to offload. So layer 1 cannot tell a
  savepoint from an offload, and cannot tell an own savepoint from an inherited (dormant) one: dormancy is
  layer-2 state (`Cell.dormant`).
- The retention path the spec intends (pub → savepoint edge → debtor = entity) does not exist in the
  model's representation: the wait edge's debtor is the resource, and a resource retains nothing.

### Design (minimal, follows the engine's representation)

1. **Kind.** A distinct resource kind `rk-savepoint` (new code 5) in layer 1. `arm-kind-ok` accepts it;
   every branch that treats offload specially (T14 cancel, wake's "fire `err ::forked`", T15/T18) treats it
   the same. The oracle maps `:savepoint` to it instead of offload.
2. **Own set.** Layer 1 records its own published savepoints in `World.pubs`: T17 `arm` of kind savepoint
   inserts `PubRow {id = 0-free id, edge = the wait edge, basis = [], handles = 1}`. The id problem:
   `ids-unique` covers `pubs` (`all-ids`, state.clj:285), and the engine allocates the publication's basis
   id *after* the arm commit (`generated.clj` `allocator-trace`), so the pub row can take that id only if
   the model's arm allocates it too (matching the engine's allocator), or `pubs` leaves `all-ids`.
   Recommended: key the row by the resource id and drop `pubs` from `all-ids` (publications are host data,
   §8.2 "P is host data"); `ids-unique` lemmas over the last two `all-ids` components change.
3. **Retention.** `pub-contrib` and `pending-act` must reach the parked run's entity. Smallest change:
   `retain-succ` gives an armed savepoint resource its owner run (`res z → z.owner`), and the run already
   retains its body entity (`run-contrib`). Roots: `armed-pub` roots the resource id; root 5 is
   `pending-act` holding the pending savepoint's resource id.
4. **Layer 2.** `fork-cell`/`fork-effect-cell` clear the child world's `pubs` (§8.1: a fork's pubs start
   empty); `inst-cell` clears `pubs` and sets the world's `pending-act` to the publication's resource;
   `activate` clears it (`set-pending-act 0`) as it fires; `abandon`/`resume` need no change beyond what T14/T18
   do to the resource (phase not armed → no longer a root).
5. **Projection.** The engine projects `:pubs {}` and `:pending-act nil` (verify.cljc `projection`). Either
   `world->proj` stops projecting the two (they are model bookkeeping of W-ARMED/W-PENDING-ACT), or the
   engine projects them; the first keeps verify.cljc untouched.

### Proof cost

- New primitive effects: a `PubRow` insert at arm (or a `pubs` field write) and `pending-act` writes in
  layer 2. Every part's cell for the arm site changes only if the part reads `pubs` (`defpart` reads:
  only `GK`, completion/quiet.clj:490) or reads `live` (I3, I11a, P1, P3, the Rule R facts). The parts that
  read `live` are proved through Rule R's generic filter facts, which are already stated for arbitrary
  roots; `retain-succ` gains one table (`res`), which touches `retain.clj`'s gather/frame/fuel lemmas
  (`live-converged-all` counts `retain-succ` over `all-ids`; about 15 lemmas) and `filter-safe-of-refs`
  (a kept resource must keep its owner run: true, the run lists it).
- T14 removes the savepoint (S7 abandon) and I9 already requires an unwinding run's resources to be
  cancelling: the root then disappears, which keeps I9/I11a consistent.
- `rk-savepoint` as a new kind: every `Nat.beq kind rk-offload` case split gets a sibling (grep: T14
  cancel-res, wake, `arm-kind-ok`, `t17`); the I9-res and acts parts have arm cells.
- Layer 2: `sinv`/`cinv`/`qsinv`/`rinv` lemmas for fork, fork-effect, instantiate and activate re-proved
  with the extra world edits (each `inv (set-pending-act w z)`/`inv (clear-pubs w)` needs a lemma: roots
  change, so `i3`, `inv-i11a` and the Rule R round facts are not frames).

Estimate: **3–5 days**, confidence medium-low. Main risk: `inv (set-pending-act w z)` and
`inv (clear-pubs w)` are not frames, because they change `live`; I3 after a root is *removed* (fork child
clearing pubs) needs Rule R to run, so layer 2 may have to follow those edits by a `[:normalize]`-like
Rule R pass, which is exactly where the engine demotes inherited-only cycles. Above the one-day bar:
not started, per instructions.

### Compatibility with the cycles branch

- The design keys roots on own armed savepoints and the pending activation, exactly the engine's
  `savepoint-held?`/`verify/savepoint-roots`; the `:savepoint-cycle` fragment (both shapes, including the
  second pending savepoint an instance does not hold) should then replay strictly.
- What the cycles agent needs to merge now: nothing from this branch. Keep `:savepoint-cycle` in
  `model-gap-fragments` (out of the default pool) until the model change lands; their verify.cljc
  savepoint roots and the oracle's per-field `diff` (this branch, commit b2c9e89d) are independent. If they
  touch `oracle.clj` they should rebase on this branch's `diff`/`projected-fields` (no semantic overlap).
- When the model lands: the oracle maps `:savepoint` → `rk-savepoint`; `world->proj` drops `:pubs`/
  `:pending-act` (or verify.cljc projects them); `:savepoint-cycle` moves into the default pool.

## Item 8: T27 (host rerun write) as an `Item`

**Done 2026-12-01** (branch `formal/kind2-proofs`), following the design below with two changes. T27 is the 51st
`Item` constructor `rerun c`, and `t27-rerun` lives in `engine.clj` as `t27-invalidate` (idle: `comp-invalidate-row n`,
sentinel `Valid 0 0 n 0`) or `t27-restart` (`comp-inc-epoch`, `comp-set-restart`, `mark-from`). marks-waiting's own
proof is at `well-formed-t27-rerun` (`marks-waiting-t27-rerun`, with T3's companions), with copies of the `hk-*`
helpers for the restart world rather than a generalization. I14's site proof is `i14-validity-raw-t27-invalidate`,
an `:over` at `well-formed-t27-invalidate` with the fact `zs9 = false` passed as `:own` from `raw`
(`i14-validity-raw-raw` takes it; its three callers pass `rfl`). Every other part took its lemmas from the tree
unchanged; current-members needed only the two rows in its whitelist. The oracle replays `[:rerun c]` through
`world-step`. The design as written follows.

Open-questions item 2 (`~/Development/spindel-work/formal-map/open-questions.md`). Paths are under
`formal/` unless they start with `docs/` or `src/org/`. Line numbers are at commit `d05d0c8e`; another
session was editing `test/spindel/oracle.clj` while this was written, so its numbers are approximate.
Nothing here was run: no JVM was started, so every claim is from reading the sources.

### Today

- `t27-rerun` (`src/spindel/rerun.clj:22`) is `comp-upd` by `rerun-row` (:11), then `mark-from` when the
  computation is not idle. Only `well-formed-t27-rerun` (:29) is proved.
- `rerun.clj` requires `engine.clj`, so `transition` (`src/spindel/engine.clj:3582`) cannot call it.
- The oracle replays `[:rerun c]` outside `world-step`: `(= tag :rerun)` (`test/spindel/oracle.clj:~658`),
  then `(en/then-rule-r (rerun/t27-rerun w0 c))` in `replay`'s rerun/lexical branch. That path has no
  host guard and no loser cancel; it does run the per-commit flags (`failed-flags`), but until
  2026-12-01 no flag covered I14 (`inv-all` has no I14 part, and `top/inv` runs on samples 4, 5 and 13
  only), which is why the finding below went unseen. The flags now include `:i14`. Tests: `host-rerun-replays-in-lockstep` and
  `forced-restart-takes-priority-over-a-fired-edge` (`test/spindel/oracle_test.clj:1203`, :1211).
- Engine: `rerun!` (`src/org/replikativ/spindel/core.cljc:4502`) has no released or sealed check.
  Spec T27 is `docs/engine-spec.md:1243`.

**Finding: the current model breaks I14's witness.** For an idle computation, `rerun-row` sets
`validity := [Valid.mk 0 0 0 0]`. Suppose another idle computation `k` holds an entry `v` whose debtor
is the rerun computation. Then `deb14` (`src/spindel/inv/i14.clj:162`) needs `prec14 v V0` (:159), which
is `stamp v < 0`, or `stamp v = 0` and `crank v > 0`. Demotion stamps are `next-id >= 3`
(`src/spindel/rule.clj:964-977`), so in that state `i14-ordered` is false after T27. A demoted chain
followed by `rerun!` on the debtor reaches that state. Acyclicity itself still holds, because debtor 0
is not a computation.

### Design

1. **Model, behaviour unchanged.** Move `t27-rerun` into `engine.clj`, next to `mark-from` (:913).
   Split `rerun-row` into row functions the tree already knows:
   - idle: `comp-upd w c (comp-invalidate-row (:next-id w))`, with the sentinel `Valid.mk 0 0 n 0`;
   - otherwise: `mark-from (comp-upd (comp-upd w c comp-inc-epoch) c comp-set-restart) c`.

   `comp-inc-epoch` (`src/spindel/step.clj:331`) is already a site in every part that needs one.
   `comp-set-restart` changes only `restart`, which no part reads (checked by grep over `inv/`,
   `completion/`, `progress/`, `pres/`, `layer2/`, `inv.clj` and `top.clj`). The sentinel's stamp and
   crank are model-only (`src/spindel/state.clj:101`) and not projected, so the oracle sees the same
   tables. Then add `(rerun [c Nat])` as the last constructor of `Item` (`src/spindel/step.clj:209-259`,
   which makes 51) and the branch `(rerun c) (t27-rerun w c)` to `transition`.
2. **Guards.** Follow the engine: `host-item` (engine.clj:3640) and `seal-item`
   (`src/spindel/layer2/sys.clj:166`) are false, and `item-token-ok` (step.clj:1393) is true. Open
   question for the spec owner: §9 C2 refuses host source changes in a sealed world, and `rerun!` does not.
3. **Hand-written per-item proofs**, one branch each (11 sites):
   - in `engine.clj`: `transition`, `host-item`, `well-formed-transition` (:3708), `transition-refuse`
     (:3808) and `transition-l4` (:3951);
   - `item-token-ok` and the step.clj docstring list (:108);
   - `seal-item`;
   - `transition-quiet` (`completion/quiet_world.clj:760`: add `t27-rerun` to the simp set);
   - `i10-transition` and `i9-transition` (`inv.clj:1875`, :3828), from the existing `sl-`/`s9-comp-upd`
     and `sl-`/`s9-mark-from` (:1125, :3118);
   - `current-members-transition` (`inv/members/raw.clj:249`).
4. **The tree.** `raw0-branches` (`src/spindel/pres/tree.clj:143`) reads the new branch of
   `well-formed-transition`. Each of the 29 parts that restate the step then gets
   `<part>-transition-rerun` generated: AHA, AR, EKB, ESB, G1, G10R, G5, G7, G8, G9, GA, GC, GCY, GD, GK,
   GL, GOS, GR, GR0, GSO, GST, GW, GY, HMK, MB, MDB, RK, SVB and VQ. Each generated lemma needs a lemma
   for every callee of `well-formed-t27-rerun`. Those callees are:
   - `well-formed-comp-upd` at three sites: `comp-inc-epoch` (exists), `comp-set-restart` (new) and
     `comp-invalidate-row` (new);
   - `well-formed-mark-from`, through `nat-fold mark-edge`. It already exists on T3's replace path
     (`create-comp-raw`, engine.clj:916).

### What each part needs

- **Free: the key is kept by `rfl` or the site exists.** This covers 27 of the 29:
  - no `comps` in the view (`comp-upd` is a frame; where they read edges, their `mark-edge` cell exists
    from T3): GA, G9, GL, AHA, ESB, G1, G5, GSO, GR0, G8, GW, GC, GOS, GR, GST, MB, GCY and EKB;
  - the comp keys `ark`, `:rank`, `i7-idle-comp-key`, `ckt`, `:version` and `handles` (AR, RK, G7, GY,
    SVB, GK);
  - the epoch sites: G10/G10R `up-inc-epoch` (`inv/i10.clj:755`, :855) and GD `gd-cm`
    (`inv/comp_facts.clj:589`);
  - MDB, whose own `marks-on-dep-mark-from` is reused (`inv/base.clj:169`).
- **`current-members` (H3).** Add both new rows to the whitelist `h3-comp-ok`
  (`inv/members/bundle.clj:1668`); the default row lemmas typecheck by defeq. Add `well-formed-t27-rerun`
  to the `restate!` list (`raw.clj:129`) and one case to the dispatcher.
- **`marks-waiting` (HMK), content.** `mark-from` makes marked edges, and the part handles that only
  through its own proof of `create-comp-raw` (`inv/marks.clj:2164`).
  - Add `:over well-formed-t27-rerun`, with `:ctx [comp-facts, i7-idle]` like T3 (table `marks.clj:613`).
  - The proof is a copy of `marks-waiting-mfr` (:2133) with `hk-rc` (:2003) for `comp-inc-epoch`.
    The fact `done-epoch <= epoch` comes from `comp-facts`.
  - `hk-cone-wif`, `hk-S-has` and `hk-awake-replace` are stated for `comp-replace-row`. Either generalize
    them over a row function that keeps edges and stays awake, or copy them.
- **`i14-validity-raw` (VQ), content.** The site `[comp-upd (comp-invalidate-row n)]` has no generic cell,
  because the key `ck14` (`i14.clj:54`) includes `validity`. The proof uses the sentinel `(stamp n, crank 0)`:
  - Take an entry `v` on the debtor c. Since `ent14` gives `stamp v <= n`, either `stamp v < n` (done)
    or `stamp v = n`.
  - If `stamp v = n`, `deb14`'s first conjunct gives `rank c < crank v`, so `crank u = 0 < crank v`.
  - The sentinel's own `deb14` is vacuous, by `comp-has-zero` (`inv/idle.clj:490`).
  - The lemma fails in the strict window (`xs = true` needs `stamp < n`), so it needs the fact `zs9 = false`.
    Pass that fact as an `:own` fact from `raw` through `transition` to the branch. This changes the
    statement of `i14-validity-raw-raw`, which has three callers, all at `false`: `i14.clj:2348`,
    `members/step.clj:904` and `marks_step.clj:1635`.
- **Unchanged:** `inv-i9`, `inv-i10-slice` and `i3` (generic after Rule R); layer 2, whose `inv-cstep` is
  generic.

### Oracle

The engine tag `[:rerun c]` matches the constructor table by name and arity (`ctors`, `oracle.clj:~504`)
before the special clause. So:
- delete the `:rerun` clause and the `(:rerun a)` arm (they are dead);
- rewrite the forced-restart test to `(en/world-step fired (Item.rerun cid))`.

T27 steps then get the loser cancel, the tripwires and refusal comparison. Samples 85 and 86 and the
generator's `:rerun-idle`/`:rerun-live` paths (`oracle/generated.clj`) are the regression.

### Estimate: 6 engineer-days (range 5-9), confidence medium

| Work | Days |
|---|---|
| Model move and split, constructor, guards, docstrings and counts | 0.5 |
| 11 hand-written branches | 0.5 |
| New row functions and their id/pending lemmas, H3 whitelist, generic fallout | 0.5 |
| `marks-waiting` own proof and the `hk-*` generalization | 1.5 |
| I14 site proof and the `zs9` `:own` plumbing | 2 |
| Oracle | 0.5 |
| Full-model loads and fixes (each load is about 8 min, and `step`/`engine` edits reload everything) | 1 |

**Main risk: the I14 site.** It is the only new invariant content, and it needs a fact that mentions a
part parameter. If the tree's `:own` cannot carry it, `i14-validity-raw-raw` has to be restated by hand.
Second risk: an unknown path fact in a part's T27 branch. That costs about half a day each.

## Item 9: P10, the guard `cur-closed`

Open-questions item 6. Paths are under `formal/`, line numbers at commit `d05d0c8e`. Nothing was run.

### Today

- **The guard.** `run-cur-closed` (`src/spindel/engine.clj:2916`) says the run is not a computation run
  and its `cur-scope` is not open. `cur-closed` (:2918) applies it to the token's run, and
  `create-in-scope-refused` (:2921) ORs it with `in-cleanup` and `world-released`. It refuses only T1
  inside a run (`create-source`) and T4 inside a run (`spawn`): `transition` :3584, :3599.
- **Where I8 uses it.** `i8-closed`'s table takes `hcc (= (cur-closed w st) false)` as an `:own` fact at
  T4 and T1 (`src/spindel/inv/i8.clj:1634-1646`). Its `:pass` rows turn it into
  "the new owner is not a closed scope" through `bshut-cur`, `cur-of-tok` and `owner-ok8` (:1441-1459).
- **The tripwire.** `cur-open-ok` (`i8.clj:118`) runs on the oracle and the random drivers.
- **Partial lemmas** (`src/spindel/inv/i14.clj`):
  - `cur-open-of-run-scope` (:2625): an open run scope gives an open `cur-scope`; it needs no fuel
    argument, only `reach-run-sound`;
  - `rso` (:2648): an alive normal non-computation run has an open `:scope`;
  - `cur-open-of-rso` (:2651): `rso` for every run gives `cur-open-ok`;
  - `empty-subtree-keeps-run-scope` (:2695).

### Can the guard be removed without new invariant content? No.

Without the guard, T4 in a run whose `cur-scope` is closed creates a task owned by a closed scope, with
an alive run. That breaks I8 directly (`i8-closed-run-ok`, i8.clj:~110). So I8 can be proved without the
guard only if `inv` already implies that the guard would not fire. That implication is P10. Both
options need the same core: **`rso` as a step invariant.** Removing the guard costs a little more on top.

### Why `rso` should hold, so the design does not rest on a false claim

A run scope is created open by `add-run-scope` (:393). Its parent is the task's owner if that is a
scope, else 0 (`task-scope-parent`, :649). Computation runs get parent 0 (:853, :1184). A run scope is
closed only by `close-local` (`src/spindel/rule.clj:418`), over a `scope-subtree` (:331) whose root is
one of:
- an explicit scope (T16; `t-close-scope` refuses other kinds, engine.clj:2662);
- the root scope (T21);
- the retiring run's own scope (T13, `t13-retire-with-subtree`, rule.clj:531; that run is done).

So an alive normal run `r` whose scope lies in such a subtree, and is not its root, has a parent in the
subtree. That parent is the task's owner, so the task is owned in the subtree. Then `r` is in
`owned-runs` (`run-owned-by`, rule.clj:341), and the cascade kills it (`run-cancel-row`: act done, mode
unwinding, rule.clj:247). That is exactly how `i8-closed` repairs its escape list.

Three things can move a run scope:
- detach reparents the run scope together with the task (`detach-move`, engine.clj:2713);
- Rule R's `detach-task` only touches orphan owners, which cannot be scopes while the run scope exists
  (I1 parent and run-scope existence);
- scope deletion keeps the scope of a listed run (`empty-subtree-keeps-run-scope`).

Computation run scopes have parent 0, so only their own T13 closes them. The `in-comp` disjunct can
therefore be dropped, which keeps `comps` out of the new part's view.

### Design: a new part `run-scope-open`

Clauses, for every run `r` with `run-alive r` and mode normal:
- **(R1)** the scope row `(:scope r)` exists and is open. This is `rso` without `in-comp`.
- **(R2)** that row has kind `scope-run`, and its parent is the task owner when that owner is a scope,
  else 0.
- **(R3)** no other alive run has the same scope.

R2 and R3 make the T13 and T16 roots harmless: a T16 root is explicit, a T21 root has kind root, and the
T13 root is the retiring run's own scope.

Proof on the tree (`part!`/`restate!`), with I8 as the template:
- **Exempt form `run-scope-open-exempt xs`.**
  - break: `close-local` puts the violated runs in `xs`; they are a subset of `owned-runs`, by R2 and
    subtree soundness;
  - transport: each cancel job removes its run;
  - exit: the worklist empties (P4, `cascade-done-ok`, with `acts-parked`).
  This mirrors `i8-closed-cascade` and `i8-closed-cascade-done`.
- **Cells that need an argument** (about 8-10):
  - `run-ins` with `scope-ins` inside `add-run-scope`, deferred: one own proof;
  - `scope-upd` by `scope-close` (the break) and by `scope-set-parent` together with `task-set-owner` in
    `detach-move`, deferred: one own proof;
  - `task-upd` by `task-detach-row`;
  - `scope-del` (`remove-if-empty`, T13, T28);
  - `run-del`;
  - `filter-world`: Rule R keeps the scope of a kept alive run; reuse what `i1-runs` proves about run
    scopes;
  - `run-upd` sites only kill or cancel, which is vacuous.

  Companions: `acts-parked`, `i1-runs` and `i1-scopes`. I8 is not one.
- **P10 as a theorem:** `inv w`, `tok-run w st = some r` and `in-cleanup w st = false` give
  `cur-closed w st = false`. The proof uses `cur-open-of-run-scope` and "slice and normal imply alive"
  (`sn-one`, `inv/idle.clj:48`, in `i7-idle`).

**Option A: keep the guard and prove that it never fires.**
- Put the part in `inv` beside `i3` (`src/spindel/top.clj:36`). The chain is unchanged, and `inv-step`
  gets one more conjunct.
- Layer 2 needs a `bump` frame in `layer2/skip.clj`; its other operations go through `inv-step`.
- P10 becomes a theorem and `cur-open-ok` becomes a corollary.

**Option B: remove the guard.** Option A, plus:
- move the part into the chain as a link before `chain-to-i8-closed` (i8.clj:1971), and update the
  `-parts` projections that pass through it;
- in `i8-closed`'s table, replace `bshut-cur` with a lemma from the companion;
- drop `cur-closed` from `create-in-scope-refused`. The hand-written dispatchers keep splitting on
  `create-in-scope-refused`, so they change only where they unfold it: `bshut-cur`, `idle.clj:2262`,
  `quiet.clj:475`.

With B the model refuses nothing the spec allows.

### Estimate

- **Option A: 11 engineer-days (range 9-14), confidence low to medium.**

  | Work | Days |
  |---|---|
  | Part, exempt form and cascade (I8's took a large share of `i8.clj`'s 1994 lines) | 5 |
  | Cells and the 2 deferred own proofs | 3 |
  | R2 and R3 transport through T13, T28 and filter | 1.5 |
  | `inv`, layer 2, P10 theorem, docs | 1 |
  | Load iterations | 0.5 |

- **Option B: 3 more days** (chain insertion and projections, I8's table, guard removal).

**Main risk: an unlisted writer of scope parents, scope kinds, scope openness or task owners.** I checked
`engine.clj` and `rule.clj`. I did not check T28's local retirement or the layer-2 world edits line by
line, and either could break R2. Second risk: R2's parent clause needs the I1 parent fact
(`i1-scopes`) in the same step. If that fact is not available as a companion where the tree needs it,
R2 has to carry its own existence clause.

**Recommendation:** do A first. It closes P10 and removes the "model-only guard" caveat from I8's row.
Then do B as a separate PR once A's cascade argument has passed its gate.

## Item 10: the lexical cleanup steps T23-T26 in the inductions (estimate only)

Open-questions item 1. Paths are under `formal/`, line numbers at commit `d05d0c8e`. Nothing was run.

### Today

- **The step.** `LexicalItem` (`src/spindel/layer2/sys.clj:3157`) has five constructors: register,
  enter, wait, deliver and exit. `family-lexical-raw` (:3165) refuses in an unborn or retiring cell, then
  dispatches to the transitions in `engine.clj`:
  - `register-lexical-region` (:4132);
  - `t23-enter` (:4145);
  - `t24-await` (:4161), which takes the layer-2 admission as `owned : Bool`, computed by
    `family-cleanup-await` (sys.clj:3138);
  - `t25-complete` (:4184), via `dispatch-cleanup`;
  - `t26-finish` (:4210), which returns `LexicalExit` (an `Outcome` plus the exit route) and may write
    the world field `close-failures`.

  `sys-lexical-step` (:3175) runs that and then Rule R. Neither `Item` nor `SysReach`
  (`layer2/top.clj:53`) contains it.
- **The edits.** Each transition is one `run-upd`: by `run-fin-push` (register), by
  `run-boundary b held index` (:4128; enter, wait and deliver: it sets `slice := held`, the effect index
  and the head boundary) or by `run-fin-pop` (exit). T26 adds `set-close-failures`.
- **Proofs that exist.**
  - I9: `t23-preserves-i9`, `t24-preserves-i9`, `t25-preserves-i9`, `t26-preserves-i9` (for `t26-exit`
    only) and `lexical-i9-after-rule-r` (`inv.clj:3995-4061`).
  - Round facts: `lexical-head-preserves-round-facts` (`inv/i11.clj:742`).
  - I11a, conditional: `lexical-head-preserves-i11` (:779, which needs "alive or unwinding") and
    `lexical-exit-preserves-i11` (:793).
  - Others: `sealed-continuation-placement` (`cleanup.clj:84`) and `last-cleanup-slice-retirable`
    (`progress/measures.clj:1947`).
- **Missing.** There is no `well-formed-` lemma for any lexical transition (grep finds none), no
  `-refuse` lemma and no L4 clause.

### Design choice: `Item` constructors, not `SysReach` constructors

- **As `SysReach` constructors with `sinv` lemmas,** every part still has to be preserved by each lexical
  transition and Rule R. Because these are not `Item`s, `inv-step` does not apply. That route needs a
  second step theorem per part (about 30), one per chain link (13) and a lexical `inv`. It also covers
  only layer 2, not `reach-inv`.
- **As `Item` constructors,** the generic tree generates the per-part branches and both inductions cover
  them. The family admission becomes the item's `owned` field: layer-1 safety must hold for any value of
  it, and admission soundness stays with the family lemmas.

**Recommendation: `Item`s.** Five constructors, or four if `register` is merged into `finally-enter`:
`lex-register st region`, `lex-enter st body`, `lex-wait st world owned q`,
`lex-deliver world token failed` and `lex-exit st region failed value requested`. Their fields are the
first structured `Item` fields (`FinalizerBody`, `CleanupWait`, `CleanupToken` from `cleanup.clj:8-10`).

### Work, part by part

1. **Model and base proofs** (3-4 days).
   - Constructors and the `transition` branch. T26 uses `(:step (t26-finish …))`, and the exit route
     becomes a side function for the oracle.
   - `host-item` and `seal-item` false. `item-token-ok`: the run token for the stamp items; for
     `deliver`, the cleanup token (run, region, sequence), which needs a new L4 argument.
   - New base lemmas `well-formed-…` and `…-refuse` for all five.
   - The new primitive `set-close-failures` on the tree: `writes-` in `pres/frames.clj`, a base lemma, and
     cells. Parts declared with `defpart` get theirs generated; the others need explicit `nil` cells.
   - The 11 hand-written per-item proofs (listed in tier3-item8) need 5 branches each. `i9-transition`
     reuses the I9 lemmas above, plus new ones for register and the report. `i10-transition` needs D0
     lemmas: T25 sets the slice only when none is held, through `dispatch-cleanup`'s guard.
2. **The new run-row site `run-boundary`** (3 parameters, `site-gen`) (5-8 days).
   - A cell is free (`rfl`) where the part's run key ignores slice, effect index and finalizer heads:
     `run-key`, `rkr`, `i9-res-run-key`, `i10-current-run-key`, `ark`.
   - A real site proof is needed where the key reads them:
     - `acts-parked`/`acts-parked-exempt` (`good-row` reads the slice, `inv/acts.clj:44`);
     - `i7-idle` (`I7IdleRunKey` has slice and mode);
     - `slice-holder-ok`/`l2-measure` (`slice-ok`, `progress/measures.clj:115`);
     - `current-members` (whitelist `h3-run-ok` and its alive rule);
     - `inv-i10-slice` (the hand-written chain);
     - the round-facts parts, where `lexical-head-preserves-round-facts` becomes the site proofs under
       the "alive or unwinding" fact from the token.
   - About 8 parts.
   - `run-fin-push` and `run-fin-pop` are existing sites (`finally-enter`, `finally-exit`), but any
     `:ctx` they take must be passed from the new branches.
3. **A new run state needs its own invariant** (3-5 days). After T24 a run is waiting, slice-less, act
   active (or done), with no activation; `schedule-ok` excludes it (`sealed-wait`, engine.clj:1957,
   1961). T25 gives it the slice back. `acts-parked` at T25 needs "this run has no activation", and
   nothing in `inv` says that today. Add a clause or a small part: a run whose head boundary is
   `waiting` holds no slice, is not parked and has no activation. It has its own cells for
   `run-boundary`, T6/take/arm parking (they need a token, hence no waiting run) and the cancel cascade.
   L5 safety is not at risk: `quiescent` (`progress/measures.clj:1604`) requires every run parked or done,
   so a waiting active run makes the premise false.
4. **I11a** (1-2 days). I11a is in the chain (`chain-to-i11a`) and is re-established after Rule R from
   the round facts and the reserved root. Once items 2 and 3 hold, the conditional lexical I11a lemmas
   are either no longer needed or turn into the site proofs. The "alive or unwinding" premise comes from
   `run-valid` on the token.
5. **Layer 2** (2 days).
   - `cell-step` must refuse lexical items in an unborn cell, as `family-lexical-raw` does. The
     `SysReach` `step` constructor only requires `rpend = false`.
   - `LexicalItem` and `sys-lexical-step` either become a thin map to `Item`s or are deleted.
   - The family lemmas (admission, copied waiters, adapter) keep their statements.
6. **Oracle** (2-3 days). `lexical-step` (`test/spindel/oracle.clj:~824`) replays through
   `family-lexical-raw` and checks the exit route, `sealed-resume`, the request cut and ownership
   evidence (:~1067-1110). It must emit `Item`s, with `owned` from the same family evidence, and keep
   those checks as side computations. The structured fields need payload builders in `item-ctors`.
7. **Load and iteration** (2-3 days). The new branches add 5 × 29 generated branch lemmas plus H3's
   dispatcher; each restating part's step grows by about 10%.

### Estimate: 28 engineer-days (range 22-40), confidence low

**Main risks:**
- The waiting-run state (item 3) may need clauses in more parts than `acts-parked`. Each part that reads
  the slice has only seen the slice taken by `t-schedule` and released at park or complete.
- Structured `Item` fields are untested in the tree's branch extraction and in the oracle's constructor
  table.
- `t26-finish`'s report and exit route do not fit `Outcome`.

This is a separate milestone, after items 8 and 9. Doing item 9 first is cheaper, because it fixes how
parts treat run scopes before cleanup runs add a new run state.

## Item 11: G5 against what is proved

Open-questions item 5. Paths are under `formal/` unless they start with `docs/`. Line numbers are at
commit `d05d0c8e`. That commit added `formal/STATUS.md`, which already says in its G5 row that "the
gate's wording claims more than is proved". This note gives the classification and the two ways out.
Nothing was run.

**Spec text** (`docs/engine-spec.md:482-485`): "Safety (I1–I13, L1, L4 and the safety half of L5) is a
proof gate in ansatz over opaque continuations (§7, §11). §11.3 lists the separate proofs for the
modelled Z#66 slice 1 transitions."

### What "proved" can mean here

- **Layer 1.** `reach-inv` (`src/spindel/top.clj:77`) says every world in `WorldReach` (empty world, then
  `world-step` by any `Item`) satisfies `inv` (:36):
  `chain ∧ i5-seen ∧ inv-i9 ∧ inv-i10-slice ∧ i3`.
  The spec readings are `step-…-total` theorems from `chain w`, so they hold after every step from a
  reachable world. The empty world is covered by evaluation, but no `reach-lit-*` corollary is packaged.
- **Layer 2.** `sys-reach-inv` (`layer2/top.clj:95`) gives `inv` for every live world of a system in
  `SysReach` (:53).

Four conditions cut across every row below:
1. **Transition set.** T23-T26 (`LexicalItem`, `layer2/sys.clj:3157`) and T27 (`rerun.clj:22`) are not
   `Item`s. Neither induction says anything about worlds after them (items 8 and 10).
2. **`SysReach` premises.** Fresh ids, "not released" on fork, `family-enumerated` and
   `owner-installable` are assumptions about the engine, checked only by the oracle.
3. **Model-only guard.** `cur-closed` (`engine.clj:2918`) refuses T1 and T4 in a closed current scope;
   P10 is open (item 9).
4. **Accepted steps only.** `step-i4-p3`, `step-l1-*` and `step-i3` are stated for accepted steps.
   This is harmless: a refused step returns its input world (`step-refuse`).

### Classification of the gate's items

| Item | Status | Basis, and what is missing |
|---|---|---|
| I1 | proved | `step-lit-i1-total`, `step-lit-i1-scope-total`, `step-lit-i1-owners-total`; under the model readings Z#23, Z#25 and Z#26 |
| I2 | partial | Edge references (`well-formed`) and the member edges of current computation runs (`step-chain`). Open: basis validity across raw edits and provisional demotions; members of task runs and stale computation runs |
| I3 | proved | `i3` is in `inv`. Roots 5 and 6 are vacuous in layer 1 (open-questions 3) |
| I4 | proved in substance | Cleanup half `r3-ok` in `inv`; first half `step-i4-p3` (accepted steps, from `chain-start`). Missing only a `reach-*` corollary |
| I5 | proved | `step-i5-wait`, `step-lit-i5-dep-final-total`, `step-i5-seen-total` |
| I6 | partial | `sealed-continuation-placement` (`cleanup.clj:84`) at the cleanup boundary. No world predicate states placement; host code is outside the model |
| I7 | partial | Empty basis, and no run, adoption or outgoing edge on an idle computation; no incoming dep edge (I14). Open: incoming wait and observe edges |
| I8 | proved, under an assumption | `step-lit-i8-total` (`inv/i8.clj:1990`), resting on `cur-closed` (P10 open) |
| I9 | proved for `Item` steps | `step-i9`, `step-lit-i9-res-total`, `step-edge-kinds`. Lexical steps: separate lemmas only |
| I10 | proved | `step-lit-i10-current-total`, `alive-run-latest-i10-comp`, `step-lit-i10-task-total`, `step-i10-slice` |
| I11a | proved for `Item` steps | `step-i11a-total`. Lexical lemmas are conditional and outside the induction |
| I11b | not provable as decided | Census gate by design (spec §12) |
| I12 | safety half proved | Rank order (`step-ranks`) and the exact cycle precheck are proved. Open: that the raise budget suffices (a spurious refusal is a fidelity or liveness question, not a safety one) and that the model's refusal is the engine's `::cycle` |
| I13 | proved as guard lemmas | `t9-computation-wait-live`, `i13-fire-dep-live`, `i13-complete-stale`. Slot fills check `deb-avail` (`step.clj:456`) by construction, without a named lemma. I did not check that every delivery path from a computation is covered |
| L1 | proved | `step-l1-total`, `step-l1-comp-total`, `step-l1-run-total` |
| L4 | proved | `step-l4` (`engine.clj:4042`), for `Item`s. T25's cleanup token has no L4 statement |
| L5, safety half | proved as the spec states it | `l5-safety-total` (`inv/members/step.clj:926`), with the third disjunct (a parked task that is not blocked). The spec itself says the cyclic-wait refinement is open |

Note: spec §11.2 says "the oracle checks empty bases" for I7, but `step-lit-i7-basis-total` proves
empty bases. §11.2 is stale on that point.

### Option (a): narrow G5 to what is proved

Replace `docs/engine-spec.md:483-485` (the first bullet of G5) with:

```
- Safety is a proof gate in ansatz over opaque continuations (§7, §11)
  for the transitions modelled as `Item`s of the one-world step, and for
  the layer-2 operations of `SysReach`. Every world reachable by them
  satisfies the model's invariant `inv`, and every reachable system
  satisfies `sysinv`. The layer-2 results assume the premises of
  `SysReach`, which differential testing checks. Proved for these worlds:
  I1, I3, I4, I5, I9, I10, I11a, I14, I12's rank order, I13 as guard
  theorems of T9 and T12, L1, L4 and the safety half of L5 as stated in
  §6. I8 is proved for a model that refuses a creation in a closed
  current scope (`cur-closed`); that this refusal never fires (P10) is
  open. Partial: I2, I6 and I7 (`formal/STATUS.md` names the open
  clauses). I11b is a census gate (§12), not a proof. Outside both
  inductions: the rerun write T27 and the lexical cleanup transitions
  T23–T26, which have separate per-transition proofs (§11.3).
```

The other two bullets stay. Also bring §11.2 in line with this: drop "I8" from "Covered by `inv`", or
qualify it, and fix the I7 sentence.

### Option (b): close G5 as written

| # | Work | Estimate |
|---|---|---|
| 1 | T27 as an `Item` (tier3-item8) | 6 days (5-9), medium confidence |
| 2 | P10 as a theorem (tier3-item9, option A); removing the guard (option B) | 11 days (9-14); B +3 days; low to medium confidence |
| 3 | T23-T26 as `Item`s (tier3-item10) | 28 days (22-40), low confidence |
| 4 | I2: basis validity across raw edits and provisional demotions; extend h-mem2 (`current-members`, the largest part) to task runs and stale computation runs | 15-25 days, low confidence (not analysed in depth) |
| 5 | I7: no incoming wait or observe edge on an idle computation. A clause in `i7-idle` with Rule R demotion cells | 3-6 days, low confidence (not analysed in depth) |
| 6 | I6: a placement predicate over the model's continuation fields (activations, dep-edge conts, finalizer boundaries, slice) and its preservation; or declare it structural in the spec | 2-4 days, or 0.5 day for the wording |
| 7 | I12: sufficiency of the raise budget (from `raise-fuel-length`, `progress/casc.clj:1073`) | 3-6 days, low confidence |
| 8 | I13: named lemma for the `deb-avail` fills; check the observe and T22 deliveries | 1-3 days |
| 9 | `reach-*` corollaries for the literal readings, I4 and L1 | 1 day |
| 10 | I11b | Cannot be closed by proof under the §12 decision. Even under (b), G5 must exclude it |
| 11 | `SysReach` premises | Not provable in the model (engine contract). G5 must name them under either option |

Mention only, out of scope: I15's universal preservation, and proof automation.

**Total for (b):** about 70-100 engineer-days. Even then G5 needs the wording changes in rows 10 and 11.

### Recommendation

Adopt **(a) now**: the gate as written cannot be met, because of I11b and the engine premises. Then
schedule (b)1 and (b)2 (about 17-20 days, plus 3 to remove the guard). They remove the two caveats that
matter most: T27 is central to foerster, and I8 currently rests on a model-only refusal. Each one that
lands shortens the "outside" and "under an assumption" clauses of the new wording. Keep (b)3 (lexical
steps) and (b)4 (I2) as separate milestones, with their own design review.

## F1: allocator skips in the oracle's family replay

**Closed 2026-12-01** (branch `formal/kind2-proofs`): `inv-bump` (`top.clj`) from the per-part lemmas of
`spindel.skip` (moved from `spindel.layer2.skip`); `WorldReach.skip` and `SysReach.skip` (`sys-skip`, no
premise: a pending fork-local retirement's `rworld` moves with the skip, so `rinv` holds). Every part not
in `chain-to-marks-waiting` had a generated `bump` cell already, so no new part lemma was needed. The design
below is kept as written.

The engine draws a family's ids from one allocator; the oracle raises a world's `next-id` between items
(`skip-to`, iterated `bump`, `test/spindel/oracle.clj`), which neither `WorldReach` nor `SysReach`
contains. `spindel.layer2.skip` proves only `chain-to-marks-waiting` stable under `bump`. Measured in a
REPL: `inv-i9`, `inv-i10-slice` and `i3` are unchanged by `bump` (`rfl`); `i5-seen` is not (it reads the
allocator through `well-formed`), nor are `alive-run-latest` and, by their key lists, `edge-kinds` and
`current-members` (monotone in `next-id`, like the parts `skip` already handles).

Design: `inv-bump : inv w → inv (bump w)` from the existing `chain-to-marks-waiting-skip` plus monotone
lemmas for `alive-run-latest`, `edge-kinds`, `current-members` and `i5-seen`; then a `skip` constructor in
`WorldReach` (reach-inv gets one case) and `sys-skip k` in `SysReach` (`sinv` by `inv-bump`; `cinv`,
`qsinv`, `jinv`, `rinv` for a world whose only change is `next-id`; `rinv` needs `rpend = false` as for
every other world edit). Estimate: 1 day (0.5–2), confidence medium; the risk is `current-members`, the
largest part, if its key lists read `next-id` in more than one place. A headline change (the
reachability relations gain a constructor), so it waits for sign-off.
