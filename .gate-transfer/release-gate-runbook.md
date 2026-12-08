# spindel 0.2 release gate: runbook (release checklist row 6)

Status: prepared 2026-12-07. Every lane was smoke-tested on engine-v2 5cf3670b, and every lane passed except (f), whose downstream fails to load (see "Open points"). Not yet run at full depth.

Row 6 asks for an integrated release gate on ONE SHA:
- the JVM and CLJS suites;
- formal;
- 10k generated-oracle runs (default and cycle pools, plus determinism);
- the dvergr and foerster suites pinned to that SHA;
- A/B perf against the last baseline.

Rows 3d and 29 add two more: the explorer and the host model at full depth, and formal once with the proof cache fully off.

## Layout

Scripts live in `~/Development/spindel-gate/.internal/gate/`, which is gitignored in the `spindel-gate` worktree:

| Script | Lane |
|---|---|
| `lib.sh` | Shared helpers: SHA resolution, worktrees, `step` (slot.sh + timeout + GNU time) |
| `lane-a-jvm.sh <sha>` | (a) JVM suite, taint control, rule-r suite |
| `lane-b-cljs.sh <sha>` | (b) CLJS suite, ABI build, node lifetime GC |
| `lane-c-formal.sh <sha>` | (c) `formal` tests with the proof cache off |
| `lane-d-oracle.sh <sha> [default\|default-det\|cycle\|cycle-det\|router\|savepoint\|families\|all] [k/N]` | (d) generated oracle: 10k per row-6 configuration, 2k for router/savepoint/families; optionally sharded |
| `lane-e-explore.sh <sha> [host-sha]` | (e) Scheduling explorer at release depth, host model (default 5155cb87) |
| `lane-f-downstream.sh <sha> [dvergr-rev] [foerster-rev]` | (f) dvergr and foerster suites against the SHA |
| `lane-g-perf.sh <sha> [base-sha]` | (g) A/B perf against 298d86cb, interleaved base/cand/base2/cand2 |
| `compare-engine.clj` | (g) Engine-row comparison with the 3% guard (bb) |
| `compare-missionary.clj` | (g) G4 report: paired spindel/missionary-cp ratios, warm gated against ≤10× (NEEDS-DECISION), cold and particle report-only (bb) |
| `probe-lifecycle.sh` | One-off: the lifecycle kinds warm on 5cf3670b, JVM only |

Each lane works the same way:
- **SHA.** It resolves the SHA, fetching origin first, and refuses an unknown commit.
- **Worktree.** It runs in a detached worktree of its own at that SHA: `wt/<sha8>-<lane>`. dvergr and foerster get their own worktrees in their own repositories. The lane refuses an existing worktree whose HEAD differs from the SHA or that has tracked changes. It never touches `~/Development/spindel`, `~/Development/dvergr`, `~/Development/foerster`, or any main branch.
- **JVMs.** Every JVM runs through `spindel-work/bin/slot.sh`, which gives memory-budget admission. Each is started as `JAVA_CMD=/usr/lib/jvm/java-25-openjdk-amd64/bin/java`, with that JDK first on PATH (shadow-cljs calls `java`). It is given an explicit heap and runs under a hard `timeout -k 60`. The timeout starts after admission.
- **Output.** Results go to `runs/<sha8>-<full|smoke>/<lane>/`:
  - `<step>.log`: the header, the command, the output, and an end line with rc, wall time and peak RSS.
  - `<step>.status`: the exit code.
  - `<step>.time`: GNU `time -v`.
  - `summary.txt`.
  - `lane.info`: the SHA, the mode, start and end times, and the JDK.
  - `lane.status`: 0 only if every step passed. The script's exit code is the same.
- **Smoke mode.** `SMOKE=1` runs the lane's trivial subset into `runs/<sha8>-smoke/`.

Start every lane with the Bash tool's `run_in_background` (not nohup), e.g. `cd ~/Development/spindel-gate/.internal/gate && ./lane-a-jvm.sh <sha>`. Pass the same full SHA to every lane. Afterwards:
- Check every result with `cat runs/<sha8>-full/*/lane.status`. Each must be 0.
- Remove the gate worktrees with `git worktree remove` once the logs are kept. dvergr and foerster worktrees are removed from their own repositories.

## Lanes

### (a) JVM: `lane-a-jvm.sh`
Mirrors CI's `tools/unittest` and `unittest-rule-r` jobs. Heap is 1 GB, as on CircleCI medium.
1. `clojure -J-Xmx1g -M:test`. `:test` main-opts exclude `:gap` and `:taint`.
2. `clojure -J-Xmx1g -X:test :nses '[org.replikativ.spindel.tests.sched-explore-test]' :includes '[:taint]'`. This runs the taint control `abort-taints-only-when-something-survives` in its own JVM. Running `-X:test` over the whole suite gives false `:explorer-tainted` failures.
3. `clojure -J-Xmx1g -J-Dspindel.verify.rule-r=true -M:test`.

Smoke: `-n org.replikativ.spindel.tests.router-cljc-test` for steps 1 and 3; the taint step runs in full.

### (b) CLJS: `lane-b-cljs.sh`
1. `npm ci`.
2. `bin/run-cljstests`: shadow-cljs `release ci`, then node. It requires the "Ran N tests" summary. shadow's JVM is capped with `JAVA_TOOL_OPTIONS=-Xmx2g`.
3. `bin/run-abi-cljs`: the reference check, then the cljs.main `:advanced` ABI consumer. The lane also fails if the ABI log contains `no longer fn` (row 21).
4. `bin/run-lifetime-gc`: cljs.main `:simple`, run with `node --expose-gc`.

The lane is cheap, so the smoke runs all of it.

### (c) Formal, proof cache off: `lane-c-formal.sh`
Runs `cd formal && env -u ANSATZ_PROOF_CACHE clojure -J-Xmx1g -J-Dansatz.proof-cache= -M:test`. The switch is `ansatz.proof-cache/*dir* = (not-empty (or (System/getProperty "ansatz.proof-cache") (System/getenv "ANSATZ_PROOF_CACHE")))`. CI (#460) turns the cache on with `ANSATZ_PROOF_CACHE: /home/circleci/proof-cache` on the formal-proofs and formal jobs. Unsetting the variable and setting the property empty keeps it off either way. So every proof is checked from its tactics, together with every formal test, `kernel-replay-test` included, in one JVM.

Smoke: `-n spindel.completion.quiet-world-test`.

### (d) Generated oracle: `lane-d-oracle.sh`
Runs `formal -M:oracle` (`spindel.oracle.generated`) with heap 1 GB, `-Xss16m` and `-Dspindel.check-writes=true` (from the alias). The seed is 20261129, offset 0 and size 4, which are the defaults. There are four configurations. Each configuration (or each shard of one) is a sub-lane with its own JVM and worktree, so they can run in parallel:

| Config | Options |
|---|---|
| default | `{:offset 0 :count 10000 :seconds 43200}` |
| default-det | `{:determinism? true :offset 0 :count 10000 :seconds 43200}` |
| cycle | `{:pool :cycle :offset 0 :count 10000 :seconds 43200}` |
| cycle-det | `{:pool :cycle :determinism? true :offset 0 :count 10000 :seconds 43200}` |
| router | `{:pool :router :offset 0 :count 2000 :seconds 43200}` |
| savepoint | `{:pool :savepoint :offset 0 :count 2000 :seconds 43200}` |
| families | `{:families? true :offset 0 :count 2000 :seconds 43200}` |

The first four are row 6's. The 2k runs of router, savepoint and families were added by decision (2026-12-07), because the router and savepoint surfaces are new this campaign.

`:seconds` is the run's internal budget. The default is 4800 s, far below a 10k default-pool run, and running out ends with `:time-budget` and exit 1. So it is set to 12 h, with the hard timeout at 12.5 h. Progress prints every 250 programs with `:programs-per-second`.

**Sharding.** A program depends only on `(seed, offset + i)`. So the third argument `k/N` runs `:offset k·10000/N :count 10000/N`, and the N shards together check exactly the 10,000 programs of one run. For example, `lane-d-oracle.sh <sha> default 0/2` and `… default 1/2` run as sub-lanes `d-oracle-default-0-of-2` and `-1-of-2`.

**Rates** from earlier local runs of 250 programs:
- default pool: 0.64–0.89 programs/s, so 10k takes 3.1–4.3 h in one JVM;
- determinism: 3.0–7.4 programs/s, so 25–55 min.

The cycle pool has no long local run on record, so assume it is like default. The 10-program smokes are dominated by JIT, but they rank the pools: default 0.51, cycle 0.78, savepoint 0.50, **router 0.087** and **families 0.093** programs/s. Scaled by the default pool's smoke-to-steady factor (1.25–1.75), the 2k runs take:
- savepoint: about 40–60 min;
- router and families: about **3.5–5 h each in one JVM**, so shard them in 2.

Failures are written to `formal/test/spindel/oracle/failures/` in the lane worktree. Never commit them.

`:fork-write?` is not in the lane; CI runs it at small counts.

Smoke: `:count 10` per configuration.

### (e) Explorer and host model, full depth: `lane-e-explore.sh`

**Explorer.** Runs `clojure -J-Xmx1g -J-Dspindel.sched.bound=2 -J-Dspindel.sched.pct=5000 -J-Dspindel.sched.minutes=40 -M:test -n org.replikativ.spindel.tests.sched-explore-test` in its own JVM. That is the release setting from the test namespace's docstring and the #454 gate run. The lane fails if:
- a `sched` line is not `clean`, or
- a DFS reports `exhausted false`. This criterion is mine; the prior full-depth run had all 36 scenarios exhausted.

**Host model.** It lives in `formal/host` on branch `design/host-protocol-model`. That branch is not on engine-v2, and doesn't need to be: the host model is an abstract model with no spindel dependency, so it is correctly pinned to its own commit. The pin is the second argument, default **5155cb87**: 8e97c409 plus the random-walk deftest, pushed 2026-12-07.

The lane runs every deftest of `spindel.host.model-test`:
- the exhaustive BFS checks, including `^:slow completion`;
- `^:slow two-world-release-random-walks`. This is the random walk from 761848c0, recovered exactly from the session that ran it: `sc-two` plus a third thread releasing A, at budget 2, on 2 and unbounded workers, seed 7. It runs at `-Dspindel.host.walk-runs=100000` walks per configuration. 10k walks took 16 s, so 100k should take about 2–3 min.

Smoke:
- Explorer: `lanes-is-clean` at bound 1, 20 PCT runs, 2 minutes.
- Host model: `current-design-is-clean`, plus the random walks at 1000.

### (f) dvergr and foerster against the SHA: `lane-f-downstream.sh`
Both repositories pin spindel by `:git/sha` in `deps.edn`:
- dvergr engine-v2 (4f96364f): 8ec4f007, with `:exclusions [org.replikativ/yggdrasil]`. It pins foerster at f3891b1e, which excludes spindel.
- foerster engine-v2 (f3891b1e): 1a41ce5a.

The lane leaves their `deps.edn` untouched:
- It adds `-Sdeps '{:aliases {:gate {:override-deps {org.replikativ/spindel {:local/root "<lane worktree at SHA>" …}}}}}'` and runs `-M:test:gate`. `:override-deps` also replaces top-level deps. `:local/root` means the SHA need not be pushed.
- A classpath check (`-Spath -A:test:gate`) refuses the run unless `<worktree>/src` is on the classpath and no other spindel (gitlib or jar) is. The classpath is saved as `<repo>-classpath.txt`.

Commands:
- dvergr: `clojure -J-Xmx3200m -M:test:gate`. This is kaocha, with the `:test` alias's own 3200m and its tests.edn skip-meta (`:integration :security-open :census`).
- foerster: `clojure -J-Xmx3g -M:test:gate` (cognitect).

Smoke: dvergr `--focus dvergr.resource.world-test`, foerster `-n org.replikativ.foerster.dist-test`.

Pass the merged revisions of the downstream API migrations as the second and third arguments, the dvergr and foerster revisions (see Decisions).

### (g) A/B performance: `lane-g-perf.sh <sha> [base-sha]`
The protocol is the 0.2 A/B protocol (`spindel-0.2-api-cut.md`):
- base vs candidate;
- OpenJDK 25.0.5;
- load < 4;
- admission through jvm-budget;
- repeated samples with allocation;
- a 3% per-workload guard.

It uses the interleaving of `spindel-work/bench/pr9/ab.sh`: arms base, cand, base2, cand2. Each arm starts only when the 1-minute load is < 3.5 and the 5-minute load is < 4. The lane gives up after waiting an hour.

Rows per arm:
- **engine:** `bin/engine-baseline engine <arm>`, with the harness taken from the candidate so the driver and workload are identical. `compare-engine.clj` compares the engine rows: per workload the median ops/s in each pair, and the mean change. A workload whose mean change is below −3% is flagged `SLOWER`.
- **incremental:** `incremental-bench`.
- **missionary (G4 protocol, user decision 2026-11-30):** this runs once per side (base, then candidate) after the four arms, not per arm. It follows `spindel-v2-g4/.internal/g4-warm/run-g4-warm.sh`:
  - 6 trials per platform (JVM, and node `:advanced` via `-M:bench:bench-js`), one process per trial, AB/BA order by trial index;
  - 10,000 measured updates per engine, spindel and missionary-cp;
  - **warm** = 100,000 warmup, the gated phase;
  - **cold** = 10,000 warmup, report-only.

  Each process waits for load < 4.

  Kinds: the G4 set (fanout, chain, diamond, fanin, switch, switch-reactive, child, `l0`, `task-await`), plus `task-in-task` (added 2026-11-30 for this bound), all gated. `particle` (fork/savepoint resume) is report-only.

  Warm node timing runs with `SPINDEL_COMPARE_SLICE_MS=none`, as G4 rev 2; `NODE_SLICE=default` keeps the slice. **This conflicts** with the harness docstring, which says "timing runs keep the default"; confirm which applies.

  `compare-missionary.clj` reports:
  - per side, phase, platform and kind, the median (min–max) of the per-trial paired ratio spindel/missionary-cp, for time (ns/update) and allocation (bytes/update where reported);
  - whether checksums and deliveries matched in all 6 trials;
  - the spindel warm ns/update change from base to candidate.

  It marks rows as follows:
  - a warm gated kind over 10× is **NEEDS-DECISION**, which the maintainer takes to the user;
  - a gated kind without 6 complete, matching trials is **INCOMPLETE**;
  - cold rows and particle are `report`.
- **multiverse:** `256 5 42`, `concurrent 128 8 16` and `history`, the weekly CI rows at 512m.

The incremental and multiverse logs are compared by hand, as in earlier A/B PRs.

**Flagged rows are not automatic failures.** Engine rows slower than −3% and missionary NEEDS-DECISION rows are listed in `summary.txt`, `engine-compare.txt` and `missionary.txt`. The maintainer accepts or rejects each one with its cause, because #444–#469 deliberately added correctness work. The lane itself fails only if a step fails or the load never allows a run.

The base is **298d86cb** (#450 merge, 2026-12-06), the base of the last accepted A/B (`spindel-work/bench/pr9/ab.sh`).
- Since then, `missionary_comparison.cljc` changed only in its verification path: row census and `publication-phase`. Each arm runs its own copy.
- `dev/scripts/weekly-perf`, `bin/engine-baseline`, `incremental_bench.cljc` and `bench/multiverse` are unchanged.
- The inference row (`bin/engine-baseline inference`) is skipped until the weekly job's Foerster pin is bumped.

Run lane (g) **alone**, after the other lanes.

Smoke: one `incremental-bench` on the candidate at 2000/2000, only if load < 4 within 5 minutes. Otherwise it is recorded as skipped, with status 75.

## Runtime and memory estimates (full depth)

Wall times are local estimates from the sources listed. Peak RSS is per JVM. Heap is what slot.sh admits.

| Lane | Steps | Wall (est.) | Heap / peak RSS | Source of the estimate |
|---|---|---|---|---|
| (a) | test, taint, rule-r | 25–40 min | 1 GB / ~1.5 GB each, sequential | CI 8 + 9 min on medium; smoke |
| (b) | npm, cljs, abi, gc | ~6–10 min | shadow 2 GB / 2.1 GB; cljs.main 1 GB / 0.6–0.8 GB | smoke = full lane: 2:32 + 1:39 + 1:00 |
| (c) | formal no cache | 25–40 min | 1 GB / ~1.7 GB (smoke 1685 MB) | #460: proofs 568–619 s from tactics, ~16 min single CI job; the smoke (one ns, its proofs from tactics) took 8.7 min under load 10 |
| (d) | 4 × 10k + 3 × 2k | default and cycle 3–4.5 h each unsharded (≈2–2.5 h as 2 shards); det 25–55 min each; router and families 3.5–5 h each unsharded (≈2–2.5 h as 2 shards); savepoint 40–60 min. In all about 13–18 oracle-JVM-hours | 1 GB / ~0.9–1.5 GB each (smoke 810–900 MB) | local 250-program runs (spindel-core-fixes, spindel-drift) |
| (e) | explorer + host | 75–90 min + host model ~5–15 min (BFS checks plus 2 × 100k walks) | 1 GB / ~1.5 GB; host 2 GB | #454 full-depth run b2c9d6f9: 36 scenarios, 72 min summed |
| (f) | dvergr, foerster | 50–90 min + 10–15 min | 3.2 GB / ~4 GB; 3 GB / ~3.5 GB | local dvergr full runs 47–89 min (kaocha profile); foerster suite ~9 min |
| (g) | 4 A/B arms + G4 on base and candidate | ~70–90 min of arms, plus about 2 × 20–30 min of G4 trials (JVM trials ~25 s, node ~65 s, 24 processes per side) | 1 GB / 512 MB | per arm ~15–20 min |

## Parallel plan within the memory budget

jvm-budget admits a JVM when two things hold:
- the running declared heaps plus its own fit 16 GB;
- MemAvailable, minus the growth still ahead of running JVMs, is ≥ max(4 GB, heap + 1.5 GB).

On this 30 GB host shared with other sessions, MemAvailable has been 7–8 GB. In practice that admits about 3–4 concurrent 1 GB JVMs, or one 3.2 GB dvergr with one or two 1 GB JVMs. With 8 cores, CPU allows about 5–6 busy JVMs.

The explorer's DFS and PCT phases run against a 40-minute deadline per scenario, so it should not share the machine with more than about 3 other busy JVMs. Otherwise a DFS can stop unexhausted and fail the lane.

1. **Wave 1: the oracle, plus the lanes that need no quiet machine (≈4–5 h).** Start these together; jvm-budget admits about 4 at a time and queues the rest:
   - `lane-d-oracle.sh <sha>` with `default 0/2`, `default 1/2`, `cycle 0/2`, `cycle 1/2`, `router 0/2`, `router 1/2`, `families 0/2`, `families 1/2`, `savepoint`, `default-det` and `cycle-det`: 11 sub-lanes of 1 GB each;
   - `lane-c-formal.sh` and `lane-a-jvm.sh`.
2. **Wave 2 (≈1.5 h), once the oracle has at most about 3 JVMs left.** Run `lane-e-explore.sh`, `lane-b-cljs.sh` and `lane-f-downstream.sh`. The explorer's 40-minute per-scenario deadlines need low CPU contention. dvergr's 3.2 GB starts once MemAvailable allows.
3. **Wave 3, alone (≈2–2.5 h).** Run `lane-g-perf.sh <sha>` (base 298d86cb). The machine must be otherwise quiet (load < 4), with every gate JVM stopped.

Expected total: **about 6–7 h for waves 1–2, then 2–2.5 h for g, so 8–9.5 h end to end.** The oracle work, 13–18 JVM-hours at about 4 concurrent JVMs, is the long pole. If MemAvailable is ≥ 12 GB at the start, admission runs 6 or more JVMs and wave 1 shortens to about 3 h.

## Decisions (coordinator, 2026-12-07)

1. **(f) downstream.** On 5cf3670b, dvergr engine-v2 (4f96364f) fails to load. Its Foerster pin f3891b1e (also foerster engine-v2 HEAD) calls `spindel/cancelled-ex`, which aa95a104 ("refactor!: hide non-public names from sp") removed from the facade:

   ```
   No such var: spindel/cancelled-ex at org/replikativ/foerster/runtime/lifetime.cljc:39
   ```

   The facade agent is migrating foerster, then dvergr engine-v2, to the final API, and is bumping the weekly perf job's Foerster pin. Lane (f) takes their merged revisions as arguments; nothing else changes in the lane.
2. **(g) base 298d86cb**, the 3% guard kept. Flagged rows are listed, not failed, and the maintainer accepts or rejects each with its cause. The missionary-cp ratio is reported as an absolute number against ≤10×. The inference row is skipped until the weekly pin is bumped.
3. **(e) host model** pinned to its own commit, correct because it has no spindel dependency. The 761848c0 random walk is now the `^:slow` deftest `two-world-release-random-walks` on `design/host-protocol-model`, at 5155cb87. The lane runs it at 100k walks per configuration.
4. **(d) scope.** Default and cycle (plus determinism) at 10k, as row 6 asks. `:router`, `:savepoint` and `:families?` at 2k each.
5. **Timing.** Nothing runs at full depth until #467 and the downstream migrations land. Then every lane runs on one SHA.

6. **Missionary bound (2026-12-07).** The ≤10× bound covers the lifecycle kinds; `task-in-task` was added in the 2026-11-30 round to measure exactly this. Lane (g) gates on the G4 warm protocol, described in its section above. A warm kind over 10× is NEEDS-DECISION, not a failure.

## Smoke results (5cf3670b, 2026-12-07)

Run with `SMOKE=1`; logs are in `~/Development/spindel-gate/.internal/gate/runs/5cf3670b-smoke/`. Two chains ran in parallel under host load 5–15 from other sessions.

| Lane | Subset | Result | Wall / peak RSS |
|---|---|---|---|
| a | router-cljc-test (8 tests, 31 assertions) ×2 + the taint control (1 test, 7 assertions) | pass | 19–26 s each / 0.43 GB |
| b | full lane | pass: cljs suite, `ABI OK 25 bodies` and no `no longer fn`, lifetime GC | 2:32 / 2.1 GB; 1:39 / 0.8 GB; 1:00 / 0.6 GB |
| c | quiet-world-test, proof cache off (3 tests, 68 assertions) | pass | 8:42 / 1.7 GB |
| d | 7 configurations × 10 programs | all `:pass` | 1:24–3:28 / 0.8–1.1 GB each (router 3:28, families about 2:30) |
| e | explorer `lanes-is-clean` (bound 1, 20 PCT); host model at 5155cb87, `current-design-is-clean` plus the random walks at 1000 (2 tests, 8 assertions); separately, 10k walks took 16 s | pass | 0:28 / 0.46 GB; 0:54 / 0.96 GB |
| f | dvergr `dvergr.resource.world-test`; foerster `dist-test` (9 tests, 111 assertions) | dvergr **fail** (the load error above); foerster pass. The classpath check confirmed spindel from the lane worktree for both. | 1:28 / 2.0 GB; 0:18 / 0.5 GB |
| g | one incremental-bench at 2000/2000, run once load fell below 4 (the first attempt was skipped at load 10) | pass: track-fanout 54.6 µs/update, incremental 45.2 µs/update | 0:15 / 0.44 GB |

`compare-engine.clj` was checked separately, with no JVM, on CI job 9163's engine rows: identical arms give 0 flagged, and a synthetic −10.5 % case is flagged `SLOWER`. The CI rows show a wide spread between repeats, for example 7.8k–35k ops/s for `:fork 128`. A 3 % guard on medians can therefore flag noise, and a flagged row should be re-run before it is read as a regression.

- Decision (2026-12-07): Node warm timing follows G4 rev 2 (`SPINDEL_COMPARE_SLICE_MS=none`), the accepted gating protocol. The harness docstring's "timing runs keep the default" is the harness default, not the gate's setting.
- Early probe (invalid, load rose 3.6 → 6.2 during the trial): warm JVM l0 15.1×, task-await 12.2×, task-in-task 9.2×. If a quiet run confirms this, the user decides on the lifecycle bound.
