# Multiverse Bench

How much does it cost to fork a running world, evaluate an alternative,
publish its changes, and clean up? The first workload searches a maze of
timed gates. Every candidate gets a seeded gate schedule and finds a shortest
route under that schedule. The [browser example](../../examples/README.md#multiverse-bench)
and the JVM runner use the same model and solver.

## Adopt one candidate

Each round forks the same parent world into a cohort of candidates. Each
candidate reads the inherited gate signals, changes its own schedule and
computes a route. The first candidate with the fewest turns wins. Spindel
publishes its edits, the losers are discarded, and the next round forks the
adopted state. This is a harness for isolated, seeded experiments. Dvergr
measures whole agent workflows on top of that runtime. Here the unit of work
is one schedule evaluated by a sequential JVM driver.

From the repository root:

```sh
clojure -J-Xms512m -J-Xmx512m -J-XX:+UseG1GC -M:multiverse showcase 256 3000 42 > showcase.csv
python3 bench/multiverse/render.py showcase.csv showcase.gif
```

The arguments are candidates per round, measured rounds, and initial seed.
The renderer uses Pillow and DejaVu Sans. The runner builds a pure-solver
reference for all 3,125 schedules and warms up for three rounds before
recording. Inside the measurement it checks every inherited basis and
computed route, isolation before adoption, the parent's resulting state,
and one completion callback per child before admitting the next round.
Setup of the measured parent and its final release are included.

The CSV samples a monotonic clock roughly every 50 ms. Throughput counts an
entire cohort once its winner is adopted and all children have completed.
The graphic displays that rate over a trailing second. Live children are
opened minus completed, and `awaiting_close` counts children for which
publication or discard has started and completion is pending. Sub-sample
peaks can be missed. Heap is JVM-wide used memory. GC ticks mark sampling
intervals in which collector-reported aggregate collection time increased.
The run requests no explicit GC. For questions about retained history, use
the separate experiment below.

### Recorded example

The [README animation](sample/showcase.gif) replays [this CSV](sample/showcase.csv)
at 6× speed. The engine source was revision `f401ec3f`. The command above ran on an Intel Core Ultra 7 258V using OpenJDK
25.0.5.1, G1 and a fixed 512 MiB JVM heap. The 3,000 measured rounds settled
768,000 candidates in 57.65 s (13,322/s). All child worlds completed. The
largest sampled used heap was 333.2 MiB and collector-reported time increased
by 1,237 ms. These numbers describe this machine and five-signal workload.

The board is immutable shared data. The gate phases are Spindel signal
values. The search queue and returned routes are ordinary JVM data. Each
child runs its own search from the beginning. The benchmark exercises
snapshot reads, isolated edits, publication and lifecycle management.

## Publish every candidate on the JVM

From the repository root, run:

```sh
clojure -J-Xms512m -J-Xmx512m -M:multiverse 1024 5 42
```

The arguments are candidates per batch, measured batches, and seed. The
runner warms up with three batches. It checks isolation after a parent edit,
validates every publication and waits for each world to close. Its pure
solver comparison checks that every route and score agrees. The browser
publishes one winner, while the JVM runner times the publication of every
candidate. It restores the parent values between publications and accepts
version conflicts only when the parent still has the candidate's base value.
Per-operation publication timing excludes those reset writes. Batch
throughput includes them, plus evaluation and cleanup.

The EDN report includes fork and seal-and-merge p50/p99 latency, JVM thread
allocation, peak used bytes by heap pool, and GC collection counts and time.
Pool peaks can occur at different times. The runner also retains route
results for validation, so its heap measurements include the benchmark
workload. Use the same JVM flags and several separate processes to compare
revisions. [The weekly engine benchmark](../../docs/performance.md) complements
this with isolated historical reads and post-GC fork retention.

## Retained history

```sh
clojure -J-Xms512m -J-Xmx512m -M:multiverse history
```

This experiment keeps 64 historical cuts alive while a parent updates
2,048 signals, verifies a read at every cut, and measures whole-JVM heap
after requesting GC before pinning, with the cuts pinned, and after their
confirmed release and the parent’s background version pruning. The report
separates world release from the remaining wait for pruning. Compare
repeated runs under the same collector.

## What does a world add to an interpreter fork?

Run two arms in the same JVM with Spindel's pinned forkable SCI dependency:

```sh
clojure -J-Xms512m -J-Xmx512m -M:sci:multiverse sci-cost 64 8
```

Both arms fork a fresh SCI heap per candidate, evaluate the same interpreted
program with a private atom and retire the interpreter fork. The wrapped arm
also forks a Spindel world from a persistent parent, binds it for evaluation,
releases it and waits for completion. Both arms evaluate synchronously on the
driver thread. The interpreted program runs 0, 4,096 or 262,144 additions per
candidate. All return values must match the expected sum and the parent SCI
atom must retain its initial value.

The arguments set candidates per arm and measured pairs per work size. Each
size has two warm-up pairs. Measured pairs alternate which arm runs first.
Report the median paired percentage change and the per-candidate time
difference across fresh JVMs. A negative difference can occur from noise.
This isolates the incremental world lifecycle cost. Agent tools, the Dvergr
scheduler, interpreter suspension and merge are separate costs.

On one shared Intel Core Ultra 7 258V workstation (OpenJDK 25.0.5.1,
512 MiB heap), three fresh JVMs gave median paired increases of 7.3%,
9.8% and 10.8% at 262,144 iterations, and 99–157% at zero iterations.
These are exploratory figures with other processes on the machine. The
full [paired observations](sample/sci-cost.edn) include arm order and
elapsed nanoseconds. Use a quiet machine for release comparisons.

### SCI-only retirement control

An equivalent sum over an interpreted sequence exposed a separate slowdown
with no Spindel world in the process. Reproduce it with the pinned SCI:

```sh
clojure -J-Xms512m -J-Xmx512m -M:sci bench/multiverse/sci-retirement.clj
```

This emits fork, evaluation and retirement times for each batch of 64 fresh
SCI children from the same parent. Each child evaluates the sum over a range,
then retires. On SCI 0.15.60-replikativ.1, the last batch of one run took
1.33 s to fork, 0.06 s to evaluate and 5.15 s to retire, compared with
0.09 s, 0.10 s and 0.09 s in the first batch. With SCI 0.15.60-replikativ.2
the same control also slowed down, reaching 3.52 s to retire the last batch.
The pinned runtime enumerates
the lineage's weak lazy-sequence cache owners on both fork and retirement.
In a separate inspection after 128 child evaluations the lineage listed
16,512 owners and none had a cache entry for the parent. A requested GC
cleared the owner census after the inspection. The control measures lifecycle
cost and does not request GC.

## Concurrent settlement

```sh
clojure -J-Xms512m -J-Xmx512m -M:multiverse concurrent 128 8 16
```

Each round parks one task per fork on a child-local deferred, subscribes to
its result, and advances a parent signal. A fixed pool of host callers then
concurrently drives the children. Even-numbered children receive a value.
Odd-numbered children receive cancellation. Every child must see the
pre-write snapshot, deliver its expected outcome, execute its finalizer
exactly once and complete after discard. The parent must also complete.
The arguments select parked children, host workers and rounds. The elapsed
time covers child setup through final child cleanup in each round. This
exercises scheduler and cleanup behavior across sibling worlds. It drives
independent tasks with explicit gates, so correctness is independent of
which worker the JVM schedules first.

## Regression checks

The weekly engine-v2 CircleCI job records the paired SCI workload, runs the
concurrent settlement workload, checks a short winner-adoption run (32
candidates, five rounds), runs the all-candidate publication workload with 256
candidates, five measured batches and seed 42, then runs retained history in
a fresh JVM. A wrong route, lost snapshot, failed publication, or timeout
waiting for world closure or historical-version pruning fails the job.
Compare the EDN artifacts under `weekly/` for changes in throughput, GC and
retention. Timing and heap values are observations without pass/fail cutoffs.
