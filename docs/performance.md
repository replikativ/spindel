# Performance

How much does Spindel cost compared with a minimal asynchronous library? The
comparison here runs the same small workloads on Spindel and on
[Missionary](https://github.com/leonoel/missionary) b.46 and reports the time
per update as a ratio. Missionary does no bookkeeping beyond the
computation itself, so the ratio is the price of what Spindel adds: worlds
that can be forked and released, owned tasks, cancellation, retention and
the checks behind them.

## The workloads

| Workload | What one update does |
|---|---|
| `fanout`, `fanin`, `chain`, `diamond` | a signal write propagated through a graph of that shape |
| `switch`, `switch-reactive` | a write that changes which input a computation reads |
| `child` | a write that reruns a computation owning a child computation |
| `l0` | create a task from host code and read its result |
| `task-await` | create a deferred and a task that awaits it, then deliver |
| `task-in-task` | a task that awaits a task it created |
| `particle` | an inference particle resumed from a savepoint in a fork (reported, not gated: Missionary's side models no isolation, cleanup or ownership) |

The [benchmark driver](../dev/org/replikativ/spindel/missionary_comparison.cljc)
checks results and delivery counts on both sides before it reports a time.

## Results for 0.2

Engine revision `f8c47c20` (the 0.2 release candidate), OpenJDK 25.0.5.1 and
Node 24.15.0 on an Intel Core Ultra 7 258V. Warm: 100,000 updates of warmup,
10,000 measured, six trials, alternating which implementation runs first. The
ratio is Spindel's time per update over Missionary's, taken within each trial;
the table gives the median and the range of the six.

| Workload | JVM ratio | JVM Spindel ns/update | Node ratio | Node Spindel ns/update |
|---|---:|---:|---:|---:|
| fanout | 3.08× (3.05–3.18) | 135,921 | 1.98× (1.83–2.29) | 246,050 |
| chain | 2.08× (1.85–2.21) | 45,609 | 2.53× (2.38–2.60) | 95,720 |
| diamond | 1.92× (1.69–2.02) | 12,435 | 0.88× (0.86–0.90) | 27,372 |
| fanin | 1.62× (1.51–1.79) | 153,231 | 0.50× (0.49–0.51) | 332,378 |
| switch | 5.20× (4.99–5.26) | 5,388 | 7.27× (6.38–8.75) | 13,202 |
| switch-reactive | 3.12× (2.44–3.46) | 9,224 | 1.51× (1.46–1.54) | 22,235 |
| child | 3.90× (3.68–4.29) | 5,494 | 4.10× (4.01–4.29) | 11,710 |
| l0 | 9.02× (8.68–10.66) | 2,091 | 10.74× (10.45–15.83) | 6,942 |
| task-await | 10.12× (8.22–10.88) | 4,572 | 16.05× (14.59–16.78) | 15,182 |
| task-in-task | 9.32× (5.52–10.77) | 6,644 | 17.90× (16.79–23.70) | 24,214 |
| particle | 45.90× (42.52–47.18) | 18,529 | 31.71× (29.41–36.63) | 39,097 |

Reactive propagation, the graph workloads, costs 1.6 to 5.2 times Missionary
on the JVM and 0.5 to 7.3 times on Node, where `diamond` and `fanin` are
faster than Missionary. The task workloads cost the most relative to
Missionary, whose one-shot task is a closure call: around ten times on the
JVM and eleven to eighteen times on Node (`l0` 10.7 times). A Spindel task is a row in a world, with an owner, a cancellation path
and a handle that can be read from another thread, created and retired on
every update.

On the JVM, Spindel also allocates 2.7 to 8.8 times what Missionary does per
update on these workloads, except `fanout` (15.3 times) and `particle` (17.8
times) (the driver records it as
`:all-thread-bytes-per-update`; Node allocation needs a separate heap
profile).

## What these numbers do and do not say

- They are local measurements on a shared development machine. Repeat runs
  on the same machine move the task ratios by about one either way; compare
  revisions with the same protocol on one machine, not against this table.
- The [engine specification](engine-spec.md#0-workloads-goals-non-goals-gates)
  gates performance at a median of at most ten times Missionary's `m/cp`,
  warm, on both platforms (G4), with one times as the goal. The graph
  workloads meet the gate with room to spare. The JVM task workloads sit at
  the line, as the base revision of the release work (`298d86cb`) did: `task-await` at 10.12×
  is over it by less than the run-to-run noise. On Node, `l0`, `task-await`
  and `task-in-task` are above it. Reducing the per-task cost is planned
  work after 0.2.
- Cold runs (10,000 updates of warmup) are slower and noisier, mostly from
  JIT compilation; they are recorded but do not gate.
- The Node figures run without Spindel's time slice, so a long synchronous
  turn never yields. Responsiveness under the default scheduler is a
  separate question these numbers do not answer.

## Measure a checkout

From a checkout, on the JVM (one process per trial; the trial number
alternates which implementation runs first):

```sh
mkdir -p target/paired
for trial in 0 1 2 3 4 5; do
  clojure -J-Xmx1g -J-Dspindel.compare.engines=spindel,missionary-cp \
    -J-Dspindel.compare.kinds=diamond,l0,task-await \
    -J-Dspindel.compare.warmup=100000 -J-Dspindel.compare.ops=10000 \
    -J-Dspindel.compare.repeats=1 -J-Dspindel.compare.trial-offset="$trial" \
    -M:bench -m org.replikativ.spindel.missionary-comparison \
    > "target/paired/jvm-$trial.edn" || exit 1
done
```

On Node, build the driver once, then run the trials:

```sh
clojure -J-Xmx1g -M:bench:bench-js
for trial in 0 1 2 3 4 5; do
  SPINDEL_COMPARE_SLICE_MS=none SPINDEL_COMPARE_ENGINES=spindel,missionary-cp \
    SPINDEL_COMPARE_KINDS=diamond,l0,task-await \
    SPINDEL_COMPARE_WARMUP=100000 SPINDEL_COMPARE_OPS=10000 \
    SPINDEL_COMPARE_REPEATS=1 SPINDEL_COMPARE_TRIAL_OFFSET="$trial" \
    node target/bench/compare.js > "target/paired/node-$trial.edn" || exit 1
done
```

Each line of output is one implementation and workload. For each trial,
check that `:checksum` and `:deliveries` agree, then divide Spindel's
`:ns-per-update` by Missionary's; the median of the six ratios is the figure
above. With a 10,000-update warmup, the Node driver's result check currently
fails in some trials on both 0.2 and earlier revisions; that is a bug in the
driver, and the warm protocol above is unaffected.

For an application-level measurement, the weekly JVM driver runs engine
workloads (forks, reads and writes across many worlds) and a
[Foerster](https://github.com/replikativ/foerster) inference workload with a
pinned dependency graph:

```sh
bin/engine-baseline engine
bin/engine-baseline inference
```
