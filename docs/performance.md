# How fast is a reactive update?

Consider a signal feeding two derived values which meet again in a downstream computation. How much work does one source change cost? The paired [benchmark driver](../dev/org/replikativ/spindel/missionary_comparison.cljc) constructs the same diamond on Spindel and Missionary b.46. A second workload starts a task and awaits a one-shot result. This exercises a different path through the scheduler. The driver checks results and delivery counts for both workloads.

## Measure a checkout

The example below uses engine revision `2339ef307eb0a7ebd833fa52870c9cd105369644`, OpenJDK 25.0.5.1 and Node 24.15.0 on an Intel Core Ultra 7 258V. From a checkout at that revision, run these shell commands in order. Keep the EDN output to compare revisions on the same machine.

```sh
mkdir -p target/paired
for trial in 0 1 2 3 4 5; do
  clojure -J-Xmx1g -J-Dspindel.compare.kinds=diamond,task-await \
    -J-Dspindel.compare.warmup=100000 -J-Dspindel.compare.ops=10000 \
    -J-Dspindel.compare.repeats=1 -J-Dspindel.compare.trial-offset="$trial" \
    -M:bench -m org.replikativ.spindel.missionary-comparison \
    > "target/paired/jvm-$trial.edn" || exit 1
done
```

```sh
clojure -J-Xmx1g -M:bench:bench-js
for trial in 0 1 2 3 4 5; do
  SPINDEL_COMPARE_SLICE_MS=none SPINDEL_COMPARE_KINDS=diamond,task-await \
    SPINDEL_COMPARE_WARMUP=100000 SPINDEL_COMPARE_OPS=10000 \
    SPINDEL_COMPARE_REPEATS=1 SPINDEL_COMPARE_TRIAL_OFFSET="$trial" \
    node target/bench/compare.js > "target/paired/node-$trial.edn" || exit 1
done
```

Each process warms both implementations with 100,000 updates per workload, then measures 10,000. The trial number alternates which implementation runs first. For each workload and trial, compare `:checksum` and `:deliveries`, then divide Spindel's `:ns-per-update` by Missionary's. Take the median of the six paired ratios. A ratio of two means Spindel took twice as long per update on this workload.

The Node command disables Spindel's time slice for this synchronous throughput comparison. With the default JS time slice, a long turn can yield to a later macrotask. In our first default-slice run the driver reached its synchronous delivery check with updates outstanding. The table therefore describes uninterrupted updates. Browser responsiveness under the default scheduler needs a separate measurement.

## Two workloads on the beta candidate

| Platform | Workload | Spindel μs/op¹ | Missionary μs/op¹ | Paired time ratio, median (range) |
|---|---|---:|---:|---:|
| JVM | diamond | 10.04 | 3.00 | 2.84× (2.21–5.86) |
| JVM | task-await | 2.91 | 0.63 | 5.50× (3.60–18.30) |
| Node | diamond | 14.48 | 16.89 | 0.87× (0.83–1.12) |
| Node | task-await | 8.14 | 0.61 | 14.06× (6.65–14.72) |

¹ Each absolute time is the median for that implementation. Compute ratios within trials before taking their median.

The diamond was close to parity on Node. One-shot task await was more expensive on both platforms. In this synchronous Node configuration its median exceeded the spec's 10× timing ceiling. This is a reason to rerun the default-scheduler release gate on a quiet machine before making a broader performance claim.

These are local measurements on a shared development machine. The range is the smallest to largest paired ratio. JVM allocation is recorded separately in `:all-thread-bytes-per-update`. Node allocation requires a separate profiling run. Results for these two workloads do not establish the full release performance gate.

## Which comparison fits my application?

The [performance contract](engine-spec.md#0-workloads-goals-non-goals-gates) lists the other graphs and the timing and allocation ceilings. The simple hot-path spike in the spec predates the full engine. For an inference particle, a fork also supplies a snapshot, ownership and cleanup. Time the full branch lifetime and compare it to a baseline that supplies those services. For an application-level measurement, the weekly JVM driver runs engine workloads and a Foerster inference workload with a pinned dependency graph.

```sh
bin/engine-baseline engine
bin/engine-baseline inference
```
