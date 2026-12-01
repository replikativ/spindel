# Decision for the three v2 stress workloads

The three port tests keep their workload guarantees using the existing v2
API. They run on the JVM and Node in
[`stress_test.cljc`](../../test/org/replikativ/spindel/tests/port/stress_test.cljc).

| Workload | v2 test |
| --- | --- |
| Consume queued values in a CPS loop with bounded host stack | Preload a mailbox with 100,000 values and verify FIFO delivery with `take!` while sampling the host stack. |
| Drain a large backlog with bounded concurrency | Preload 100,000 items, start six worker tasks on the mailbox, and join them with `await-all`. Verify peak concurrency, exactly-once processing and a census containing only the root scope after handle release. |
| Drive a pull sequence through a loop before its first value | Demand an `aseq` position whose realizer does 100,000 CPS loop iterations and parks on a mailbox 100 times. Sample the host stack, then demand the tail and end separately and verify that each position is realized once. |
