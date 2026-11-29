# Contracts behind the three excluded port tests

**Proposed API extensions, pending a decision.** On engine-v2 at 65db5385 the three tests execute seven assertions. Four fail during symbol lookup, before any loop iteration, submission or yield. The v2 interfaces available for these workloads are FIFO takes, pull links, stream positions and group joins. The excluded tests specifically request the following additional contracts.

| Test | Proposed wording | Decisions needed |
| --- | --- | --- |
| Queued mailbox via `anext` | Demanding the next mailbox position consumes the oldest queued value and returns it with the tail position. A CPS loop consuming immediately available positions uses bounded host stack. | Does demanding the same position twice memoize the take? Is closed-and-drained a sequence end or an error? |
| Large parallel backlog | A controller runs at most its declared concurrency. Closing ingress rejects new submissions. Completion settles after all accepted work and its cleanup finish and reports zero active workers. | Define ingress versus backlog capacity, overflow, worker failure, cancellation and ownership across fork. |
| Loop before first generator yield | A generator's first demand drives its body until the first yield, end or error. The body may suspend and recur before yielding. The tail resumes the generator once on demand. | Specify ownership and fork behavior for the parked continuation, including abandonment of a tail. |

The native mailbox and deferred stack tests in `sync_delivery_test.clj` remain independently executable. The excluded legacy cases have no workload time or allocation baseline until their entry points exist.
