# What Spindel guarantees

This guide describes what you can rely on when you use Spindel. It covers
which value a read returns, what a call tells you when other callers are
active, who cleans up after a task, what the engine keeps in memory, and how
forks and savepoints behave. It also explains why each guarantee holds.

The [engine specification](engine-spec.md) is the contract. This guide
restates the contract in prose and links each precise statement to its rule
there, for example ([T14](engine-spec.md#51-transitions)). Where the guide
and the specification seem to disagree, the specification is right. The
[formal model](../formal/README.md) uses the same rule names.

Read sections 1–3 first: they give the model and a worked example. Section
4 covers what a host caller observes when operations overlap. Sections 5 and
6 stay in one world: who cleans up what a body creates, and what the engine
keeps in memory. Section 7 extends this to forks, savepoints and settlement.
Section 8 says which guarantees are proved, which are tested and which are
still open.

The [getting-started tutorial](getting-started.md), [Concepts](concepts.md),
[Forking](forking.md) and [Savepoints](savepoints.md) show the same ideas with
runnable code. If you are upgrading from 0.1, the
[upgrade guide](../CHANGELOG.md#upgrading-from-01x) lists what changed.

---

## 1. The model in one page

A **world** holds signals, computations, tasks and everything they depend
on. It advances one step at a time. Every change is one **item** that
commits atomically: a signal write, a new observer, a resumed task. A host
thread submits items, and running bodies produce them through their
effects (`await`, `track`, a write).

Inside a world at most one body runs at any moment. A body runs in
**slices**: from its start or a resume up to its next suspension, return or
throw. Different worlds run in parallel. This is the serial-world rule
([D0](engine-spec.md#1-vocabulary)). Because of it, no slice ever sees
another slice's half-done state.

What runs:
- A **computation** (`spin`) is a cached function of its inputs. It records
  what it read (`track` of a signal, `await` of another computation) and
  runs again only when one of those inputs changes.
- A **task** (`task`) runs once. Use it for processes, loops and agent
  turns. Every `await` in a task is a one-shot wait.
- **Sources** are the inputs: signals (written), deferreds (delivered
  once), mailboxes (posted to and taken from), semaphores (permits), and
  streams (appended to).

The engine answers two separate questions about everything in a world
([§1](engine-spec.md#1-vocabulary)):
- **Ownership** says who is responsible for cancelling and cleaning it up.
  Scopes form a tree. A task belongs to a scope, and closing a scope
  cancels the tasks it owns and closes its sources.
- **Retention** says whether the engine still needs it. The engine keeps
  something while a live reason leads to it: an observer, a pending host
  wait, a pin, an open scope. When the last reason goes away, the engine lets go
  in the same commit. There is no background sweep.

The host gets a **handle** for each thing it creates. A handle names the
thing and its world, so `(sp/write! counter 4)` needs no world binding. A
handle by itself is not a reason for the engine to keep a computation
running. It only lets the host ask again.

A **fork** takes a snapshot of a world, its *cut*, and continues from it as
a new world. Parent and child then change independently. A **savepoint**
publishes the rest of a running task at an effect. A handler can resume it
once, or start it any number of times in fresh worlds, each with its own
value.

---

## 2. Vocabulary

Only the terms this guide uses. The specification's
[vocabulary](engine-spec.md#1-vocabulary) has the precise definitions.

- **World:** an isolated state space. Its commits are linearizable
  (section 4).
- **Item:** one atomic step of a world. It either commits or is refused
  with no state change ([§5.1](engine-spec.md#51-transitions)).
- **Slice:** the stretch of one body between two effects.
- **Gate:** the lock a world's active slice or item holds. A thread that
  holds it is *processing* the world.
- **Scope:** a lifetime container. Every world has a root scope;
  `with-scope` opens an explicit one; every task run has its own run scope.
- **Run:** one execution of a body. A computation can have many; a task
  has one.
- **Creditor and debtor:** the two ends of an edge. The creditor waits for,
  depends on or observes a result; the debtor supplies it. In
  `(spin (iv/get-new (track counter)))`, the spin is the creditor and
  `counter` the debtor.
- **Dependency and wait:** a dependency is a computation's standing edge to
  what it read; a change in the debtor invalidates the computation. A wait
  is a one-shot edge, removed when the awaiting body resumes.
- **Final:** a debtor whose value can never change: a completed task, a
  delivered deferred, a closed source
  ([D1](engine-spec.md#41-finality)). Computations are never final,
  because they can always be rerun.
- **Finalizer:** a `finally` region that is open in a run.
- **Retired:** a run that is done and has finished all of its cleanup
  (section 5).
- **Inherited and own rows:** in a fork, the rows it saw at its cut are
  inherited; the rows it created are its own.

---

## 3. Which value does a fork see?

A short example shows how the pieces fit before the details.

A signal in a parent world holds `10`. One host thread writes `20` while
another forks the parent. Later a reader addresses the signal in the child
with `in-world`. Both worlds stay live and nobody else writes the signal.
Can the reader tell which operation happened first?

The fork takes one snapshot, its cut, in the parent. The parent's accepted
write ([T2](engine-spec.md#51-transitions)) and the cut are ordered in the
parent world:

| Order of events | First child read | Why |
|---|---:|---|
| write commits, fork takes its cut, child reads | 20 | The cut includes the write. |
| fork takes its cut, write commits, child reads | 10 | The parent has changed, but the child reads the value at the cut. |
| fork takes its cut, child reads, write commits | 10 | The child reads before either world changes. |

From the child's value alone, a reader can distinguish the first history
from the other two. Delaying the child's read does not change the answer: a
fork is a frozen snapshot, and nothing the parent does afterwards reaches it
([§8.1](engine-spec.md#81-forks)).

Note what "write commits" means. A host caller can see `write!` return
before its write commits, because under contention the call may only have
queued the write (section 4). The event in the table is the commit, not the
return ([Which value does a fork inherit?](engine-spec.md#which-value-does-a-fork-inherit)).

The same signal handle addresses the child's row because the signal
existed at the cut. A handle reaches a row in another world only if that
world inherited it; otherwise the operation fails with
`::sp/invalid :lineage` ([§8.1](engine-spec.md#81-forks)). Section 7 says
what else a child inherits.

[Forking](forking.md) runs a similar example as JVM code. The
[formal walkthrough](../formal/README.md#from-a-forked-signal-to-a-proof)
follows it through the models and a JVM test that tries each order.

---

## 4. What a caller can observe when operations overlap

The host (your threads, UI event handlers, callbacks) talks to a world
through its ingress queue. Every host operation is an item on that queue,
and enqueueing never waits for the world
([H1](engine-spec.md#50-host-ingress-d0)). After enqueueing, the thread tries
the gate. If it wins, it processes a bounded amount of work from the head of
the queue and hands the rest to the world's executor. If it loses, it
returns at once ([H2](engine-spec.md#50-host-ingress-d0)). Queued work is
never stranded: whichever thread releases the gate checks the queue and
schedules a drainer if needed.

So at most one slice of a world executes at a time
([L3](engine-spec.md#6-invariants-and-temporal-laws)), and no host thread
waits for a world's gate, except a top-level `merge!` or `transfer!` waiting
for its second world. No cycle of waits can form. There is no fairness or
latency promise: a two-world item can be overtaken under heavy contention,
and an inline caller may spend its turn running other callers' work
([H2](engine-spec.md#50-host-ingress-d0)).

### Submission, commit and acknowledgement

Each world's committed operations admit a sequential history consistent
with their results and with real time. If one operation reports its commit
before another is invoked on the same world, the first precedes the second.
Overlapping operations can take any order the rules allow
([What a caller can observe](engine-spec.md#what-a-caller-can-observe)).

For an asynchronous API, keep three events apart: the call that submits
work, the commit that performs it, and the acknowledgement that it has
finished. The specification's table lists them per operation. For example,
`send-world!` acknowledges submission only: its function runs later as an
item of the target world, even when you call it from inside that world
([H1](engine-spec.md#50-host-ingress-d0)). `host-call!` runs its function as
one item and returns its value or rethrows its throw. A successful `merge!`
means every adopted write has committed, while the terminal report of
`close-world!` acknowledges physical completion.

### Commands return what they saw

`write!`, `post!`, `deliver!`, `append!`, `close!`, `rerun!`,
`release-permit!`, `activate!` and `detach!` are commands
([§4.3](engine-spec.md#43-source-kinds-and-host-operations)). Errors of
admission (a released handle or world, a sealed world, a handle of another
family, a call from a place where it is not allowed) throw at the call, and
then nothing was submitted. Otherwise the call returns:
- `true`: the item committed during this call;
- `false`: it was refused during this call, with no state change;
- `nil`: it was submitted, and this call saw no decision. Another thread may
  have decided it already, or the caller's turn ended on older work.

Never resubmit because you saw `nil`. Two racing `deliver!` calls can both
return `nil`, and exactly one delivery commits. If you need the outcome,
issue the command from an item of the target world (`send-world!`, addressing
the handle with `in-world`), where it decides inline and returns `true` or
`false`. On the JVM, `host-call!` gives the same
([§4.3](engine-spec.md#43-source-kinds-and-host-operations)):

```clojure
(require '[org.replikativ.spindel.core :as sp])

(let [w (sp/world)]
  (try
    (let [d (sp/deferred w)]
      [(sp/host-call! w #(sp/deliver! d 1))
       (sp/host-call! w #(sp/deliver! d 2))])
    (finally (sp/release-world! w))))
;; => [true false] (JVM): a deferred is delivered once
```

`reset!` and `swap!` on a signal return a value, not a status. `reset!` does
not wait for its decision: a refusal decided during the call throws, and a
queued one is only journaled. On the JVM `swap!` waits for its decision and
throws any refusal. An updater that throws aborts the command with no commit
([§4.3](engine-spec.md#43-source-kinds-and-host-operations)). The
[API reference](api-reference.md#computation-and-synchronization) lists the
conditions they throw and the conditional writes `compare-and-set!` and
`swap-await!`.

### Handles before their creation commits

A creation returns its handle at once, even when its item is still queued
behind other work. Such a handle is *pending*, and nothing on it runs
inline ([H1](engine-spec.md#50-host-ingress-d0)):
- Commands and callback registrations (`observe!`, `value-async`, `pin!`,
  `on-joined`) queue behind the creation.
- Reads that need an answer now (`value`, `deref`, `swap!`, and the
  combinators that build on an operand) wait for the creation on a free JVM
  thread. A thread that holds any world's gate is refused
  (`::sp/invalid :host-call`), and so is a running body (`:unbound`). On
  CLJS they are refused with `:not-synchronous` unless an inline turn runs
  the creation.
- If the world is released before the creation runs, the creation is
  refused, and the handle reports `::sp/released` from then on.

### Callbacks

A callback registration (`value-async`, `observe!`, `on-complete`,
`on-joined`, `observe-close!`, `demand!`) has a claim flag
([§4.3](engine-spec.md#43-source-kinds-and-host-operations)):
- After a withdrawal returns, no new delivery starts. A delivery that
  claimed the callback just before may still run.
- A one-shot registration delivers at most once, and exactly once if you
  never withdraw it and the outcome occurs.
- `observe!` keeps only the newest pending value per registration.
- If the world is released while you register, either your call throws
  `::sp/released` and no callback runs, or the call returns and the callback
  receives `(cb ::sp/released true)`.

Callbacks run between items, each isolated: a throw is reported, the other
callbacks still run, and it never reaches the thread that happens to drive
the turn ([H3](engine-spec.md#50-host-ingress-d0)). `observe!` and
`value-async` callbacks run while the world is processing and must not
block. A callback that belongs to another world is delivered as an item of
that world ([H4](engine-spec.md#50-host-ingress-d0)).

For UI threads, a world created with `{:inline? false}` never runs a user
slice on a host thread. On the JVM, `without-inline-turns` does the same for
one thread's operations. Their commands and registrations return without
waiting for their items ([H2](engine-spec.md#50-host-ingress-d0)).

### Reads are coherent

Inside a world, a computation never consumes a half-updated graph:
- A write marks every dependent computation in the same commit. A
  computation's result is consumed only while it is current, so a creditor
  that awaits a dirty computation waits for its new result
  ([§4.5](engine-spec.md#45-coherence-and-scheduling-r6-v1-v2-w1-w7)).
- When every dirty input has settled, computations rerun in topological
  order and no run is wasted
  ([§4.5](engine-spec.md#45-coherence-and-scheduling-r6-v1-v2-w1-w7)).
- A run that became stale while it was running cannot publish its result
  ([I13](engine-spec.md#6-invariants-and-temporal-laws)). A current
  computation's result is the one its run produced from the current
  versions of everything it read
  ([I15](engine-spec.md#6-invariants-and-temporal-laws)).
- A result equal (`=`) to the previous one is not a change, so it reruns
  nothing downstream. Values without value equality compare with
  `identical?`. An `=` that throws counts as a change
  ([§3.4](engine-spec.md#34-rows-without-engine-reason)).
- A dependency that would form a cycle between computations is refused with
  `::cycle` ([I12](engine-spec.md#6-invariants-and-temporal-laws)).

Whether the concurrent engine's histories meet this contract in every case,
including nested callbacks and two-world operations, is an open proof
obligation (section 8).

---

## 5. Ownership, cancellation and cleanup

What a body creates belongs to someone who will cancel and clean it up
([§5.2](engine-spec.md#52-ownership-of-created-rows-r9)):

| Created by | Computation | Source | Spawned task |
|---|---|---|---|
| a computation run | owned by the computation | owned by the computation | owned by the computation; cancelled if a later run does not spawn it again |
| a task run | owned by the run's scope | owned by the run's scope | a structured child of the run's scope |
| host code | owned by the current scope | owned by the current scope | owned by the current scope |

A computation's creations are matched against those of its previous run by
creation key, so a rerun reuses the ones that match instead of making
duplicates ([§5.2](engine-spec.md#52-ownership-of-created-rows-r9)).
`with-key` adds an explicit key to the creations inside it.

### Scopes and structured tasks

A task's children end with it. When a task completes, the children it
neither awaited nor detached are cancelled
([T12](engine-spec.md#51-transitions)). Cancelling a run cancels the tasks
in its run scope's subtree and releases the worlds those scopes own
([T14](engine-spec.md#51-transitions)).

`with-scope` opens an explicit scope. Closing a scope cancels the work it
owns, closes the explicit scopes below it, and closes the sources it owns. A
closed source is final and read-only, and its waiters without a value get
`::closed` ([T16](engine-spec.md#51-transitions)).

`detach!` moves a running task to a named open scope of its own world,
together with its run scope. A move that would make the scope tree cyclic is
refused ([§5.2](engine-spec.md#52-ownership-of-created-rows-r9)). Every
run and resource has exactly one owner, and cancelling an owner reaches
everything it owns ([G2](engine-spec.md#0-workloads-goals-non-goals-gates)).

### What cancellation guarantees

When a task is cancelled, its waiters receive `::cancelled` immediately,
whether or not the task has a result and before its cleanup finishes.
Cleanup cannot amend that result. Cancelling a task makes it final
([T14](engine-spec.md#51-transitions), [D1](engine-spec.md#41-finality)).

When a computation reruns, its stale run is cancelled as a replacement. Its
creditors see no cancellation; they keep waiting for the new run's result
([T11, T14](engine-spec.md#51-transitions)). Errors flow along edges like
values ([§5.2](engine-spec.md#52-ownership-of-created-rows-r9)): a body that
awaits a failed task receives its error at the `await`.

### `finally` regions

An entered `finally` region runs exactly once per run, on return, throw or
cancellation, innermost first ([B3](engine-spec.md#7-body-interface-the-cps-contract)).
Cancellation during a `finally` region lets that region finish and then
unwinds the outer ones; it never restarts the region or runs the rest of the
body. One exception: the SCI adapter's elapsed-time budget can hard-abort
interpreted code, and then finalizers may be skipped or cut short.

A finalizer has a restricted set of effects, the same on every exit path
([B8](engine-spec.md#7-body-interface-the-cps-contract)). It may write,
deliver, post, release and close, and it may wait only with
`await-finalization` on an explicit cleanup operation, such as the one
`close-world!` returns. It may not await or track ordinary results, sleep,
offload, spawn, create, fork or publish a savepoint.

On normal completion, all cleanup runs before the result is published. If
the body succeeded and cleanup failed, the run fails. If both failed, the
body's error is kept as the cause next to the ordered cleanup failures
(`::sp/cleanup-failed`). Cancellation stays cancellation, whatever cleanup
does ([T26](engine-spec.md#51-transitions)).

### Result first, retirement later

A task's result can arrive while it is still cleaning up. A run *retires*
only when it is done, its slice has exited, its finalizers have exited, it
waits for no cleanup and it holds no resources
([T13](engine-spec.md#51-transitions),
[G2](engine-spec.md#0-workloads-goals-non-goals-gates)). Use `on-joined`, or
`await-joined` on the JVM host, when you need to know that a task has
retired.

Retirement is guaranteed only under assumptions: each finalizer starts
finitely many cleanup joins, the declared joins are acyclic, each physical
operation eventually completes, and each slice terminates. A cleanup adapter
that never acknowledges keeps its run pending, and you can observe that. No
timeout certifies retirement
([L2](engine-spec.md#6-invariants-and-temporal-laws)).

### What the engine expects of a body

The guarantees above assume that bodies keep the body contract
([§7](engine-spec.md#7-body-interface-the-cps-contract)):
- Effects occur only where the body macro can see them. A `map` or `for`
  closure hides its body ([B4](engine-spec.md#7-body-interface-the-cps-contract)).
- A slice does not block its thread: no blocking IO, host `deref`, sleep or
  lock wait. Use `offload`. A violation stalls only its own world and breaks
  no invariant ([B7](engine-spec.md#7-body-interface-the-cps-contract)).
- Every slice terminates ([B9](engine-spec.md#7-body-interface-the-cps-contract)).
- On the JVM, dynamic bindings belong to the run, not to the thread a slice
  happens to run on ([B10](engine-spec.md#7-body-interface-the-cps-contract)).

---

## 6. What the engine keeps in memory and when it lets go

Retention answers one question: which rows does the engine still need? It is
separate from ownership. A task's owner decides who cancels it; whether the
engine keeps it depends on what can still reach it.

### Roots and reachability

The engine keeps whatever it can reach from a root
([§3.1](engine-spec.md#31-roots), [§3.2](engine-spec.md#32-retention-edges)).
The roots are the world's root scope, pins (`pin!`), observations
(`observe!`), open explicit scopes, pending host waits (`value`,
`value-async`), an instance's pending activation, and pending savepoint
publications whose handles you still hold.

From a root the engine follows edges: a scope keeps the tasks it owns, a
running task keeps its run, a run keeps its scope, activations and
resources, a computation that is not idle keeps its dependencies, and an
edge keeps its debtor. A scope does not keep its child scopes. A
computation is kept only by demand: an edge to it, its place in a live
computation's creations, or a pin. Its owner scope does not keep it
([§3.2](engine-spec.md#32-retention-edges)).

At the end of every item, before it commits, the engine recomputes what is
reachable. It cancels runs nothing reaches, demotes computations nothing
demands, and removes rows that have no reason left
([Rule R](engine-spec.md#33-rule-r-a3-x10)). So a row loses its retention in
the same commit that removes its last reason. There is no deferred sweep
([G1](engine-spec.md#0-workloads-goals-non-goals-gates),
[L1](engine-spec.md#6-invariants-and-temporal-laws)).

What a row holds is bounded by its current content, never by history: a
computation's edges by its last two runs, a mailbox queue by the messages not
yet taken, a source's delta log by a constant
([I11b](engine-spec.md#6-invariants-and-temporal-laws)). The one exception is
a world's lineage, which grows with its fork depth.

### Handles

Handles are weak. A handle is never a reason to keep a computation running
or a task scheduled ([§1](engine-spec.md#1-vocabulary)). It does keep, in
the world that created it, a few things you may still ask for
([§3.4](engine-spec.md#34-rows-without-engine-reason)):
- An idle computation keeps its cached result, its version, the versions it
  read, its inputs and its body. Without a handle it is dropped.
- A source stays, because it cannot be recomputed. It is never evicted.
- A completed task keeps only its result.
- A savepoint publication keeps the snapshot it was taken from.

Garbage collection of the handle, or `release!` of every alias of it, ends
that admission ([T19](engine-spec.md#51-transitions)). Then the row goes as
soon as it has no other reason. One difference between modes: without the
verification registry, collection never ends the admission of a computation,
task, deferred or mailbox, because the row itself carries it; only
`release!` of every alias does. The specification records the consequences
([G1](engine-spec.md#0-workloads-goals-non-goals-gates)).

### What happens when the observer comes back?

An open signal `S` holds `7`. A computation `D` tracks `S` and returns its
value. Another computation `C` awaits `D` and adds one. A host observes `C`
and receives `8`
([example](engine-spec.md#what-happens-when-the-observer-comes-back)).

The observation is a root. From it the engine reaches `C`, from `C` the
dependency on `D`, and from `D` the dependency on `S`. A write to `S` travels
the other way, marks `D` and `C`, and delivers a new coherent value to the
observer.

Now withdraw the observer, keeping the handles. Nothing demands `C` or `D`
any more, so the engine removes their dependency edges and they go idle.
Each keeps its result and the versions its body read. A write to `S` now
runs neither body.

Observe `C` again with `S` unchanged. The engine validates `C` before
running anything: it checks `D` against `S`, finds the recorded versions
current, restores both dependencies and delivers `8` again. Neither body
reruns. Had `S` changed, validation would find the changed version and
rerun what is stale. Validation never waits, visits each idle computation
at most once per demand, and takes work linear in the computations and
recorded reads it visits
([§3.4](engine-spec.md#34-rows-without-engine-reason)).

A pin keeps an idle computation and its restored edges in the graph, but a
pin alone schedules no rerun: a pinned computation whose input changes stays
dirty until something demands it
([§3.2](engine-spec.md#32-retention-edges),
[T20](engine-spec.md#51-transitions)).

A finalizer that must release a source, such as a semaphore, keeps that
source as cleanup storage. Storage grants no demand, starts no runs and goes
when the run retires ([§3.2](engine-spec.md#32-retention-edges)).

### Forks and memory

A fork costs O(1) to create. Later writes cost in proportion to the pages
they touch, and the fork's first activation costs in proportion to the
inherited armed resources and cleanup waits
([G3](engine-spec.md#0-workloads-goals-non-goals-gates)). Parent and child
share storage. Before an owner changes a row that a live fork can still read
at its cut, it saves the old version, and it drops that version once no fork
or savepoint can read it ([§8.1](engine-spec.md#81-forks),
[F3](engine-spec.md#81-forks)).

A fork never drops or hides an inherited row. Inherited rows stay admitted
until the fork is released, and their storage stays until it finishes
([§3.4](engine-spec.md#34-rows-without-engine-reason),
[F5](engine-spec.md#81-forks)). A fork that has terminally closed pins
nothing ([G3](engine-spec.md#0-workloads-goals-non-goals-gates)). The
[memory guide](engine-memory.md) follows rows and versions through release,
and `diagnostics/census` counts what a world still holds.

---

## 7. Forks, savepoints and settlement

### Forks

A fork is a copy of a world that continues on its own. It sees every row as
it was at the cut, and nothing either world does afterwards is visible to the
other ([§8.1](engine-spec.md#81-forks)). The only way back is an explicit
merge.

A host `fork!` takes its cut in its own item. Inside a task body, the `fork`
effect takes the cut at the effect's commit; the parent continues with
`[:parent child]` and the copy in the child with `[:child nil]`. The effect
is refused in a computation body and in a fork-local task
([D3](engine-spec.md#81-forks)).

What the child inherits ([§8.1](engine-spec.md#81-forks)):
- **Rows.** Every signal, computation, task and source that existed at the
  cut. Address them with `(sp/in-world child handle)`. A row created after
  the cut is outside the child's lineage.
- **Suspended work.** Parked runs are copied and continue in the child.
- **Timers** re-arm with their original deadline.
- **External waits, offloads and native operations** have no physical
  counterpart in the child. They fail there with `::sp/forked`. So do
  savepoint waits other than an instance's own, and cleanup operations
  captured in the parent.
- **Observers and host waits** keep their demand in the child, but their
  callbacks belong to the world where they were registered. The child never
  invokes them. Observe the child's handle to see the child's updates.
- **Fork-local tasks** (made with `task-with` and `:fork-local?`) are
  retired in the child before anything else happens there. None of their
  code runs in the child ([F6](engine-spec.md#81-forks)).
- **World lifecycle** starts fresh: no forks, publications, pending items or
  close state are inherited.

A fork holds no reference to its parent's live state, only ids and its
lineage ([F1](engine-spec.md#81-forks)). A host fork's application state
starts as a copy of the parent's, which `:init-state` can transform
([F7](engine-spec.md#81-forks)). Each world applies its own retention to its
own tables, and the single-world guarantees above hold in every world
([F3, F5](engine-spec.md#81-forks)).

Forks are frozen. A fork that keeps receiving its parent's later writes is
not specified ([§8.3](engine-spec.md#83-future-extension-following-forks)).

### Who owns a fork, and when it ends

A host fork belongs to the parent's root scope, or to the root scope of
another world in the same family that you name with `{:owner w}`. A body
fork belongs to the body's current scope ([§8.1](engine-spec.md#81-forks)).
A fork is released when its owner scope closes (so releasing the owner
releases its forks), when you call `release-world!` on it, or when it is
idle: no runs, pins, observers, open scopes, pending activation or handles.
An idle fork is collected once nothing can act in it, and its parked runs
never resume. Dropping the last handle of a fork that still has work does
not release it: its owner holds that work ([F2](engine-spec.md#81-forks)).

Releasing a world revokes the host's roots: observers and pending host waits
receive `::sp/released`, pins are dropped, and handles become released
handles. Then every run is cancelled and every open scope is closed, except
cleanup already under way, which finishes
([T21](engine-spec.md#world-release-t21)). After release a body that tries
to create something throws `::sp/released`
([§5.2](engine-spec.md#52-ownership-of-created-rows-r9)).

`release-world!` returns before the world has finished. A world is
*complete* once it is released, all of its runs have retired, and every
world it owns is complete or collected
([T21](engine-spec.md#world-release-t21)). `on-complete`, `complete?` and
`await-complete` report completion. An owner's completion is announced only
after its owned worlds' completions
([H2](engine-spec.md#50-host-ingress-d0)). Discarding an activated fork
cancels its runs and runs their cleanup; discarding an instance that was
never activated runs nothing ([F4](engine-spec.md#81-forks)).

### Savepoints

A savepoint stops a task at an effect and hands the rest of its body to a
handler as a publication ([§8.2](engine-spec.md#82-savepoints-r7-r17)). Use
it for particles in inference, branches in a search, or retries of an agent
step. With no matching handler, the effect evaluates to its payload.
[Savepoints](savepoints.md) shows the session API that manages instances
and their worlds for you.

- **Publish** ([S1](engine-spec.md#82-savepoints-r7-r17)). The run parks,
  and the handler receives a publication with a frozen snapshot of the
  world. A computation body cannot publish (with a handler installed the
  effect fails there), and neither can a finalizer. A computation reads a
  choice it should re-execute from as a dependency instead.
- **Resume in place** ([S2](engine-spec.md#82-savepoints-r7-r17)) at most
  once, with a value.
- **Instantiate and activate**
  ([S3, S4](engine-spec.md#82-savepoints-r7-r17)). Each instance is a frozen
  fork of the snapshot. Until you activate it, it is *unborn*: host items
  commit there, but its inherited work waits. Activating it with a value
  resumes the copied run there. `n` instances give `n` independent
  continuations.
- **Consume** ([S8](engine-spec.md#82-savepoints-r7-r17)). Continue the run
  only in `k` new instances, never in its own world. This requires the run to
  hold no resource other than its savepoint.
- **Abandon** ([S7](engine-spec.md#82-savepoints-r7-r17)). When you call
  `abandon!`, or when the publication's last handle goes, a still-pending
  run is cancelled and its waiters receive a cancellation with reason
  `::sp/abandoned`. A handler that returns without resuming has not
  abandoned anything.
- **Dispose** ([S9](engine-spec.md#82-savepoints-r7-r17)) ends a
  publication used as an anchor. It abandons a still-pending run first, then
  drops the snapshot and every reference to the publishing world.

When the world is released, a run parked at a savepoint is cancelled like
any other. Its publication survives as a snapshot: resuming or abandoning it
does nothing, and instantiating it still works
([S1](engine-spec.md#82-savepoints-r7-r17)).

### Settlement: seal, diff, merge, close

Settlement is how a fork's results come back or end
([§9](engine-spec.md#9-settlement-interface)).

- **Seal.** `seal!` refuses new host admissions and host source changes in
  a world; bodies and propagation continue. A waiting caller gets
  `::sp/sealed`. Forks start unsealed. `unseal!` is refused after release
  or a close request.
- **Diff.** `diff` reports each inherited source the child changed, with its
  value at the cut and its current value. Sources the child created are not
  in it.
- **Merge.** `merge!` adopts a child's signal writes into its recorded
  parent. It refuses unless the child is sealed and quiescent: every run
  retired, all cleanup and resources cleared, and nothing queued. A signal
  changed on both sides is a conflict. The default refuses it; your
  resolver, which must be pure, can supply a value or refuse. A refused
  merge applies none of the writes. A merge commits in one parent item while
  holding both worlds' gates: on `true`, every adopted write is in the
  parent and the child's close has been requested. Parent watches run after
  the whole batch. The child's physical close finishes later.
- **Transfer.** `transfer!` moves a root-owned child to another owner in the
  same family. A move that would form an ownership cycle is refused.
- **Close and observe.** `close-world!` requests closure and returns a
  cleanup operation. A finalizer of an owning world can wait for it with
  `await-finalization`, and the host can watch it with `observe-close!`.
  Every observer of one target sees the same terminal outcome. A new
  observer never restarts the physical close.

A store-backed fork, for example one managed by Yggdrasil, may delete its
stores only after three acknowledgements: the world has completed, its host
users have exited, and each child has finished the cleanup that uses those
stores ([Managed store settlement](engine-spec.md#managed-store-settlement)).
[Historical workspaces](historical-workspaces.md) walks through it.

Durable records, recovery, coordinated cuts and the choice of merge policy
are not Spindel's. They belong to the layers built on settlement
([§0](engine-spec.md#0-workloads-goals-non-goals-gates)).

---

## 8. What is proved, what is tested, what is open

The guarantees in this guide rest on three kinds of evidence.

**Proved.** The engine is modelled in [ansatz](https://github.com/replikativ/ansatz),
and the model's theorems are checked by Lean's kernel. For one world, every
item, accepted or refused, preserves the model's invariant, so every
reachable world satisfies it. For a family of worlds, every system reachable
through forks, savepoints, release, merge and transfer keeps every live
world within that invariant, under premises that differential testing checks
([G5](engine-spec.md#0-workloads-goals-non-goals-gates)). Two theorems cover
the forked-signal example of section 3, one in the semantic model and one in
a model of the copy-on-write storage.
[What is proved, in plain words](../formal/README.md#what-is-proved-in-plain-words)
explains these results. The generated [proof status](../formal/STATUS.md)
gives the exact scope of each invariant and law; read it before relying on a
specific proof, since several are proved only in part.

**Tested.** The engine writes a test-only commit log. An oracle replays it
against the compiled model, comparing state and refusals after every commit.
A release gate requires 10,000 generated programs with no divergence
([§0](engine-spec.md#0-workloads-goals-non-goals-gates)). The body macro is
checked by property tests against a direct-style interpreter
([§7](engine-spec.md#7-body-interface-the-cps-contract)). The
[readings](../formal/docs/readings.md) record where replay of the
implementation still differs from the model.

**Open.** Some guarantees are stated in the contract but not yet proved:
- that every concurrent history of the runtime, with its queues, gates and
  callbacks, is one the model allows
  ([runtime linearizability](../formal/README.md#runtime-linearizability));
- the progress of runs suspended in cleanup
  ([L2](engine-spec.md#6-invariants-and-temporal-laws),
  [progress obligations](../formal/README.md#progress-obligations));
- the correspondence between the copy-on-write storage and the family
  model, and between engine ids and model ids
  ([trust boundary](../formal/README.md#trust-boundary)).

The [verification plan](engine-spec.md#11-verification-plan-non-normative)
in the specification lists every obligation and its evidence. Performance
is a release gate, not a guarantee: see [Performance](performance.md).
