# Spindel: the specification, for readers

This document states what Spindel guarantees and why. It covers the same
ground as the [engine specification](engine-spec.md), the normative
contract, in an order meant for reading. Every rule keeps its identifier from
that document (`T11`, `F2`, `I13`, …). A statement here can always be checked
against the rule of the same name there and against the
[formal model](../formal/README.md), which uses the same names.

**Status: draft, non-normative.** Until a rule-by-rule comparison has shown
that nothing was lost, `engine-spec.md` decides wherever the two differ, and a
difference is a defect in this document.

How to read it:
- Sections 1–3 give the model in a few pages. Read them first.
- Sections 4–9 describe one world: its state, effects and sources, what a
  host caller can observe, the transitions, ownership and the body contract,
  and what the engine keeps in memory.
- Sections 10–11 extend this to families of worlds: forks, savepoints and
  settlement.
- Section 12 collects the invariants and temporal laws, section 13 the goals
  and what is proved, tested and still open, section 14 the changes from 0.1.
- Most sections start with the idea in prose; the rules that follow are the
  precise statements. The appendix maps every rule to its place here and in
  the engine specification.

Rule prefixes: `D` definition, `H` host ingress, `T` transition, `B` body
rule, `I` invariant, `L` temporal law, `F` fork rule, `S` savepoint rule,
`P` effect path rule, `C` sequence and cancellation rule, `Q` decided
question, `G` release goal. Tags such as `Z#66` or `R#9` name the change that
introduced a rule in the [design history](engine-design-history.md); dates
such as 2026-12-03 name a decision recorded there.

---

## 1. The model in one page

A **world** is an isolated space that holds signals, computations, tasks and
everything they depend on. It advances one step at a time: every change is
one **item** that commits atomically. A host thread submits items (write a
signal, observe a computation, cancel a task), and running bodies produce
them through their effects (`await`, `track`, a write).

Inside a world at most one body runs at any moment. A body runs in
**slices**: from its start, or from a resume, up to its next suspension,
return or throw. Different worlds run in parallel. This is the **serial world**
rule (D0), and it is what makes every observation explainable: no slice
ever sees another slice's half-done state.

What runs:
- A **computation** (`spin`) is a cached function of its inputs. It records
  what it read (`track` of a signal, `await` of another computation) and runs
  again only when one of those inputs changes.
- A **task** (`task`) runs once. It is for processes, loops and agent turns.
  Its `await`s are one-shot waits.
- **Sources** are the inputs: signals and cells (written), deferreds
  (delivered once), mailboxes (posted to, taken from), semaphores (permits),
  and streams (appended to; their positions are values).

Two separate questions are answered for every row in a world:
- **Ownership** says who is responsible for cancelling and cleaning it up.
  Scopes form a tree; a task belongs to a scope; cancelling a scope reaches
  everything it owns.
- **Retention** says whether the engine still needs it. A row is kept while
  something live leads to it: an observer, a waiting task, a pin, an open
  scope. When the last reason goes away, the row goes in the same commit.
  There is no background sweep.

A **fork** takes a snapshot of a world (its *cut*) and continues from it as
a new world. Parent and child then change independently. A **savepoint** is a
cut taken at an effect inside a running body; it can be instantiated any
number of times to resume that body with different values.

The host sees a **handle** for each thing it created. Handles never keep
anything alive by themselves inside the engine; they let the host ask again.

---

## 2. Vocabulary

**World** `W`: an isolated state space whose commits are linearizable (§6.4).

**Slice:** a maximal stretch of one run's body between two effects.

**D0 – serial world.**
- A world executes at most one slice at a time. The active slice holds the
  world's gate.
- Every transition is one step of that single execution: an effect of the
  active slice; a completion; a scheduling choice; or an ingress item
  processed between slices (H1).
  - Resuming a parked run happens in the item that resolves its activation
    (T9). Choosing the next slice of a runnable run, its first one
    included, is a separate choice (`schedule r`, Z#34).
  - A host cancellation of the task run that holds the slice right now is
    refused.
- Different worlds run in parallel. Parallelism inside one world's work comes
  from `offload` (§5.5) or from separate worlds (forks, savepoint instances).
- Consequences: no slice observes another's partial state; a fork or
  savepoint boundary is the active slice itself; user code (bodies, result
  equality, `swap!` functions) may run while the gate is held.

**Scope** `S`: a lifetime container. Scopes form a tree from the world's root
scope. Every run has a *run scope*; `with-scope` makes explicit scopes.
- A task run's scope has the task's owner scope as parent.
- A computation run's scope has no parent: computations are retained by demand
  only.
- A task owned by a computation (spawned in a computation body, §8.1) has no
  owner scope, so its run scope has no parent either.

**Computation** `C` (`spin`): a body with a deterministic id, captured inputs
and a cached result. Its `track`s, and its `await`s of debtors that are not
final, are *dependencies*.

**Task** `K`: an uncached body, created by `task` or `task-with`. Every
`await` in a task is a one-shot *wait*.

**Fork-local:** a task created with the fork-local option, or owned by a
fork-local scope (a scope whose parent chain reaches the run scope of a
fork-local task). The mark is fixed at creation. Computations and the tasks
they own are never fork-local. (Z#77)

**Run** `R`: one execution of a body. Its stamp is fresh from the family
allocator and never reused.

**Source** `X`: a signal, cell, deferred, mailbox or semaphore, each with its
operation contract (§5.2). Streams and links are described with sequences
(§5.3).

**Edge** `E`: a subscription from a creditor to a debtor, with its own
identity.
- A `dep` edge is a computation's standing dependency. Its creditor is the
  computation, never a run.
- A `wait` edge is consumed once. Its creditor is an activation (or the host,
  for a host wait).
- An `observe` edge delivers values to a host observer.
- A `savepoint` edge belongs to an armed savepoint (§11.1).

**Activation** `A`: one suspended `await` of a run: its continuation, its mode
(`one`, `all` or `any`), its member edges and their result slots. It refers to
edges and owns no `dep` edge. (V#4, W#2)

**Resource** `Z`: a physical obligation owned by a run: a timer, an external
wait, an `offload` operation, a native operation.

**Finalizer** `F`: a lexical `finally` region open in a run. Its boundary
stays open until its body returns or throws, also while it waits.

**Cleanup operation** `O` (Z#66): an opaque one-shot capability to close or
join an already-owned resource. It is not a spin, task, source or arbitrary
function; its adapter registers finitely and without blocking, and the
physical close belongs to the operation, independently of who waits for it.
Its **observation origin** (the world allowed to await it) is distinct from its
**target** (what it closes). Origin checks compare the awaiting world with the
origin, not with the target's world (§11.3).

**Cleanup waiter** `Q` (Z#66): one run's observation of a cleanup operation,
holding a sealed finalizer continuation rather than an ordinary activation.

**Handle** `H`: a host object: a spin, a signal, a fork handle, a savepoint
publication. Handles are weak and never liveness reasons (§9.4), with one
exception: an armed publication's handles make it a root (§9.1, Z#4). A body's
reference to something it created, held in its continuation, is a handle.

**Ownership** is cancellation and cleanup responsibility. **Retention** is
reachability. They are deliberately separate.

---

## 3. Which value does a fork see?

A short example shows how the pieces fit before the details.

A signal in a parent world holds `10`. One host thread writes `20` while
another forks the parent. Later a reader addresses the signal in the child
with `in-world`. Can the reader tell which happened first?

The fork takes one snapshot, its **cut**, in the parent. The parent's
accepted write (T2) and the cut are ordered in the parent world:

| Order of events | First child read | Why |
|---|---:|---|
| write commits, fork takes its cut, child reads | 20 | The cut includes the write. |
| fork takes its cut, write commits, child reads | 10 | The child reads the value at the cut. |
| fork takes its cut, child reads, write commits | 10 | The child reads before either world changes. |

The child's value distinguishes the first history from the other two, and
nothing else does. Note that a host caller sees `write!` return even when
the write was queued (§6): the event in the table is the write's **commit**.

The same signal handle addresses the child's row because the signal existed
at the cut. §10 says which rows a child inherits, how it treats fork-local
work and which scope owns it. The [formal walkthrough](../formal/README.md#from-a-forked-signal-to-a-proof)
follows this example through the models and the JVM test.

---

## 4. The state of a world

The engine's state is a set of tables of rows. Continuations are opaque
values `k`; the specification does not look inside bodies.

| Table | A row holds |
|---|---|
| family | the fresh-id counter shared by related worlds (`stamp`) |
| scopes | parent, kind (`root`, `run`, `explicit`), open flag |
| computations | owner, inputs, body, current run, `epoch` (increments when a rerun is required), `done-epoch` (epoch of the run that set the result), `pending` (marked in-edges from dirty computations), `rank`, `version`, result (`none`, `ok v`, `err e`), `idle` and `validity` (when idle), `basis` (the creations of its last run), `adoption` (T11), handle count |
| tasks | owner, run, result, handle count, fork-local flag |
| runs | what it runs, stamp, epoch, run scope, `act` (`active`, `parked`, `done`), `mode` (`normal`, `unwinding`), whether it holds the slice, `effect-index`, open finalizers (innermost first, each with the sources it may touch), the active finalizer boundary, an optional cleanup wait, the current cleanup failures, outstanding resources |
| sources | owner, kind, state, `version`, open flag, handle count (created with version 0, open, one handle, Z#13) |
| edges | kind (`wait`, `dep`, `observe`, `savepoint`), creditor, debtor, continuation or `restart`, effect site `at`, phase (`armed`, `fired`), `marked`, last delivered version (observe), baseline (track) |
| activations | run, mode, unfilled members with slot indexes, slots, remaining count, continuation |
| resources | owning run, kind, site, phase (`armed`, `fired`, `cancelling`) |
| cleanup | per finished but unretired run, the rows it must clean up (A#2) |
| publications | savepoint edge, basis, handle count |
| pins | a count per computation or source; pinned while > 0 (Z#16) |
| forks | per fork marker, the child world and the owner scope |
| plus | the pending activation, the ingress queue, the released flag and the close state (Z#66) |

The formal model's `World` record has exactly these tables.

### 4.1 Identifiers

**Ids (R#5).** Row ids, run stamps and world ids come from the family
allocator.
- An id is **fresh**: it was never allocated in the family before, so it
  differs from every id any world of the family holds, and it is never
  reused. `world-id` names a world within its family.
- An item that takes several ids takes them as **one contiguous block**, in
  the order its transition states (T4: task, run, run scope; T17: resource,
  activation, wait edge; a fork effect: the child's resource, activation and
  wait edge, then the child world). Between items the counter may jump,
  because all worlds of a family draw from it.
- The engine relies on contiguity (a task's completion finds its run scope at
  `k + 2`, Z#70) and on the order of ids: T11's tie-break by least edge id,
  Z#59's same-site cut, the first armed waiter of a source, the innermost open
  explicit scope, and the stable order of close failures.
- Open: full correspondence of id assignment between engine and model across
  executions (L2-1b, §13.2).

### 4.2 Derived status of a computation

- `fresh`: it has never completed (`done-epoch = none`).
- `live`: not idle, `done-epoch = epoch` and `pending = 0`. Its result is
  available.
- `dirty`: not idle, not live, not fresh. Its result is unavailable.
- `needs-run`: `done-epoch ≠ epoch` and it has no current run.

A run `R` of `C` is **current** iff `R.epoch = C.epoch`, otherwise
**stale**. `C.run` is the latest run: only T5 and T11 create runs of `C`
and both set it, so `C` has at most one current run; retiring it (T13) clears
`C.run`.

**`pending` is exact:** it always equals the number of `C`'s in-edges with
`marked = true`. Marking a marked edge does nothing; removing or unmarking a
marked edge decrements the count in the same edit.

### 4.3 Re-entry points

When a computation run registers a `dep` edge at effect site `at`, the
edge's continuation is the run's own continuation only if the run holds no
finalizer (no open `finally`, no running finally clause), holds no
outstanding resource, and the await has mode `one`. Otherwise it is
`restart`: the next run starts from the beginning. (A continuation after an
`all` or `any` group expects the whole group, so one member's value cannot
resume it.)

`effect-index` starts at 0 for a run started from the body. A run resumed at
`E.cont` by T11 starts at `E.at + 1`, so its remaining sites get the same
`at` as in its predecessor. (Z#12)

### 4.4 Validity tokens

Every operation carries the token of what it acts for, and is refused if the
token is not valid. A refusal is reported as not accepted and changes nothing
(L4, Z#10).
- **A body effect or completion** carries the run's stamp. It is valid iff the
  run exists, holds the slice, and is in `normal` mode, or is `unwinding` and
  the slice runs its head finalizer (an unwinding run's slice is always its
  head finalizer's cleanup slice).
- **A fire** carries the edge id: valid iff the edge exists and is armed.
- **A resource fire** carries the resource id: valid iff the resource exists
  and is armed (a `cancelling` resource does not fire).
- **A resource acknowledgement** carries the resource id: valid iff the
  resource exists and no edge has it as debtor.

A finalizer boundary has its own, narrower capability: it admits only B8
effects (§8.3), on normal return, failure and cancellation alike. Cleanup
completion validates its origin, generation, sequence and boundary, then
invokes only the sealed continuation (T25). Hidden helpers, custom effects and
direct creation helpers obey the same check. (Z#66)

**Creation handles.** Every creation (T1, T3, T4) starts with one handle,
also inside a body, where the handle is the body's reference. Adopting an
existing computation in T3 adds one.

### 4.5 Finalizer state (Z#66)

A finalizer boundary records the body's pending outcome separately from the
published result. Entry marks a registered region active; only exit removes
it, on success or exception. A normally entered finalizer may wait in
`normal` mode; cancellation turns its admission into cleanup without
replacing or restarting the boundary. A cleanup waiter is reachable only
through its run: it cannot grant demand, make a computation current, or
install an activation or savepoint. Its origin is immutable world identity.
Mutable boundary and waiter containers are copied before a child edits them;
physical controls and callback authority are never copied (§10).

---

## 5. Effects and sources

A body reaches the world only through effects. `await` waits for a result,
`track` reads a signal and subscribes to it, writes and deliveries change
sources. This section says what each kind of thing does when it is awaited,
written or closed, and how a write reaches the computations that depend on
it without anyone seeing a half-updated graph.

### 5.1 Finality and consumption

**D1 – final.** A debtor is final when its value can never change:
- a task that has completed;
- a deferred that has been delivered;
- a closed source (T16);
- an unkeyed source with no handles and no live writer.

For an open source, both the model and the runtime test delivery of a
once-readable value; neither tests for the absence of handles and writers.
That this matches the last clause is open (§13.2).

**Rerun sources.** Explicit re-execution (`rerun!`, `trace/update`,
`what-if`, a public invalidation) is a write to a computation's implicit
*rerun source*, on which every computation that admits re-execution holds a
`dep` edge. Every computation admits replacement by T3, so computations are
never final, and T10 never finalizes a dependency on one.

**Cancellation of a task** makes it final with `err ::cancelled`. Its waiters
and current activation members receive that result, other armed dependencies
are invalidated, and observers see the final result; T10 then removes armed
dependency edges. T14 covers cancelling a computation's run.

**D2 – consumption.**
- A `wait` edge is removed when its activation is resumed or removed.
- When a `dep` edge's debtor becomes final, the edge is removed after its
  current delivery (T10).

**Edge phases.**
- A `dep` edge stays registered across deliveries. A fire moves it to `fired`
  and invalidates or delivers (T9). A delivered `dep` edge returns to `armed`
  with its new baseline in the same commit, unless its debtor is final; then it
  is removed.
- An `observe` edge is persistent. A fire delivers `(value, version)` to the
  host callback and records the version as `seen`. A fire whose version is not
  newer than `seen` does nothing, which rejects delayed duplicates.

### 5.2 Source kinds

Consuming operations (take, acquire) always create `wait` edges, also inside
computations; they are never dependencies. Every operation is one atomic
commit (D0).

| Kind | Contract |
|---|---|
| signal, cell | `write(X, v)` (T2); `track` makes a `dep` edge |
| deferred | `deliver(X, v)` once: fires every `wait` edge and finalizes the deferred. In a computation, `await` of a deferred is a `dep` edge, consumed at once if the deferred is final |
| mailbox | Unbounded by default. `post(X, v)` appends; `take(X)` is a wait edge. FIFO; each message goes to exactly one waiter, atomically; cancelling a waiter removes it from the queue order. On a closed, empty mailbox `take` fails at once with `err ::closed` |
| semaphore | `semaphore(n)` starts with `n` permits, maximum `n`. A successful `acquire` consumes a permit and delivers `:acquired`. `release` at the maximum is refused; otherwise it serves the first armed waiter or adds a permit. Cancelling a waiter removes it. On a closed semaphore with no permits `acquire` fails at once with `err ::closed` |
| stream, link | §5.3 |
| router | §5.4 |

**Per kind.**
- Awaiting a signal or cell reads its current value (T6). A computation records
  a dependency; a task takes a snapshot, and its transient wait member goes
  away on resume.
- Delivering a deferred fires its waiters and finalizes it. No computation
  could have consumed the undelivered value, so delivery starts no marking.
- Refused: writing a closed signal or cell, posting to a closed mailbox,
  releasing a permit on a closed semaphore, a second delivery (`:final`), a
  release at the maximum (`:over-release`), an append to or close of a closed
  stream (`:closed`).
- `track` applies to signals and cells only. Tracking a closed signal or cell
  in a current computation delivers its final value once and consumes the
  edge in the same commit.
- `await` of a mailbox is `take`. `await` of a semaphore, `await-all` or
  `await-any` with a mailbox or semaphore member, and `track` of any other kind
  fail the effect with `err` (no commit). A host read (T22) of a mailbox or
  semaphore is refused.
- An empty `await-any` has no possible winner and fails the effect.
- Pinning admits a computation, task or source.
- A host operation on the wrong kind throws at the call when the handle is
  bound; if its creation is still queued, the kind is checked when the item
  runs.
- **Draining a closed source.** A current run can still take a remaining
  message or acquire a remaining permit. Once the closed source is empty, the
  take delivers `err ::closed` and leaves no wait edge.

### 5.3 Sequences: links, streams and positions (C0–C3)

A **position** is a link: a once-cell of an asynchronous sequence. Awaiting
it gives `[v next]` (`next` the following position), `nil` at the end, or the
sequence's error. A link is realized at most once per world and never
consumed, so any number of readers can hold a position, store it and read it
again, and within its world they all see the same elements. Two handles of
one position in one world are `=` and hash alike. A fork copies the links
with the world, so a position that was still unrealized at the fork can be
realized differently in parent and child; a position of a released world can
no longer be read. A **stream** is a producer: `append!` and
`close!` change it, and its current tail is the next position to be realized.
A pull sequence (`aseq`) realizes its links on demand.

Rules:
- **Links (C0).** A link is owned by the root scope. It is final once realized:
  with `[v next]`, `end` (`nil`) or a memoized error. It is awaited like a
  deferred and never tracked.
- **Creation.** `create-link` makes a pull head (`[:create-link R L]` in a run,
  `[:create-link-top root L]` on the host). In a computation run it is a
  creation in the run's basis, adopted on re-entry when its captures and
  initial state are equal.
- **Pull realization.** A pull link carries a realizer `[f s]`. Demand on it
  while it is unrealized and has no realizer running (T6, T22) creates and
  starts its realizer task in the root scope, in one item `[:link-demand L K]`;
  at most one unfinished realizer per link. After the realizer completes (its
  T12), one item `[:link-realize L tag v N]` follows: tag 1 creates the next
  link `N` with `[f s']` and realizes `L` with `[v N]`; tag 0 realizes the
  end; tag 2 memoizes the error `v`.
- **Bounded retry after a fork (B3).** Once per link and world, a realizer
  that ends with the very `::forked` error its own world injected into its run
  at that world's first turn (§10.1) realizes nothing: the link stays
  unrealized, the retry is marked with the world's id on that world's copy of
  the link, and if the link is demanded a new `link-demand` follows in the same
  item (else at the next demand). The decision is taken at the realizer's T12,
  on the error path only. Every other error is memoized with tag 2: a wrapped,
  forged, fork-local or inherited `::forked`, one of a fresh attempt, and a
  second injected one in the same world.
- A cancelled realizer (T21) realizes nothing. A link nothing reaches any more
  (no handle, no edge) is not realized. A push link has no realizer: its stream
  realizes it.
- **`nil` as a source (Q7).** Coercing `nil` creates a fresh link of the
  current world, realized as the end in its creation; no realizer starts.
- **Streams.** A stream's state is its tail link; its owner follows §8.1; its
  creation item also creates the first tail (id = the stream's + 1).
  - `append(X, v)` is one item `[:append X v T]`: it creates the new tail `T`
    and realizes the old tail with `[v T]`. It is refused on a closed stream and
    once the root scope is closed (a released world's cleanup); no root-owned
    link is created after release.
  - `close(X)` / `close(X, err)` is one item `[:close X tag v]` (tag 0 end,
    tag 2 error for any non-nil `err`, `false` included) that realizes the tail
    and closes the stream; refused on a closed stream.
  - T16 (the owner's scope closes, Z#18) and, for a stream in a computation's
    basis, the computation's demotion realize the tail as `end` and close the
    stream inside that item.
  - A stream is not awaitable: readers hold positions.
- **Links and forks.** A link is a row, so a fork copies it with the world and
  each element is realized at most once per world. A realizer running at the
  fork continues in both worlds; in the fork it gets `::forked` where its run
  waited on a physical resource, then restarts once as above. The step re-runs
  from its start, so effects it issued before parking repeat: a step must be
  replay-safe up to its first resource park. If the cut falls while the
  resource is still armed, the fork makes its own injection (eligible there);
  if it falls after the parent fired the resource but before the step
  completed, the fork inherits that queued delivery, which names the other
  world, and the error is terminal there. A reader of a link whose `::forked`
  became terminal sees that error and memoizes it.
- **Merges (C2).** Links are not part of a mergeable fork's basis (L12); a
  stream the fork appended to is, so such a merge is refused.
- **Portable positions (C3).** A link carries `[stream-id index]`: an explicit
  `:id` as given, else an opaque automatic id of a reserved type (the family's
  number and the head's row id; refused as an explicit `:id`).

### 5.4 Routers (`pub`, `sub`)

A router splits one source into a stream per topic. `pub` creates it and
returns an opaque `Router` value; `sub` asks it for a topic and returns a
reply, a deferred that only the router settles, with a position at the
topic's tail.

**Creation.** `pub(src, topic-fn, {:multi?})` is an ordinary creation (H1,
§6.1). `src` is `nil` (an empty source that ends at once) or a
position (a handle operand, checked, waited for and kind-checked after
binding); anything else, and a `topic-fn` that is not callable (`ifn?`; a
keyword is accepted), is `::invalid :pub` at the call. In a body it runs
inline in the slice's item; on the host it is one item of the effective world
`H` (its home), with its seal checked at the call (`::sealed`). The `Router`
holds the family, `H`'s clearable anchor, `H`'s id and a cell
`[state id carrier t]`, `:pending` until the creation item moves it once to
`:published` (the router's id, an allowance in its generation and its
terminal link) or `:refused`.
- **The creation item** `[:router-create run R ctl T K S :running]` makes: the
  router row `R`; its control stream `ctl` and its topic streams, owned by `R`
  (in no scope, so no scope close ends them); its terminal push link `T`, a
  root-scope link without a handle; its worker task `K`, whose private cursor
  is `ctl`'s head.
- `K` is owned by the current scope `S` (a task run's, or the root scope on the
  host), with the close obligation registered on `K` and in `S.oblig`. In a
  computation run it is owned by the computation (its basis, no scope entry):
  the worker is bound to that run, never adopted, and T11's cut cancels it
  whether its creation lies in the suffix or the retained prefix. Every run
  makes its own router.
- Queued behind T21 the item is refused and the `Router` is `:refused`.
  Behind a seal, `R` is created terminal (`[:failed ::sealed]`), `T` settled
  with tag 2, with no worker and no obligation.

**`sub(Router, topic)`** is a constructing composite on its `Router` (§6.1).
Checks in order: the lexical finalizer domain (B8); a `Router`
(`::invalid :sub`); its family against the effective world `E` (`:lineage`);
a `:refused` one (`::released`); if pending: `:unbound` in a body, `E ≠ H`
`:lineage`, a gate B7, else a free caller waits (JVM; on CLJS `::released`
for a released `H`, else `:not-synchronous`); if published: `R` must be
inherited by `E` (`:lineage`). Then `E` admits it (`::released`, `::sealed`).
- The reply is a deferred of `E`, returned at once. It is a **read
  capability**: `deliver!` on it is refused `::invalid :reply` at the call
  (also while its item is queued), and an item that meets one refuses
  `:kind`. Only the router settles it.
- The item `[:router-sub st R d decision]` (`st` the subscribing run's stamp,
  0 on the host) decides: router running, `[:enqueue e]` appends `[topic d]`
  to `ctl` and `d` to the pending FIFO; router terminal, `[:late a]` delivers a
  fresh alias `a` of `T`; behind a seal, the reply is bound to a fresh link
  settled `::sealed`; behind T21 or with the router gone from `E`'s index, the
  reply is refused. An admitted `sub` keeps its `Router` reachable until the
  item has decided.

**Serving.** The worker reads `ctl` and the source in one `await-any`.
- A control element `[topic d]` is served FIFO (`d` must be the pending head)
  in one item `[:router-serve R d s p fresh?]`: the topic's stream `s` (made on
  its first `sub`) and a fresh position `p` at its tail, delivered to `d`. The
  topic's key methods (user code) run before anything is made or written; a
  `sub` they made on the same router is detected at the commit and fails the
  serve `::invalid :reentrant-sub`, which fails the router.
- A source element `v` is appended to the existing streams of `(topic-fn v)`
  (with `:multi?`, of each topic in the returned collection), one `[:append]`
  each, so a routing that fails part-way keeps what it routed.

**Outcome.** The worker stages `[:ended]` at the source's end and
`[:failed o]` on a source error or a `topic-fn` throw (a `nil` or `false`
throw included), in one item `[:router-stage R tag o]`, read by its T12.

**The close obligation** runs once per world copy, inside the transition that
triggers it: (a) the worker's T12; (b) its T14 (also T11's cut and T21's
cancellation of a kept owner); (c) T16 of its scope, after the scope's tasks
were cancelled, for an id still registered (ascending id). In order:
1. the state;
2. the tagged internal close of `ctl`, then of the topic streams in ascending
   id (`[0 nil]` or `[2 o]`; the tag is never inferred from `o`, so a CLJS
   `nil` throw stays a failure, unlike the public `close!`, which reads `nil`
   as the end);
3. `T` realized with tag 0 or 2;
4. in phase `:live`, a fresh alias of `T` to each pending reply in FIFO order
   (nothing in phase `:release`, T21's wind-down);
5. the unregistration; then `R` keeps only its state and `T`.

While a router's obligation is registered, in every committed state, its
worker has a run that is not done, unless the world is unborn and the
obligation is owed. Two routers with registered obligations have distinct
workers.

**Unborn worlds owe their obligations.** A savepoint instance before
activation (§11.1) executes no router obligation. One raised while unborn
(by T28, T14 of a host `cancel-task!` on an owner rebound into the instance,
T12 or T16) is *owed*: `R` stays `:running`, its id in the world's owed set.
At the activation (S4) the owed obligations run first, as `:cancelled` in
phase `:live`, in ascending router id, before the pending savepoint fires.
At a discard (E4) they are dropped unexecuted. `release-world` of an unborn
instance is always its E4 discard, never T21. An activation whose pending
savepoint is no longer armed is refused (`:missing`); the instance stays
unborn and keeps what it owes. After E4 the engine reclaims the discarded
world's router graph physically (F3): a held `Router`, reply or world reaches
none of that work, a `sub` on such a `Router` stays refused with
`::released`, and a pending reply reads `::released`. A T19 reaching the
released world afterwards is refused inside its item. Verify journals record
each executed obligation as **supply** on the outermost item containing its
trigger.

**Lifetime.** A `Router` has no `release!`; dropping the last one ends the
router's generation (T19, a collection action queued in `H`). A late `sub` on
a held terminal `Router` is served with an alias of `T`, which outlives the
router. A fork copies the router index by value, and each world resolves its
own copy (its own worker, streams and pending replies); a live descendant of a
released `H` keeps serving its copy. T21 revokes the world's count on the
generation; the world's finish clears its index.

### 5.5 Resources: offload, external operations, `await-op`

**Offload.** `offload(f)` arms a resource that runs the plain function `f` on a
host executor, outside every world, and parks the run on a `wait` edge.
- When `f` returns or throws, an ingress item fires the edge.
- Cancelling the run interrupts `f` on a best-effort basis.
- The resource is joined when `f` has actually returned.
- `f` must not call into the world synchronously; it may enqueue ingress.

**External operations.** Arming `external(f)` parks the run. After the commit
the engine calls `f` under the gate with a one-shot completion callback;
registration must be finite and non-blocking. The callback accepts a value or
error, fires and acknowledges the resource, also after world release. If
registration supplies a cancel function, cancellation calls it under the
gate. A reply of `:joined` acknowledges physical exit at once; otherwise
acknowledgement waits for completion and the cancelled run drops the value.
Only the registering world owns the physical controller; a child inherits a
dormant descriptor (§10.1).

**`await-op` (C1).** `(await-op op)` runs a partial-CPS op
`(fn [resolve reject])` as a resource of kind `op`, started on the world's
executor after the gate, with the run's bindings (B10) and the originating
world.
- Start and cancel are arbitrated atomically: cancelled before it started, it
  never starts and is acknowledged at once.
- During start the op registers cancel hooks (`on-cancel!`); a registration
  after cancellation runs at once. Cancel runs each committed hook once, on
  the executor, or on the dispatching thread when its submission fails.
- The first `resolve`/`reject` fires the resource (T18). It is acknowledged
  (T15) only when start has returned, every committed hook has returned and
  the op settled. Adapters settle only after their own host work has finished.
- Acknowledgement and cancellation contend on the op's controller: once the op
  is physically done, the acknowledgement is claimed and a later cancellation
  commits no hook; a cancellation that commits its hooks first holds the claim
  back until they return. A hook therefore never starts after the claim.
- `{:detach? true}`: cancel acknowledges at once and later results are
  dropped.

**`idle?` (C1)** is a host snapshot: nothing runnable, no cleanup queued, no
outstanding resource in any phase, nothing dormant, no queued ingress. Parked
runs may remain: idle is not completion.

**Joining a task.** A task is complete when it has a result, its run has
retired, and its run scope has been removed or never materialized (scope
completion follows removal, including the counted forks of the task's scopes,
F2). Computations the task created, and the work they own, are joined at
world completion.
- `on-joined` takes a task handle in its target world and calls the callback
  once, after the gate, when the task completes or when its world completes
  (including an abandoned unborn instance).
- The target world is read once at the call; its item answers a completed
  world before resolving the handle, so a join queued behind the world's
  release is delivered even when the task's creation was refused. A join on a
  task whose creation was refused is delivered at world completion. A join on
  a pending handle from a holder of the home world's gate is appended behind
  the creation. The caller may withdraw.
- `await-joined` is the blocking JVM form. Joins are admitted after release,
  allocate no row, edge, handle or id, and do not travel to a child at a fork.

### 5.6 Track intervals (R#22, W#12)

`track` returns an **interval**: the old value the site last saw, the new
value, and when known the edits between them. Incremental combinators use the
edits to update instead of recomputing; anything that cannot vouch for them
says "unknown" (`nil`), and consumers fall back to the new value.

Each `track` *site* in a run (identified by its effect site `at`) has its own
edge with `baseline = (value, version)`: the state its creditor last observed
there.
- **First track at a site** creates the edge with the current state as
  baseline. The creditor receives an `Interval` with no old endpoint,
  `new = value` and `deltas = nil`. A task snapshot has no baseline either. The
  accessor returns nil for an absent old endpoint; presence is independent of
  the value, so an observed `nil` is still a baseline.
- **Delivery after a fire:** the creditor receives
  `⟨old = baseline value, new = current value, deltas⟩`, and the baseline
  advances.
- **Re-entry (T11)** moves the baselines of removed suffix edges into
  `C.adoption.baselines`, which keep retaining their debtors, so a suffix
  debtor stays cached until the new run reads it again or completes without
  it. A suffix site the new run tracks again consumes its entry; otherwise it
  is a first track. The map goes with the adoption basis and is bounded by the
  number of suffix edges.
- **Old endpoint:** a delivered interval has one exactly when its site has
  received an earlier state of the source. A `dep` member wired but never
  delivered (a read in a stale run, wired by T7 as T6; a losing member of
  `any`) records the source's state as its edge baseline, but its site has not
  received it: a T11 resume at that edge, or a read that consumes its adoption
  entry, delivers no old endpoint and unknown deltas. A re-read site keeps the
  state it last received.
- **Deltas** concatenate the recorded shallow operations in source-version
  order, from the last observed version through this read. A first read, a
  gap from truncation, or a replacement without recorded operations gives
  unknown deltas (`nil`). An empty vector certifies "no change" only when both
  endpoints are equal and the baseline is present.
- **Delta log.** A source keeps its log back to its oldest armed baseline,
  truncated at a constant bound `B`; a truncated range gives `nil`.
- **Explicit updates.** `swap-deltas!` takes `[new ops]` with `ops` nil or a
  vector. The engine checks only that shape; supplying ops promises that
  `(reduce apply-delta old ops)` yields `new` itself, up to the collection
  types later deltas address. `swap-deltas!` and `swap-changed!` run
  `swap!`'s preflight before the updater (on a closed source they throw
  `::closed` and the updater never runs); a write refused afterwards throws
  its condition. An invalid result leaves the outer write's value, version and
  log intact; writes the updater made itself stay committed. If the updater
  writes the same source itself, the update records unknown deltas and, as
  `swap!`, replaces the nested write's value.
- **Shallow vocabulary.** `apply-delta` applies `:add`, `:remove`, `:update`,
  `:replace` and a top-level vector `:move`. Paths are vectors and apply at the
  parent `(get-in coll (pop path))`. A vector parent takes `:add` at an integer
  `k >= 0` (`k >= count` appends) and `:remove`/`:update` at `0 <= k < count`;
  a map parent takes any key; a set parent takes `:add` and `:remove` of the
  element. The empty path adds to a vector or set, empties a collection that
  has an empty value (a record or map entry refuses), or replaces the value.
  `:add`, `:update` and `:replace` need `:value` (nil is a value). A longer
  path needs every intermediate key present. Anything else throws
  `::sp/invalid {:reason :delta :op op}` before any change. A wrapper applies
  through its own operations.
- **Deltas are claims.** Deltas from `swap-deltas!` and in manual intervals can
  be false, even on an interval `track` delivered; an equality check after
  application catches wrong values, not wrong shapes, and typed deltas are
  verified the same way. Transforms give `TypedInterval` values describing the
  supplied endpoints, without provenance. Before taking a shortcut, a consumer
  must have seen the old endpoint, match its version when supplied, match the
  algebra and check that the delta is valid; if a check fails, recompute from
  the new endpoint and update its baseline.
- **Junctions.** An `Interval` that `track` delivers to a computation carries a
  private token, the delivering world's `[family source world]`, excluded from
  equality, lookup and printing (`commit` keeps it). A task's snapshot has no
  baseline, version or token. `merge-intervals` and the shortcut of
  `as-interval-with-old` carry known deltas across a junction only if the
  tokens agree (both absent, or equal) and the junction is identical
  (`identical?` endpoints) or authoritative (one token, both versions known and
  equal). Otherwise `merge-intervals` gives unknown deltas (first baseline,
  last endpoint and version, the second leg's token; unknown absorbs) and
  `as-interval-with-old` diffs or replaces, without a token. A track edge's
  old endpoint is the value it delivered last, so successive deliveries meet
  identically.

### 5.7 Coherence and scheduling (R#6, V#1, V#2, W#1, W#7)

A write must never let a computation consume a mix of old and new values.
The engine marks everything downstream of a write as pending in the same
commit, and a computation's result is consumed only once it is settled again.

1. **Mark.** In the same commit as a write to `X`:
   - every `dep` edge on `X` fires (T9), and every `observe` edge on `X`
     delivers (Z#9);
   - for every computation whose `dep` edge on `X` fired (it was armed), and
     every computation reachable from those through `dep` edges, each in-edge
     from a computation being marked is set `marked`, which increments its
     creditor's `pending`. A fired (unarmed) edge starts no marking.
2. **Settle.** When a computation `D` settles (becomes `live` or idle, or is
   removed), each marked out-edge of `D` is unmarked and decrements its
   creditor's `pending`.
   - **Version check:** before unmarking an armed `dep` out-edge, compare the
     version it last consumed with `D.version`, and fire it (T9) if they differ
     or it never consumed one. Observers receive the new version as in §5.1.
   - **Delivery:** whatever the version, an out-edge that is an unfilled member
     of an activation of its creditor's current run is delivered (T9); that run
     is waiting for `D`'s coherent result. This is not an invalidation.
   - **Unchanged:** if `D` reaches `pending = 0` with `done-epoch = epoch` (a
     current run that has not completed does not count), it becomes `live`
     again without running, with the same version check. For example `D` may
     have completed with a changed value while pending, and only now deliver it.
   - The formal model settles on coherent results and omits settlement on
     demotion and removal; whether this is observably equivalent is open
     (model reading B5, §13.2).
3. **Invalidation is an epoch step.** A `dep` fire into `C` that is not a
   delivery sets `C.epoch += 1`, per fire (two sites fired in one commit add
   2; epochs are compared only for equality). T3's epoch step is this step for
   the rerun source, not a second one. `C`'s current run becomes stale and `C`
   needs a run. A delivery into an activation of a current run does not change
   the epoch.
4. **Stale runs cannot consume or publish (W#1, I13).**
   - Currency is checked at delivery, including a settled member at wiring. A
     stale run parks with its slots unfilled. Each armed, settled `dep` member
     fires once as an invalidation and stays available for T11. A consuming
     read leaves the value or permit available.
   - A completion by a stale run does not set the result; the run is retired
     (T12).
   - A stale run is cancelled when its replacement starts (T11).
   - A replacement publishes only if it is still current at completion,
     including after cut-induced invalidations.
5. **Dirty results are unavailable.** A computation's result is consumed only
   when it is `live`. Awaiting one that is not parks the creditor's activation;
   the T6 fast path does not apply.
6. **Blocked.** An entity (computation or task) is *blocked* when its current
   run is parked and every member edge of its activation has as debtor a
   source, a resource (offload, external wait), or a blocked computation or
   task. This is a least fixpoint, so a cycle of tasks waiting for each other
   is a user deadlock, not "blocked". No rank is needed and there is no depth
   bound; the engine switches to an exact iterative walk at depth 64.
7. **Eligibility (Q11).** A computation that needs a run is *eligible* when
   every dirty computation it depends on is settled or blocked.
   - If all are settled, this is topological order and no run is wasted.
   - With a blocked debtor, the computation runs its coherent prefix and parks
     at its first await of a dirty debtor (rule 5).
   - A parked run is not re-admitted until one of its activation's edges
     fires, so an unchanged prefix never repeats.

---

## 6. Host operations: what a caller sees

The host (threads outside every body, UI event handlers, callbacks) talks to
a world through its ingress queue. Every operation is an item; whichever
thread gets the gate processes items for a bounded time and then hands the
rest to the world's executor. This keeps three promises: a world's history is
a sequence of atomic items; no host thread ever waits for a world, except a
two-world item waiting for its second gate; and queued work is never
stranded.

### 6.1 Submitting work (H1)

**H1 – enqueue.** Every host operation is an ingress item on the world's
multi-producer queue: `write`, `deliver`, `post`, `spawn`, `observe`, handle
drops, resource fires and acknowledgements, cross-world deliveries.
Enqueueing never waits for the world.
- **Nested same-world operations.** A host operation of `W` issued from inside
  a host item of `W` runs in that item (the held-gate path). A host `fork!` of
  `W` from inside a host item of `W` therefore commits in that item: the fork's
  cut and the item's earlier host work lie at one point of `W`'s history. With
  the default owner, the child is handed off after `W`'s gate is released
  (F7); a fork with another owner keeps its caller-side handoff.
- **`send-world!` always enqueues**, also to the world being processed: issued
  from inside an item, callback or slice of `W`, its function runs later as an
  item of `W`, never in the current one.
- **Effective world.** An operation that names no world acts in
  `current-world`: the slice's world inside a body, else the bound `*world*`,
  else the world whose gate the thread holds (a host item or callback), else
  the process-wide default world set with `set-default-world!` (held until
  replaced or cleared with nil; releasing it is the caller's). The default
  comes last, so a callback of another world still creates in that world, and
  `(with-world nil …)` does not opt out of it. An operation on a handle that
  falls back to the handle's own world when the caller selected none (kind
  inspection, unary `sequence`, `sub`'s admission) keeps that fallback: the
  default never replaces it. A composite that creates in the default world
  checks its operands against that world. This covers `signal`, `mailbox`, `semaphore`, `deferred`, `stream` (whose
  one-argument form takes a world or the options, decided by `world?`), `spin`,
  `task`, the host path of `aseq` and `(sequence nil)`, `atom`, `pub`, and the
  origin of `close-world!`. A creation is an item of the selected world, never
  a synchronous call into it, so a callback under one world's gate can create
  in another. A refusal for a missing or wrong world, and B7's refusal of a
  synchronous call, name the target world's id (else the bound world's,
  else, when no world is processed, the default's) as `:world` and, when it
  differs, the processed world's id as `:processing`.

**Unbound handles.** A creation returns its handle at once; the handle is
*pending* while the creating item is queued or being processed (a top-level
creation runs or appends its item at the call; only the drain is deferred).
Nothing on a pending handle runs inline. A handle's cell is *bound* (a row),
*pending* (no row yet, creation not refused, including an alias whose
creating item is still binding it), or *refused* (only by T21, for good).
Every operation checks, in this order and before any probe, journal entry or
allocation: a handle; its family (`:lineage`); the handle object not let go
(`::released`); the creation not refused (`::released`; commands keep their
probe path and are refused in their item with `:unbound`; `on-joined` joins at
world completion; `resolve-ref` and `in-world` follow their own order below).
Then, for a pending handle:
- **In a running body or slice:** refused `::invalid :unbound` (the creating
  item cannot run before the slice yields), except the blocking reads `value`,
  `deref` and `await-joined`, which keep B7.
- **From a world other than the handle's home** (a creation or composite in
  another world, an explicit-world derivation): `:lineage`, since that world
  can never inherit the row.
- **Commands** (`write!`, `reset!`, `deliver!`, `post!`, `release-permit!`,
  `append!`, `close!`, invocation, `rerun!`, `cancel-task!`, `detach-to!`,
  `unpin!`) and **callback registrations** (`value-async`, `observe!`, `pin!`,
  `on-joined`, `render!`) from a holder of the home world's gate are appended
  behind the creation and return without inline turns (H2); from any other
  thread they already queue behind it. An invocation of an alias whose kind is
  unknown is one command that delivers or posts by the bound row's kind. A
  registration resolves its operand once, in its item: if the creation was
  refused or the handle let go meanwhile, its callback gets `::released` once
  (thrown instead to a caller whose own call runs the item); a queued `pin!` is
  dropped, `unpin!` and `cancel-task!` do nothing. A registration withdrawn
  before its item runs installs nothing.
- **Synchronous values** (`value`, `deref`, `position`, `ready?`,
  `position-id`, `permits`, `fork-local?`, `owned-task?`, `swap!`,
  `swap-deltas!`, `swap-changed!`, `compareAndSet`, the watches, unary
  `sequence` of an alias of unknown kind, `dom.router/start!`) and
  **constructing composites** (the sequence functions, `parallel`, `race`,
  `timeout`, `attempt`, `absolve`, `accumulate`, `swap-await!`, `pub`, `sub`,
  and the internal rate operators) need the creating item now. A thread
  holding any gate is refused (B7, `::invalid :host-call`). A free JVM thread
  waits for a host item of the home world queued behind the creation (subject
  to the capacity contract, §6.3; an offload function must not). On CLJS it
  gets `::released` for a released home, else `:not-synchronous` when the world
  is not inline or the turn misses the item; nothing is allocated. A composite
  checks every user operand, then waits, then checks their kinds, before it
  converts, tags or allocates anything; what it makes itself (a timer, a
  tagged position) is made in its world ahead of the work that reads it. A
  collection given as one sequence source is data.
- `render!` is a registration: its root is checked against the requested world
  and that world admitted for an observation (`::sealed`, `::released` also from
  its own cleanup slice) before anything is allocated. `start!` checks its
  signal in the order above, decides its initial write in one item of the
  signal's home, and installs its listener only after that write.
- `world-ref`, `in-world`, `resolve-ref`, `release!` and unary `sequence` of a
  position take a pending handle without waiting; `release!` lets go of a
  refused one too, also after its home completed.
- **`resolve-ref` and `in-world`** check: the family (`:lineage`); for
  `in-world`, the handle not let go (`::released`); the lineage (`:lineage`: a
  bound row must be created or inherited by the destination, a pending creation
  resolves only in its creating world); the destination's liveness
  (`::released`, except in a run's own slice of the destination, Z#40); then the
  creation not refused (`::released`).
- A queued item whose operand's creation was refused, or whose handle was let
  go, is decided in its item as above; no composite is ever queued on a pending
  operand.

### 6.2 Handles, commands and their answers

**Handle admission.** Every operation on a handle checks, before it reads the
handle's mutable cell: that the operand is a handle; then its family (fixed
data, read without the gate) against the family of the world the operation
acts on (the running body's world; the world `in-world` names; for kind
inspection the current world; outside a body the handle's own world); then the
cell. This holds for commands and invocation (`(d v)`, `(mb v)`), IAtom
interop, host reads and callbacks, body effects, `world-ref`, `in-world`,
`release!`, pins and watches. A handle of another family fails
`::invalid :lineage`, live or released, whatever its kind. Within its family
the cell decides: a released handle fails `::released` (a second `release!`
does nothing), then the kind of a bound row. Whether a row lies within a
fork's cut is decided by the operation (for a command, in its item).

**Commands.** `write!`, `post!`, `deliver!`, `append!`, `close!`, `rerun!`,
`release-permit!`, `activate!` and `detach!` are commands: one host item each.
Admission (handle admission, a released or sealed world, the B7 domain) is
checked at the call and throws; then nothing was submitted. The decision is
made under the gate, and the call returns what it observed of it:
- `true`: the item committed during this call;
- `false`: it was refused during this call, with no state change and a refused
  journal entry carrying its reason;
- `nil`: submitted, but this call saw no decision. Another drainer may already
  have decided it, or the caller's bounded turn ended on older work. A caller
  never resubmits because of `nil`: two racing `deliver!` calls may both see
  `nil`, and exactly one delivery commits.

A command issued by a thread that holds the target world's gate runs inline,
ahead of every queued item, and always returns `true` or `false` (unless its
operand is pending: then it is appended behind the creation). A caller that
needs the outcome submits the command from an item of the target world
(`send-world!`, addressing the handle with `in-world`), where it decides
inline; `host-call!` gives the same on a JVM host thread and on an inline CLJS
world without a backlog.

Interop keeps its contracts:
- `(d v)` returns `deliver!`'s status.
- `reset!` returns the value and does not wait for the decision: a refusal
  decided during the call throws its condition (`::released`, `::sealed`,
  `::closed`, or `::invalid` with the reason); a queued `reset!` is decided as
  `write!` is (journaled only).
- On the JVM `swap!` returns the new value, so its caller waits for the
  decision (as `host-call!`) and throws any refusal, which is journaled once. On
  CLJS `swap!` needs a synchronous answer; on a world that is not inline it is
  refused before submission (`::invalid :not-synchronous`). A probe refusal or
  a closed source is decided before the updater runs; after it, the write is
  decided against the world as the updater left it (an updater that sealed or
  released the world refuses the write). An updater that throws aborts the
  command: no commit, no refusal.
- `compare-and-set!` returns false on any refusal.

**Conditional writes.** JVM `compare-and-set!` and `swap-await!`'s versioned
write are one host item each: the probe and refusal order below, the open
check, then a comparison on the probe's read-only view of the row (`identical?`
to the expected value; for `swap-await!`, equal to the snapshot's version),
and T2 only on success. A failed comparison changes no version, deltas,
observers or watches; it is journaled as the diagnostic `[:cas-stale s v]`,
neither accepted nor refused. At every lifecycle boundary a conditional write
decides the world-shut check as the unconditional write it stands in for: from
the host a seal landing between admission and decision refuses it (so
`compare-and-set!` gives false although the expected object still matches); in
a run's own slice a seal does not refuse it; after T21 the cleanup exception
applies (Z#40). CLJS handles implement no `compare-and-set!`.

`swap-await!` reads a `[value version]` snapshot of its source inline in its
task's slice (no effect, edge or reply cell), after the kind check and
`swap!`'s preflight, so `f` never runs on a wrong kind or a closed source. It
awaits `f`, then writes if the version is unchanged: a stale attempt reruns
`f`; a refusal (a close during the await; a released handle; a row outside the
lineage) fails the task with its condition and never reruns `f`. A seal during
the await does not refuse the write: it is the task's own. A task copied into a
fork compares against the fork's version.

**The probe.** A command's item examines its operand once, without side
effects. It reads the cell's row pointer and released slot together under the
cell's monitor (the one `release!` takes for its flip), then, under the gate,
resolves lineage and the row through the world's read-only view. This snapshot
is the command's linearization point against `release!`: a flip before it
refuses the command, a flip after it does not. An accepted command
materializes the validated row and commits, without consulting the handle
again. The first failing check is the reason:
1. world shut: `:released` (T21 landed while the item was queued) or
   `:sealed`, skipped in a run's own cleanup slice after T21 (Z#40) for
   `write!` and its interop and conditional forms, `post!`, `deliver!`,
   `close!` and `release-permit!` only;
2. `:released-handle`: the handle was released;
3. `:unbound`: the creation was refused or has not committed in this world;
4. `:lineage`: the row is not in this world's lineage;
5. `:removed`: Rule R removed the row;
6. `:kind`: a handle pending at admission bound to a row of another kind;
7. the command's own state: `write!`/`post!` on a closed source (`:closed`);
   `deliver!` on a final deferred (`:final`); `append!`/`close!` on a closed
   stream (`:closed`); `release-permit!` on a closed semaphore (`:closed`) or at
   its maximum (`:over-release`); `detach!` of a done task, into a closed
   scope, into a cycle or against the fork-local rule (`:done`, `:scope`,
   `:closed`, `:owner`, `:cycle`, `:fork-local`); `activate!` of a world that
   is not unborn, was released or lost its pending resource (`:born`,
   `:released`, `:missing`). `rerun!` has no own-state refusal and commits even
   when an invalidation is pending.

Reasons 2–4 are handle-local: the row model would accept the operation, so
they are journaled as diagnostics `[:refused-local item reason hid stamp
evidence]` that replay skips. With verification on, every handle has an
identity; flips and probe snapshots take stamps from one per-family counter
inside the cell monitor; the flip records `[:h-release hid stamp]`, a binding
`[:h-bind hid stamp creator row]`, and an accepted command carries its probe.
These records belong to the family, so one written after the world completed is
kept. The oracle checks them in a separate pass: no commit after its handle's
flip, a `:released-handle` refusal above a flip, an `:unbound` refusal before
the handle's binding, a `:lineage` refusal of a row the cuts do not inherit.
The other reasons are ordinary refused items checked by the model.

**Callbacks.** A registration (`value-async`, `demand!`, `observe!`,
`on-complete`, `on-joined`, `observe-close!`, `on-revision`) has a claim flag.
Every delivery path claims it immediately before invoking the callback;
withdrawal clears it at once. After a withdrawal returns no new claim
succeeds; a claim won before it may still run its callback. One-shot
registrations deliver at most once, and exactly once when never withdrawn and
the outcome occurs; `observe!` coalesces to the newest pending value. A
release racing a registration is decided at the calling thread: if that
thread itself observes the release during the call (at admission, or running
its own item), the call throws `::released` and no callback runs; otherwise
the call returns and the callback gets `(cb ::released true)`. `demand!`
routes it to `:on-error`.

### 6.3 Turns, handoff and threads (H2–H4)

**H2 – bounded combining.** After enqueueing, the host thread *tries* the gate.
- **If it wins,** it processes work from the head of the queue, at most a
  constant budget of ingress items and slices. With nothing queued its own item
  runs first; with older items queued its item goes behind them and may remain
  queued after the turn, then running with queued-result semantics (its throw
  is reported, Z#78). Host callbacks (H3) count one unit each, so a callback
  that writes a source it observes still lets the turn end. Each slice is
  finite (B9). A turn may also end after a time slice, checked between units,
  callbacks included; a batch of callbacks split this way runs its rest in
  order before any later callback, though the next turn's items and slices may
  commit first. If work remains, the thread schedules the world's drainer on
  the world's executor and releases the gate.
- **If it loses,** it returns at once.
- **Inline turns are optional.** A world created with `:inline? false` runs no
  user slice on host threads (for UI threads). A JVM thread inside
  `without-inline-turns` that holds no gate does the same for its own
  operations. Such operations are enqueued, handed to the drainer and return
  without waiting (queued-result semantics). This relies on the executor
  running handoffs asynchronously; an executor that refuses them gets the
  fallback runner. A thread inside a gate ignores the setting (H1's held-gate
  path, H3, H4 and B7 are unchanged); the setting belongs to the thread, not a
  dynamic binding, so it never reaches a slice (B10). Return and commit are
  independent: the item may commit before or after the call returns. An
  opted-in caller observes:
  - a bare `gated`/`host!` item returns nothing and throws nothing to its
    caller; its throw is reported by the processing thread;
  - commands return what they return on a non-inline world (`reset!` and
    `write!` their value) without waiting;
  - `value-async` and `observe!` return their withdrawal fn without waiting; a
    withdrawal queues after the registration;
  - a creation returns a handle that stays pending until its item commits;
  - `release-world!` returns nil without waiting;
  - a `host-call!` client (`swap!`, `get-in-world`, `fork!`, `consume!`, …)
    still waits for its reply, but an interrupt ends the wait even for an
    uncontended item; the item still runs later, unreported. A host fork
    schedules the child's inherited work from its own item, so an abandoned
    reply does not strand it;
  - a moved host item function runs under the drainer's dynamic bindings, not
    the caller's (bodies are unaffected: creation captures the caller's frame,
    B10).

  Inline callers of the same world may still process an opted-in caller's
  items. No transition changes: opting in only chooses another legal commit
  order.
- **Release and queued items.** Once T21 has committed, a host operation is
  refused at the call with `::released` (internal items such as
  acknowledgements and terminal subscriptions are still accepted). An item
  admitted before T21 but processed after it decides in its item:
  - source changes (`write!`, `deliver!`, `post!`, `release!`, `append!`) and
    creations are refused (no change, a refused log entry; a creation's handle
    stays unbound);
  - a pin or observation creates no root: a refusal still in its caller's frame
    throws to that caller; an observation revoked elsewhere delivers
    `::released` to its callback; a revoked pin is dropped; neither logs an
    item; a queued `value-async` delivers `::released`;
  - a queued registration, `unpin!` or `cancel-task!` on a refused or let-go
    operand resolves it once (§6.1), and `on-joined` is delivered at the world's
    completion;
  - world-state operations (`swap-world!`, `assoc-in-world!`, …) and the
    functions of bare `host!`/`host-call!`/`send-world!` items run.
- **Collection actions never drain a world.** A JVM Cleaner action or a JS
  FinalizationRegistry callback never runs a world turn, user code or an
  application executor. Other work it needs becomes an ingress action that
  keeps its own admission rules (T19 is a host item, refused after release;
  S7's item submits and journals nothing once T21 was published; an owner's
  acknowledgement of a collected child is internal, admitted after release).
  On the JVM the callback only submits that work to the engine's own executor;
  on JS it enqueues and hands the world off as a macrotask. Work on user values
  (the savepoint layer's fork-count eviction, keyed by a user's address) also
  runs off the collector. **Exception:** bounded internal metadata updates stay
  on the collector: lifetime-index updates for a collected watch owner or
  capsule; a collected world clearing its capsule index (then possibly waiting
  briefly for the family ownership monitor); a collected atom requesting a
  sweep in each of its family's worlds; a collected fork token marking its cell
  dead and requesting pruning; the savepoint seed-count and DOM
  constant-cache evictions; submissions to the metadata executor.
- **Two-world items (2026-12-03).** `merge!` and `transfer!` decide under the
  gates of two worlds of one family. Gates are totally ordered by (family
  creation sequence, world id). The item is issued on the world first in that
  order and, at top level (holding no other gate), waits for the second gate.
  The first gate of a merge is the parent's; of a transfer's move, the first of
  old owner and child. A thread in a nested entry never waits for a gate: a
  two-world item it reaches is queued on its world again once the thread's
  outermost gate is left, so it runs at top level. Code running under both
  gates of a merge (its resolver, a watch fired by an adopted write) counts as
  nested. A nested merge or transfer reaching its second gate tries it and
  refuses if it is unavailable. Metadata jobs (MVCC version pruning,
  handle-token drops, atom sweeps) and the census only try gates, retry later
  and hand off; they create no ingress or runnable work and do not invalidate
  quiescence.
- **What H2 guarantees: no deadlock**, meaning no cycle of waits. A thread
  waits for a gate only inside a top-level two-world item, holding exactly one
  gate that precedes the awaited one, so every wait goes up the total order.
  Host callers waiting for a reply hold no gate, leaf monitors are never held
  across a gate wait, and B7 refuses `host-call!` under a gate. Each holder that
  is not waiting releases its gate after a bounded turn. **Not guaranteed:**
  starvation freedom (the JVM gate is a non-fair lock, so a waiting two-world
  item can be overtaken indefinitely without a fairness assumption) and
  latency (an inline caller may spend its whole budget). No host thread blocks
  on a world except a top-level two-world item waiting for its second gate.
- **Handoff.** After releasing the gate, a thread re-checks the queue and, if
  it is non-empty and no drainer is scheduled, schedules one. Queued work is
  never stranded.
  - The scheduling claim belongs to that submission until its drainer starts.
    If the executor refuses the submission (throws), the drainer runs on a
    fresh platform thread (JVM); the caller sees no error.
  - A holder hands off after releasing the gate also when its own item throws.
  - A turn hands off before its after-gate actions, so the ingress they enqueue
    has a drain scheduled.
- **After-gate lanes.** Work a gate leaves for after its unlock runs in two
  lanes, in order. The **engine lane** first: world handoffs, two-world items
  queued again, a closed world's terminal publication and owner
  acknowledgement, the close joins of the built-in close adapter, and
  deliveries to `await-complete` and `await-joined`. It never blocks and never
  runs a turn or user code on the unlocking thread. The **action lane** second:
  user callbacks and observers, and starts that run user code (offload and
  `await-op` starts, `on-cancel!` hooks, a cleanup operation's `:register`).
  Under an enclosing gate, both lanes pass to that gate in order.
  **Invariant:** a user callback runs only after all engine-lane work of its
  unlock has been dispatched, so a parking callback can delay only later user
  actions of the same unlock. (A callback that blocks on work needing the
  executor it occupies can still starve that executor; see the capacity
  contract.) `await-complete` and `await-joined` register without inline
  turns, and register nothing when the outcome is already announced.
- **Callback threads.** Callbacks delivered under a gate (H3: `observe!`,
  `value-async`) run while the world is processing and must not block (B7).
  After-gate actions run after the unlock of the gate where they became due,
  on the unlocking thread (a drainer, or a host thread that combined inline).
  A registration queued as an item (`on-complete`; `on-joined` of a live
  world's task) follows its target's gate, possibly after the registration
  returns. A registration delivered at once (`on-joined` of a task of a
  completed world, `observe-close!` of a published report, `on-cancel!` on a
  cancelled op) runs as an after-gate action of the innermost enclosing gate
  when the thread holds one, otherwise synchronously. Cancellation hooks,
  offload functions and `await-op` starts run on an executor's worker, once
  each; a failed submission runs the hook on the dispatching thread and fails
  the offload or start. An after-gate action must not wait for a host thread to
  make progress, since it may be running on that thread; it may wait for engine
  progress, subject to the capacity contract. A thread is *in dispatch* while it
  holds a gate or runs user code the engine invoked, including code synchronous
  inside it; an engine-dispatched callback is not a synchronous caller.
- **Completion is announced only after the terminal publication.** A world's
  complete mark is set under its gate once its runs, cleanup and owned worlds
  have retired; on its own it announces nothing. The announcement is one atomic
  transition of the world's completion registrations from the pending list to
  "announced", in the engine lane after the report and the verify commit and
  before the owner acknowledgement, so an owner's completion is announced only
  after its owned worlds' (structured completion). `await-complete` and other
  engine waits are delivered in the engine lane; public `on-complete` callbacks
  run in the action lane after the close observers. A registration that finds
  "announced" is delivered after its own gate; one that finds the world
  complete but not announced joins the pending list. So when a completion is
  announced, `observe-close!` finds the report. The public `complete?` and
  `await-complete`'s fast path read the announcement, never the mark alone.
  **Exception:** a discarded unborn instance (E4) makes the same transition
  under its gate, satisfying `complete?`, `on-complete` and `await-complete` at
  once, and abandons its host joins; its physical close, and so
  `observe-close!`'s report, still waits for its accepted child
  acknowledgements.
- **Executor contract.** The world's executor runs each submission (a drainer,
  a default offload, an op start) asynchronously: `execute` neither runs it on
  the calling thread's stack nor waits for it. On the JVM a drainer started on
  the submitting thread inside `execute` is detected, run on a fresh platform
  thread instead, and the submission throws `::invalid :executor`; a pool with
  `CallerRunsPolicy` is refused at world creation. That is the whole runtime
  check: an offload or op start run inside `execute`, or an executor that waits
  for a submission on another thread, is not detected. An executor must
  eventually run what it accepted. A completed world with nothing due takes
  back a drainer that has not started, so an executor that no longer runs it
  does not keep the world alive; both orders of a racing producer are covered,
  so lineage finish (SF2) is never stranded. (JVM memory model: completion is a
  release store read with acquire by the drainer decisions.)
- **Capacity contract.** After-gate actions run on the releasing thread, which
  may be a worker of the world's executor. An offload runs on a worker of its
  executor (the world's, or its `:pool`; a direct `:pool` runs it on the
  after-gate thread). Such work must not wait for the progress of any world
  whose drains need the executor it occupies, unless the executor has capacity
  for one more drain beyond all such waiting work. A free thread's wait for a
  pending handle's creating item is such a wait. A single-worker executor
  satisfies the executor contract, but work that waits for its own world on it
  strands the drain until the wait ends. The default JVM executor (a virtual
  thread per submission) always has the capacity. This is a contract, not a
  check.
- **Throws belong to their caller.** An item its own caller processes inline
  throws to that caller. A queued item processed by another thread reports its
  throw, and the turn continues.

**H3 – results.** A host operation that has a result (`swap!`, host `deref`)
returns a host promise; a blocking host read waits on it outside the gate,
never inside a slice. Host callbacks (`observe`, `value-async`, …) run between
items, each isolated: a throw is reported, the other callbacks still run.
Each observe registration retains only its newest pending delivery, at its
original place in the callback queue. With callbacks pending, the last budget
unit is available for delivery even while internal work remains; if a time
slice or a single-unit budget ends before any callback runs, the next turn
serves one first.

**H4 – cross-world delivery.** A continuation or callback belonging to another
world is delivered as an ingress item of that world.

**`swap!`** is an ingress item whose pure function runs in the world between
slices.

### 6.4 What a caller can observe

Each world's committed operations admit a sequential history consistent with
their results and with real time: if one operation reports its commit before
another is invoked on that world, the first precedes the second. Overlapping
operations may take either order the transitions allow. For asynchronous APIs,
the operation that submits work is distinct from the one that performs it.

| Operation | Where the effect becomes visible | What the caller can rely on |
|---|---|---|
| `send-world! W f` | An item in `W`'s ingress; `f` runs when `W` processes it. | A normal return acknowledges submission only. |
| Host command (`write!`, `deliver!`, …) | The item commits or is refused under the gate, linearized at the probe's snapshot. | `true` committed during the call; `false` refused during the call, no change; `nil` submitted, decided later or by another thread. A holder of the target's gate decides inline. Never resubmit on `nil`. |
| `host-call! W f` | `f` runs as one item of `W`, inline when the caller holds or wins the gate. | `f`'s value or its throw, `nil` and `false` included. On CLJS a released world throws `::released`; a world that is not inline, or a turn that misses the item, throws `:not-synchronous` and `f` never runs. |
| Host `fork! W` | One cut of `W` in the fork's host item (§10.1). | The child's inherited view comes from that cut; its later reads and writes use its own world. Ownership decides who closes it. |
| `observe!` | T8 registers the edge in the debtor's world; H3 delivers between items. | A withdrawal function. The callback sees the newest pending result, so several commits can produce one delivery. |
| Successful `merge!` | One parent item adopts the batch and requests the child's close while holding both gates (§11.4). | On `true`, every adopted write has committed. Synchronous parent watches run after the batch and the close request. |
| `close-world!` | The request is recorded; T21 runs at target ingress. | The returned operation yields the terminal report, which acknowledges physical completion, cleanup and child acknowledgements included. |

**Open proof obligation:** that the concurrent engine's observable histories
satisfy this contract, including nested callbacks and two-world operations.
The formal model supplies atomic transitions; relating queue and gate
execution to them is separate (§13.2).

---

## 7. Transitions

Every transition either refuses with no state change or commits atomically;
it applies Rule R (§9.3) before it commits, and it is one step of the world's
single execution (D0). Transitions are built from a small set of primitive
table edits. They are grouped here by what they are for; the numbers are the
engine specification's.

### 7.1 Creating things

- **T1 `create-source(kind, v)`.** The owner is the current scope; inside a
  computation run, the computation (§8.1).
- **T3 `create-comp(id, inputs, body)`.**
  - Absent id: a `fresh` computation is created.
  - Present with equal inputs (the conservative capture comparison): it is
    adopted (one more handle).
  - Present with different inputs: body and inputs are replaced at the same
    id, handled exactly like a write to its rerun source: marking (§5.7) dirties
    its transitive dependents, `epoch += 1`, and the replacement run starts from
    the body. An idle entry is replaced by a `fresh` one.
  - In every case the creator records the computation (§8.1) before Rule R.
- **T4 `spawn(body, local)`.** Creates task `K`, owned per §8.1, and starts its
  run: fresh stamp, and a run scope whose parent is `K.owner` when the owner is
  a scope (a task owned by a computation gets a run scope without parent,
  Z#26). `K.local := local ∨ local(K.owner)`. Refused (`::fork-local`) when
  `local` and the creator is a computation run.
- **T5 `start(C)`.** The first demand of a fresh computation in its creation
  epoch, with no predecessor, dep edges or adoption state. A computation
  records whether it has ever started, across demotion and fork; any later
  demand that needs a run uses T11, even if the first run retired without a
  result. The run starts from the body with a fresh stamp and
  `R.epoch := C.epoch`.

### 7.2 Effects of a running body

- **T6 `await(R, ds, mode)`.**
  - *Admission:* the operands must be public awaitable handles. (T17 installs
    the sole waiter on a private resource.)
  - *Activation:* `A = {run R, mode, slots, remaining = |ds|, cont}`. Its id is
    always allocated, even when the fast path fills every slot and `A` is
    removed in the same commit.
  - *Members:* repeated occurrences of a debtor share one member edge and keep
    their own slot indices; the member takes one id per distinct debtor. This
    also applies to a transient task member for a snapshot read or a ready
    deferred, for which the commit retains no edge. In a computation each
    debtor's `dep` edge at this site is reused or created, with the computation
    as creditor; wiring a reused edge clears its delivered read (`seen := nil`),
    and only a delivery to this run sets it again. An undelivered member stays
    wired for invalidation and keeps its baseline (§5.6). In a task, and for
    consuming operations, a `wait` edge is created with `A` as creditor.
  - *Demand:* debtors that are not running are demanded (T5, or T11 if they need
    a run). The awaiting slice ends here, and the demanded debtor's first slice
    is the next step; running it on the host stack implements this
    suspend–run–resume sequence (I10).
  - *Fast path:* a member whose debtor is `live` or final fills its slot in the
    same commit, but only while `A` is unresolved and its run is current
    (§5.7). Once a fill resolves `A` (any fill of `any`, the first `err` of
    `all`, the last fill of `one`/`all`), a later ready member fills nothing; in
    a computation its `dep` edge stays, as a loser's does, and does not
    invalidate.
  - *Baseline:* a `dep` member on a signal or cell records the debtor's value and
    version at the site when the edge is created; a re-await at the same site
    re-arms the edge and keeps that baseline.
  - *Resolution:* `one`/`all` resume when `remaining = 0`; `all` also resumes at
    its first `err` slot with that error, its unfilled members treated as `any`
    losers (fail-fast, Z#61). `any` resumes at its first filled slot; loser
    `wait` edges are removed, and loser tasks created by `R` for this await with
    no other creditor are cancelled (T14). Loser computations keep their `dep`
    edges: they are dependencies of the computation. Filling slot `i` removes
    `(E, i)` from the members. On resume `A` is removed with its `wait` members;
    `dep` members stay.
- **T7 `track(R, X)`.** `X` must be a signal or cell. In a computation: a `dep`
  edge (§5.6), read at once if current; a stale track wires the source as a
  singleton await and parks without delivering an interval. In a task: a
  snapshot read with no edge, allocating nothing (Q1, Z#19).
- **T17 `arm(R, Z)`.** Adds an outstanding resource owned by `R`, with
  `at = R.effect-index`. A resource effect (`offload`, `sleep`) is one body
  effect: T17 and T6 on `Z` in one commit, allocating `Z`, its activation and
  its `wait` edge in that order; the effect index advances once.
- **T29 `reject(R, X)`.** For a computation run with a valid token, its
  computation not idle and `X` in its basis: a creation of `R` rejected `X`
  (captures, path, kind or initial state differ, §8.2). `X` leaves the prefix
  candidates without a revisit and moves from `basis` to the adoption basis,
  before the creation's own item. T12 releases it; the next T11 drops it.

### 7.3 Delivering results

- **T9 `fire(E, result)`.** Requires `E` armed; `E` becomes `fired`.
  - `wait` edge: delivering a computation's result requires it to be `live`.
    Fill the activation's slot(s) at the member's recorded indices.
  - `dep` edge of `C`: if `E` is a member of an activation of `C`'s current run,
    fill the slot (a delivery) and re-arm `E` (§5.1). Otherwise it is an
    invalidation (§5.7 rule 3) and `E` stays `fired` as a re-entry point.
  - `savepoint` edge: fill its activation's slot, resume the run once if it is
    still parked on that activation (Z#50; otherwise the fire is refused), and
    remove the edge; the publication keeps only its basis.
  - `observe` edge: as in §5.1; it stays armed.
  - A filled activation resumes per T6, only if its run is parked on it. If the
    run is stale, the slot is not filled (§5.7).
- **T10 `finalize(d)`.** Unfilled members of activations on `d` are filled with
  `d`'s final result first (a closed source without a value gives
  `err ::closed`). Then armed `dep` edges on `d` are removed, and a creditor that
  becomes final is finalized in turn. A member edge goes when its slot fills.
- **T18 `resource-fire(Z, v)`.** Requires `Z` armed. It becomes `fired`, exactly
  once, and every armed `wait` edge on `Z` fires (T9). `Z` stays outstanding
  until acknowledged (T15).
- **T15 `resource-ack(Z)`.** Requires that no edge has `Z` as debtor (its wait
  edge was consumed when `Z` fired, or removed with its activation on cancel).
  Removes `Z` from its run's resources, then T13 in the same item. The host
  "offload returned" item is a fire (refused while `cancelling`) followed by an
  acknowledgement.

### 7.4 Host requests

- **T2 `write(X, v)`.** `version += 1`; deltas are logged; mark, fire `dep`
  edges and deliver to `observe` edges (§5.7 rule 1).
- **T8 `observe(host, d, cb)` / `unobserve`.** Adds or removes an `observe` edge
  with `seen = none`, validating `d` if idle. When `d` can be read at once its
  current `(value, version)` is delivered in the same commit: a signal or cell;
  a deferred or link once delivered or closed (closed without a value:
  `err ::closed`, Z#53); a completed task; a `live` computation. Otherwise `d`
  is demanded (T5 or T11) and the first delivery comes when it settles changed
  (an open deferred or link: at its delivery). A stream is not observable: the
  callback gets `err`. Consuming sources (mailbox, semaphore, Z#54) have no
  observer contract: the engine delivers their raw state once at registration
  and nothing afterwards, and an observer must not rely on either.
- **T22 `host-await(d)` / `host-unawait(E)`.** Requires a public awaitable
  handle (a private resource keeps its T17 waiter). Adds a `wait` edge with the
  host as creditor (demanding `d`), validating `d` if idle; it is a root while
  it exists. When `d` settles or becomes final, the edge is consumed and the
  host promise gets the result. Unawait removes the edge.
- **T19 `handle-drop(H)`.** Ends the live generation of `H`'s own row in `H`'s
  world (`handles -= 1`; §9.4 applies). It is no item for an inherited row or
  an ended generation. A publication handle reaching 0 abandons it (S7).
  `release!` also marks the handle object released: later operations through
  it fail `::released` in every world, while other aliases work on.
- **T20 `pin` / `unpin`.** Changes the row's pin count; `unpin` at 0 is
  refused. A row is a root while its count is positive.
- **T27 `rerun(C)`.** A write to `C`'s rerun source. If `C` is idle its validity
  becomes invalid, so the next demand replaces it (T11 if it has started, else
  T5). Otherwise: the epoch step of §5.7 rule 3, a forced restart (the next run
  starts from the body), `C`'s creditors are marked, and `C` is scheduled if
  demanded.

### 7.5 Re-running a computation: T11

**T11 `dispatch(C)`** requires `C` eligible and needing a run. It starts a
replacement run, resuming the predecessor's continuation at the earliest
fired dependency when it can, so that the unchanged prefix of the body is not
repeated.
1. **Predecessor.** The stale run (if any) is cancelled with
   `cancel(R, replace)` (T14). It unwinds its own finalizers; its resources join
   through cleanup and T13. Nothing transfers: by the re-entry rule (§4.3) no
   finalizer (open region or running clause, Z#81) or resource predates the
   re-entry point.
2. **Expiry and selection.** Unlink the predecessor's unrevisited prefix edges,
   then release its unrevisited prefix creations, cancelling each released task
   that still runs. Process the resulting firings. Among the surviving fired
   `dep` edges select `E` with least `at`, ties by least edge id; an edge fired
   by expiry is an ordinary candidate. A forced restart (T3, T27), or expiry
   leaving no fired edge, enters the body with an empty prefix. Fix the
   replacement's epoch to `C.epoch` now, before the suffix cut.
3. **Routers.** The workers of routers made by `C`'s runs whose obligation is
   registered are cancelled (T14) in basis order, suffix and prefix alike: no run
   adopts a router.
4. **Suffix.** Remove the remaining edges with `at > E.at`, and same-site
   siblings with id greater than `E`'s; their baselines move to
   `C.adoption.baselines` (§5.6). The predecessor's creations with `at > E.at`
   become `C.adoption.basis` (only the latest suffix is kept).
5. **New run.** Fresh stamp, the epoch fixed at selection. Without an entry
   continuation it starts from the body; kept creations remain in `basis` and
   surviving prefix `dep` edges keep their baselines, as candidates for this
   execution.
   - A successful re-creation of the same identity (§8.2, including positional
     adoption and T3 replacement in place) revisits the creation. Wiring a
     `dep` member (T6) or reading it (T7) revisits the edge at the same effect
     index on the same debtor, even if a different site diverged. A refused
     operation revisits nothing. A revisited edge keeps its effect index, so
     reads captured by a resumed continuation are preserved even when a
     reshaped body allocated an earlier read later. An adopted creation takes
     its new run's creation index.
   - On body restart a surviving `E` keeps its old baseline until an ordinary
     T6/T7 delivery. On continuation entry the new run resumes `E.cont` with
     `E`'s delivery: a track interval or the debtor's result.
6. **Edge.** A surviving `E` is re-armed (with its new baseline on continuation
   entry), or removed if its debtor is final. At the cut every fired edge is
   consumed or removed.
7. **Later invalidation.** An invalidation caused by the cut, including a
   cancellation during Rule R, advances `C.epoch` beyond the installed epoch.
   It cannot be absorbed: the run is stale, its completion cannot publish (T12),
   and `C` needs another run; T11 selects again once `C` is demanded and
   eligible. This covers completed and parked predecessors alike.

### 7.6 Completion, cancellation, retirement

- **T12 `complete(R, result)`.** Requires a valid token; `result` is `ok v` or
  `err e`, after every lexical finalizer boundary has exited (T26, Z#66).
  `R.act := done`.
  - *Current computation run:* set `result`, `version` and
    `done-epoch := R.epoch`. Before settling, release the creations left in the
    adoption basis and any unrevisited prefix creations, cancelling their
    still-running tasks; unlink every unrevisited candidate `dep` edge (one-run
    retention ends at completion as at replacement). Armed resources are
    cancelled. Settle per §5.7 rule 2.
  - *Stale computation run:* the result is discarded; the replacement's basis
    and edges are untouched. Cancellation cleanup failures go to the close
    report from the close request onward and are logged as structured events
    before it.
  - *Task:* children not awaited and not detached are cancelled (Q10); armed
    resources are cancelled; a router's worker runs its close obligation with
    its staged outcome (trigger a); the result fires the task's `wait`
    creditors.
  - *Then:* if `R` is not retirable, `cleanup[R]` is created (§9.2); then T13;
    then T10 if the result is final.
- **Returning from a cleanup slice.** A run can be done while its cleanup still
  holds the slice. When that slice returns, the engine records `slice-exit R`,
  clears the flag and checks retirement (T13) in the same item.
- **T13 `retire?(R)`.** `R` retires iff it is done, holds no slice, and has no
  finalizers, no active boundary, no cleanup wait and no resources. Retiring, in
  order:
  1. if `R` is its entity's run, that field is cleared;
  2. T16 closes `R.scope`: unfinished runs owned by the subtree are cancelled
     (normally none), open explicit scopes in it are closed, sources it owns
     are closed;
  3. the run row and `cleanup[R]` are removed;
  4. `R.scope` is removed if its subtree is empty; otherwise it stays closed
     until its last child row goes (children still unwinding keep it as owner).

  Retirement happens inside the transition, before Rule R, whose normalization
  retires further runs the same way. Every path that can make the predicate
  true calls it: slice exit, finalizer exit, cleanup completion, resource join,
  completion. Physical acknowledgement alone, or a queued cleanup completion,
  never implies finalizer exit.
- **T14 `cancel(R)` / `cancel(R, replace)`.** `act := done`,
  `mode := unwinding`.
  - Removed: `R`'s activations with their `wait` members, and its savepoint
    edges.
  - Resources are told to cancel (phase `cancelling`).
  - Children (C1): the runs of tasks in `R.scope`'s subtree, explicit child
    scopes included, are cancelled, and worlds the subtree's scopes own are
    released (their completion obligations stay). Sources still close and
    scopes are still removed at retirement.
  - `cleanup[R]` is created.
  - Finalizers: if a boundary is executing or waiting, it and its waiter are
    kept, queued completion included; cancellation is recorded for outer
    unwinding with no duplicate entry. Otherwise the head finalizer is scheduled
    as a cleanup slice (B3, B8). Cleanup continues the current finalizer once,
    then unwinds outer regions; no ordinary body suffix or successful result may
    run. Repeated cancellation injects no further error into a cleanup wait.
  - A cancelled router worker runs its router's close obligation,
    `:cancelled`, before its task fails (trigger b).
  - *Replacement* (`replace`): on a task, ordinary cancellation. On a computation
    it affects only the run itself (activations, resources, children,
    finalizers); it has no debtor-side effect, and the computation's creditors
    keep waiting for the replacement's result.
  - *Ordinary cancel, debtor side:* `wait` creditors of the cancelled entity get
    `err ::cancelled` at once, whether or not the debtor has a result, and later
    cleanup cannot amend it. For a computation, cancelling its current run
    invalidates its dependents (§5.7 rule 3); cancelling a stale run invalidates
    nothing, since the epoch step already did.
  - Then T13.
- **T16 `open-scope` / `close-scope(S)`.** Closing cancels all work owned by `S`
  and its subtree and closes the explicit child scopes in that subtree. A router
  obligation still registered in `S` after its tasks were cancelled runs then,
  `:cancelled`, in ascending router id (trigger c); `S` is not removed while it
  has registered obligations. It closes every source the subtree owns (detached
  by Rule R if their owner is removed). A closed source is final and read-only
  and survives only through its own reasons. Closing wakes the waiters of a
  source without a value with `err ::closed`. A scope row is removed once its
  subtree holds only closed scopes.

### 7.7 Lexical cleanup: `finally` that can wait (Z#66)

A `finally` region is a finalizer. It may perform cleanup effects (B8) and,
through an explicit cleanup operation, wait for an owned resource to close. Its
pending body outcome is kept separately from the published result, so cleanup
runs before a successful result is published, and cancellation can never be
undone by cleanup.

- **T23 `finalizer-enter(R, F, outcome)`.** Marks the registered head region
  active and keeps the pending body outcome plus outer unwind continuations.
  Once per region; normal entry has the same B8 restrictions as cancellation
  entry.
- **T24 `await-finalization(R, O, k, ek)`.** Requires an active boundary, no
  existing waiter, an explicit operation of local origin and an admissible owned
  join (§8.3). Installs the run-owned waiter under the gate before registering
  with the adapter after the gate. A synchronous completion enqueues T25; it
  never invokes a continuation from registration. A registration throw becomes
  an error completion; the first terminal claim wins.
- **T25 `cleanup-complete(origin, R, generation, sequence, outcome)`.** A
  distinct tagged ingress item. Validates the exact waiter, consumes its
  readiness and control references once and resumes only its sealed finalizer
  continuation in a slice. Duplicate or stale items do nothing. A detachable
  subscription is released exactly once; detaching withdraws observation, never
  the physical close.
- **T26 `finalizer-exit(R, F, outcome)`.** On return and throw alike: clears the
  boundary and removes the region exactly once, only after its body finishes. A
  finalizer-local catch may recover a cleanup error. Otherwise a body failure is
  kept as the cause with the ordered cleanup failures; success plus a cleanup
  failure fails. Cancellation stays irrevocable and continues outer unwinding.
  On ordinary completion all cleanup precedes publication; cancellation cleanup
  failures leave the published cancelled result intact. From the close request
  onward T26 collects cancellation cleanup failures for the close report in run
  and unwind order; before it, it logs a structured event after the gate (world,
  run, region, release index, error). Then T13.

Failures are ordered by run, region and release, never by callback timing.
Subscriber exceptions cannot stop delivery to other subscribers or change the
settled outcome. Physical acknowledgement (T15), operation completion (T25),
finalizer exit (T26) and run retirement (T13) remain distinct evidence.

### 7.8 Releasing a world: T21

`release-world` revokes the host's admissions at target ingress and winds the
world down; terminal close waits for run retirement and owned-child
acknowledgements.
- **Release.** Processing the close request sets `released := true`.
- **Revoking roots.** `observe` callbacks and pending host waits get
  `::released` and their edges are removed (an observe registration's
  `::released` replaces a value still pending for it, at its place in the
  callback queue); pins are dropped; the pending activation is abandoned.
- **Revoking handles.** Remaining handles become released handles whose
  operations fail `::released`. Own rows lose their counts and inherited rows
  their admission (§9.4), so ordinary Rule R, with detach and close, applies to
  both; inherited rows' storage stays until the world finishes (F5).
- **Still admitted afterwards:** B8 cleanup effects, explicit cleanup waits
  inside finalizers and their sealed completions, outstanding resource
  acknowledgements, and resuming, abandoning or disposing of the world's own
  publications (which do nothing once T21 has ended them).
- **Wind-down.** Every run is cancelled and every open explicit scope closed,
  with two exceptions for cleanup already under way: a run cancelled earlier is
  not cancelled again (a completed but unretired run is, so T14 cancels its
  unfinished operations); and the scopes of a done run, or of a run executing a
  finally clause, are not closed, so their finalizers' waits and writes go on (Z#56, Z#66);
  they close at that run's retirement. A run executing a finally clause is still
  cancelled like any other: T14 keeps its executing or waiting boundary and
  cancels its run-scope subtree's tasks. In order: T16 closes the root scope
  (which stays as the administrative allowance, I11a); T16 closes each remaining
  eligible open explicit scope in ascending id; T14 cancels each remaining run
  not yet unwinding, in ascending id.
- Router close obligations that run in the wind-down see phase `:release`:
  their tails fail with the cancellation and their pending replies get nothing.
  The phase ends with the wind-down; an item queued behind T21 sees `:live`.
- A run parked at a savepoint is cancelled like any other: its savepoint edge
  and resource joins go; its publication survives as a snapshot (§11.1). So no
  run outlives T21 other than cleanup. The wind-down runs in the world's gate
  after the first-entry step (F6), so a fork's inherited copies of its parent's
  parked runs are cancelled with it while the parent's publications stay
  pending. Returning from the request does not certify terminal close.
- **Body creation ends too.** A body that tries to spawn a task or create a
  computation, source or sequence in its released world throws `::released`
  before any item or state change.
- **Completion.** The world is *complete* once it is released, none of its runs
  is unretired (`runs`: +1 at run creation, −1 at T13, cleanup included), and
  every child world it owns is complete or was collected (`kids`: one
  exactly-once token per accepted child, +1 at ownership (a host fork's at its
  creation, before the fork commits and, for a designated owner, before its
  holder is dispatched, F2 and F7), −1 when the child completes or is
  collected; never inherited). After
  the wind-down only cleanup remains.
- Completion runs the host terminal subscriptions (`on-complete`, admitted after
  release, never revoked) after the gate, from the terminal publication (§6.3),
  and acknowledges the owner's token. A pending close or counted scope processes
  the acknowledgement through owner ingress; an open owner's uncounted token is
  acknowledged directly at a cut ordered with the first close request. The
  terminal operation delivers the ordered report (§11.3).
- A fork copies its parent's `runs` and, at its first turn, acknowledges the
  inherited resources that were cancelling or fired but unacknowledged (they
  have no counterpart in it). Discarding an unborn instance runs nothing (owed
  router obligations are dropped) and satisfies `complete?` and `on-complete`
  at once (E4); its physical close still waits for accepted child
  acknowledgements. A released marker or an emptied owner list is not
  completion.

### 7.9 Fork-local retirement: T28

**T28 `retire-local`** (internal, Z#77) is the first item of a fork that
inherited fork-local work (`W.retire ≠ ⊥`, §10.1 F6), also in an unborn
instance. For each selected run: its activation with its `wait` members, its
resources (with their dormant, discharge and outstanding entries), finalizers,
boundary, cleanup entries and queue entries are removed without fire,
acknowledgement, slice or callback. A task of such a run without a result gets
`err ::forked` (`:fork-local? true`) and is finalized (T10; host waits without
callback, Z#45). Then each run retires (T13): its run scope closes without
cancellation (owned sources closed, Z#18; owned computations `owner := ⊥`,
Z#23), scopes bottom-up, with task completion and W1 re-checked. A router
whose worker is retired runs its close obligation, `:cancelled`, in phase
`:live`; in an unborn instance that obligation is owed and runs at activation.
Then `W.retire := ⊥`. Afterwards the selected run ids are in neither `runs`
nor `cleanup`, and every surviving fork-local task has a result.

---

## 8. Ownership and the body contract

### 8.1 Who owns what a body creates (R#9)

What a body creates belongs to the body. A computation's creations belong to
the computation and are matched against the previous run's on re-run, so a
re-run reuses them instead of making duplicates. A task's creations belong to
its run scope, and its spawned tasks are structured children that end with it
unless detached.

| Creator | Created computation | Created source | Spawned task |
|---|---|---|---|
| computation run | in `basis` with `at`; owned by the computation | in `basis` with `at`; owned by the computation | in `basis` with `at`; owned by the computation; cancelled if a later run does not re-spawn it, unless inherited by continuation re-entry (T11, T12) |
| task run | owned by the run scope; kept while running or until consumed | owned by the run scope; kept by edges and handles only | structured child of the run scope (Q10); `detach` re-owns it to a named open scope outside its own run-scope subtree |
| top level | owned by the current scope | owned by the current scope | owned by the current scope |

- Detaching a running task moves both its ownership and its run scope's parent
  to the named scope. The target must belong to the task's world; reparenting
  under the task itself or a descendant would make the scope graph cyclic and
  is refused. A fork-local run's children are fork-local; `detach` into a
  fork-local scope requires a fork-local task.
- **Routers** own their control and topic streams (in no scope's sources, so
  only their close obligation ends them) and the replies pending on them. A
  worker is owned like a spawned task: by the current scope in a task run or on
  the host, with the obligation registered there; in a computation run by the
  computation, in its basis but never adopted, and cancelled at the next cut
  (T11). The terminal link and the replies belong to the root scope.
- **Errors.** A throw completes the run with `err e` after lexical cleanup;
  Z#66 keeps the body failure as cause when cleanup also fails. Errors flow
  along edges like values. Cancellation reaches `wait` creditors as
  `err ::cancelled` (T14).

**Reserved task limits.** `task-with` takes the options `:fork-local?` and
`:limits`. A non-nil `:limits` is a nonempty map with any subset of these keys,
each a nonnegative integer up to 9,007,199,254,740,991:

| Key | Reserved meaning once enforced |
|---|---|
| `:work-units` | maximum cumulative ordinary engine work charged to the task and its owned descendants |
| `:retained-units` | maximum simultaneous ordinary engine retention of the owned subtree, in census units |
| `:timeout-ms` | elapsed duration from admission, queueing and suspension included, clamped by the owning deadline; 0 admits no ordinary work |

An absent key adds no local restriction; the parent's ceilings still apply.
Adoption of an existing task must preserve its effective limits; changing them
needs fresh admission. These keys reserve engine resources; external spend
and capacity are Dvergr policy. **Not enforced in 0.2:** an unknown key (the
old `:fork-local` among them) is refused
`{:type ::invalid :reason :unknown-option :op :task-with :key k}`; a malformed
`:limits` `{:reason :task-with :limits :invalid}`; a valid one
`{:reason :task-with :limits :unavailable}`. Refusals happen before a handle,
row, effect cursor or T4 item is allocated; a key given as nil is omitted.

### 8.2 Creation keys and adoption

A computation re-run must find "the same" creation as its previous run. It
does so by a key that combines the creation's site with a counter, or with a
user key given by `with-key`.

- **Keys.** Each creation in a run (T1, T3, T4, a pull sequence) has a creation
  key. Outside `with-key` it is `(site, n)`: `n` counts the run's earlier
  creations at `site` (below 2^20). Body-created sources of every kind share one
  site; the settled end of `nil` has a site of its own, so an input switching
  between `nil` and a collection leaves later keys unchanged. Inside
  `with-key k body` the key is `(site, K, n)`, `K` the keys of the run's active
  `with-key` forms, outermost first, and `n` counts earlier creations with the
  same `site` and `K`. Keys are values compared by value; `k` is evaluated once,
  before `body`. `body` runs synchronously (an effect in it is an error);
  computations and tasks it creates run in their own scopes. Outside a body
  `with-key` runs `body` unkeyed.
- **Adoption.** A computation run adopts the entity of its adoption basis (or,
  after a restart from the body, of the prefix `basis` keeps) with the new
  creation's key, if it is accepted: a computation always (T3, with W#5 and P4
  for changed captures or path); a task if its captures and path are equal
  (else a new task is spawned); a source if its kind is equal; a pull sequence
  if its captures and initial state are equal. Only an accepted entity moves to
  or stays in `basis`. Equal `(site, K)` creations in one run are told apart by
  `n`, so they are positional among themselves; after a T11 resume the counts
  continue from the creations kept in `basis`.
- Each T11 replaces the adoption basis with the latest suffix; the superseded
  one loses that retention, and Rule R cancels its tasks that are no longer
  live. A rejected predecessor stays in the adoption basis; one from `basis`
  moves there first (T29, Z#83).
- Registered-effect occurrences are never keyed. Creation keys decide adoption
  only; ownership and retention follow §8.1.

### 8.3 The body contract (B1–B10)

The engine does not look inside bodies. Each slice is represented by the
effect it ends with, so a body is a tree, and quantifying over items covers all
bodies. The `spin` and `task` macros (partial CPS) must refine this tree:

```
Body ::= return v | throw e
       | effect op (λ result. Body)
       | finally Body Body
op   ::= await (ds, mode) | track X | create-comp | create-source | spawn | detach
       | write X v | deliver X v | post X v | take X | acquire X | release X
       | arm Z | offload f | open-scope | close-scope | savepoint addr | fork
       | await-finalization O
```

Partial CPS is checked by property tests against a direct-style interpreter
of the same trees.

- **B1.** A slice ends in exactly one of: suspension at a registered effect,
  return, throw.
- **B2.** An engine continuation is resumed at most once per fire; T9's phase
  check rejects duplicates. Savepoint continuations are multi-shot; each resume
  belongs to its own run.
- **B3.** An entered `finally` region executes exactly once per run on return,
  throw or cancellation, innermost first. Entry keeps the region until exit; a
  cleanup wait may span slices. Cancellation during normal-entry cleanup keeps
  its continuation and then unwinds outer regions, without restarting that
  finalizer or running a body suffix. T11 transfers no finalizer (§4.3, Z#81).
  A `finally-leave` without a running clause is refused.
  - **Exception: hard abort after an elapsed-time budget.** The SCI adapter
    (`:slice-budget-ms`) can abort an activation with SCI's uncatchable
    interrupt at the first poll (interpreted fn and loop entries) after the
    budget expires, whether or not the code would have finished. This bounds B9
    violations without deciding them and is not a cleanup protocol: finalizers
    of the aborted activation may be skipped or truncated (SCI native `finally`
    blocks are attempted; generated handlers and user catches do not run);
    performed effects persist; a resource a skipped finalizer would have
    returned stays taken until its owner scope closes; open regions still exit
    in stack order, so the run retires and its world can complete; the run
    completes through T12 with `::budget-exceeded` (`:hard true`, no cause),
    and creditors see that error, never the interrupt. A run already cancelled
    stays cancelled, and no SCI code of the run runs afterwards.
- **B4.** Effects occur only at lexically visible registered sites (an effect
  inside a `fn` passed to `map` is not seen by the macro).
- **B5.** Closures held by user code are not engine state.
- **B6.** Continuations close over no engine object (world, run, context,
  edge); the engine supplies them through the activation at slice start. A row
  operation such as `write!` inside a slice acts at once as an effect of that
  run, resolving its handle in the executing world under the lineage checks of
  §10.1. So a copied body writes its fork's row. Outside a slice the same call
  uses the handle's world and enters through H1.
- **B7 (D0).** Code inside a slice does not block the thread: no blocking IO,
  host `deref`, sleep or lock wait. Ordinary body work that blocks goes through
  `offload`; physical close in a finalizer uses the declared cleanup adapter. A
  violation stalls only its own world; it cannot break an invariant. The
  engine's own lock waits outside slices follow H2's two-world rule.
- **B8.** Every finalizer has the same restricted effect domain on normal
  return, error and cancellation. It may write, deliver, post, release
  (including abandoning or disposing a publication, T19/S7/S9), close, remove an
  existing watch, and suspend only with `await-finalization` on an explicit
  cleanup operation. Refused: ordinary await, track, external, sleep, offload
  (awaited or not), spawn, computation or source creation, fork, savepoint, new
  engine-owned finally regions, and registering a watch. A pure helper
  `try/finally` is legal and adds no engine obligation. A finalizer-local catch
  can recover a cleanup error, but not the outer cancelled result. The checks
  run at every effect or creation entry, including hidden helpers; macro
  diagnostics alone do not enforce the boundary.
- **B9.** Every slice terminates and adapter registration is finite and
  non-blocking. A non-terminating loop or blocking call violates the body
  contract. Asynchronous finalizer termination also needs L2's assumptions.
- **B10 (dynamic bindings).** On the JVM, bindings belong to the run, not to the
  thread of a slice. A run starts from its creator's binding frame (a
  computation's from its latest creation; bindings are not inputs and cause no
  rerun). Each slice runs on the run's frame and saves it back at exit, so a
  `binding` spanning effects pushes and pops on the run's frame; the resuming
  thread's bindings do not reach the body and the body's do not leak out. A
  fork or savepoint copies the run with the frame live at that point. `set!` of
  a binding made in another slice fails. On CLJS the run keeps a map of the vars
  it binds (the body macro rewrites `binding`); each slice sets those vars and
  restores the globals at exit. A host-level `binding` reaches a creation only
  for vars declared with `convey`.

**Declared joins.** Cleanup operations describe acyclic, already-owned
lifetimes. Bodies may join downward owned targets; a host coordinator outside
the target tree may join its targets. Self, current-world, ancestor and
unrelated sibling or cross-world joins are refused before parking. A close
request without joining may target the caller's owner. Consumer activity
leases are adapter obligations: release the lease before joining. The engine
does not infer hidden host or CPS dependencies and builds no global
cross-world cycle detector; independent cross-world joins outside this profile
fail explicitly.

---

## 9. Retention: what the engine keeps

Retention answers one question: which rows does the engine still need? The
answer is a reachability computation over the world, done at the end of every
transition, with no deferred sweep.

### 9.0 An example: the observer comes back

An open signal `S` holds `7`. A computation `D` tracks `S` and returns it;
`C` awaits `D` and adds one. A host observes `C` and receives `8`.

The observation (T8) is a root. From it the engine follows three edges: the
host observes `C`, `C` depends on `D`, `D` depends on `S`. A write travels the
other way: the engine finds the dependencies on `S`, marks the affected
computations and delivers a coherent new value (§5.7).

Withdraw the observer. Rule R (§9.3) removes the dependency edges as the
computations go idle. Their caches stay: each records its result and the
versions its body consumed. A write to `S` now runs neither body. The host
handle lets the caller ask again; it creates no subscription.
- **Observe again, inputs unchanged.** T8 registers the observer and
  validates `C`. To check `C`'s recorded version of `D`, the engine first
  checks `D` against `S`, restores `D → S`, then `C → D`. The observer gets
  `8` again, and neither body runs.
- **Observe again after an input changed.** Let `C` also read a signal `T`
  (initially `1`) and return `T + D`. After withdrawal, write `2` to `T`. The
  validation walk restores `D → S` first, then finds `T` changed. `C` is stale
  and its next run returns `9`. The edge allocated while checking `D` counts
  even if Rule R removes it in the same commit, which is why the walk's order
  is specified, not only its outcome.
- **Pin an intermediate computation.** Let `C` await `D` only when `T` is zero.
  After withdrawal, pin the idle `D`, set `T` to `1`, observe `C`. The walk
  restores `D → S` before `C` takes its other branch; the pin keeps `D` and
  its edge. Writing `8` to `S` leaves `D` dirty, and its body has still run
  once.

A pin is a retention root (T20). An observer or waiter is demand for a
result. Cleanup storage is a third reason: a finalizer can retain a source it
must release without subscribing to it (§9.2). These three histories are
recorded as the witnesses `restore-valid`, `restore-stale` and
`restore-pinned`, which the replay tests compare between model and runtime.

### 9.1 Roots

1. The world's root scope, also after release (never removed; T21 revokes the
   host's roots instead).
2. Pins.
3. `observe` edges.
4. Open explicit scopes (after T21, only the scopes of runs already in
   cleanup when it committed; they own no running task).
5. The pending activation, until it is activated or abandoned.
6. Publications with handles whose savepoint edge is armed (S7, Z#4).
7. Pending host waits: `wait` edges whose creditor is the host (T22, Z#27).

### 9.2 Retention edges

`live(W)` is the least set containing the roots and closed under:

| From (live) | To |
|---|---|
| scope | its parent; the task runs it owns; the fork markers it owns; the routers whose close obligation it registers |
| run (not done) | its run scope; its body's entity; its activations; its resources; its savepoint edges |
| activation | its member edges |
| computation, not idle | its run if current, or if it `needs-run` and that run is not done (the re-entry predecessor of T11); its `dep` edges; its `basis` (including candidates until release); its adoption basis; the debtors of its adoption baselines |
| task | its run; its router, while it is the router's worker and the obligation is registered |
| router | its control stream, topic streams and pending replies, until its transition; its terminal link, until the router is removed |
| edge | its debtor |
| publication | its edge |

- **No downward scope edges.** A scope does not keep its child scopes alive. A
  run scope is reachable only from its run; open explicit scopes are roots.
- A computation is kept by an edge on it, by its membership in a live
  computation's basis, or by a pin, never by its owner scope. A pin alone
  schedules no rerun. A task is kept by its owner scope while it runs.
- **Routers.** The router index is a lookup, not a root. A router is kept by
  its registered obligation and by the `Router` values that hold an allowance
  in its generation (T19). A terminal router holds its terminal link without
  keeping it alive on the host (a weak reference where the host has one);
  each `Router` value holds the link instead. An admitted `sub` keeps its
  `Router` reachable until its item has decided. With no allowance and no
  obligation left, Rule R removes the router.
- **Creations.** A run keeps no extra reason for what it created. Running
  tasks are kept by their owner scope, demanded computations by their edges.
  The body's reference to a creation is a handle (§9.4).

**Storage.** `storage(W)` is the set of sources that the finalizers of live
runs may touch (their `refs`). B8 lets a finalizer write, deliver, post,
release and close. Z#66 also keeps an active boundary, its pending outcome
and its optional waiter or operation capability as storage, including a
normally entered finalizer parked before the result was published. An
operation keeps only its current close/join payload and subscriptions; it is
not a reactive debtor. Storage rows are kept but not expanded, and grant no
demand. A ref whose owner is removed is detached and closed like any source.

**Cleanup table.** Every finished run that is not yet retired has an entry
`cleanup[R]`, outside `live`:
- It retains as storage: the run row; its run scope and that scope's subtree
  (the run scope stays until T13 even if an ancestor closes); the current
  ancestor chain of its run scope, followed through parent fields at each
  Rule R pass, so it follows a `detach`; its outstanding resources; its
  finalizers, active boundary, pending outcome and cleanup waiter; its body's
  entity as a **tombstone** when nothing else keeps it; the rows it owns that
  have no other reason.
  - A computation's tombstone stays until its last unretired run retires:
    idle if the demotion found a result or the computation is held (§9.4),
    otherwise not idle, with no edges and no validity.
  - A completed task leaves its owner scope when its run retires; until then
    the entry keeps the task and its owner chain.
- Its finalizers may touch these rows plus the refs recorded with each
  finalizer. Those refs grant no demand, so a shared semaphore can still be
  released.
- It may not start runs or grant demand.
- It goes with the run, at retirement (T13).

Normally entered pending finalizers are obligations too (Z#66): cancellation
or stale replacement moves their boundary and waiter into cleanup retention,
without dropping queued readiness or adding a second subscription. Callback,
continuation and detachable-control references are cleared when consumed or
withdrawn. A callback held after its terminal claim holds no world or run; a
terminal operation holds only its outcome. Pending diagnostics describe
current obligations, never a history. A non-acknowledging operation stays
pending and observable; a timeout cannot certify retirement.

### 9.3 Rule R (A#3, X#10)

Rule R is the last part of every transition, before it commits.

1. **Normalize**, repeating until nothing changes:
   1. recompute `live(W)` from the post-transition basis and edges (at a
      replacing T11 or a current T12, the skipped entries inherited by the
      ending run have already been released);
   2. cancel (T14) every active or parked run not in `live`;
   3. demote every non-idle computation not in `live` that is not already a
      tombstone:
      - cancel its current and stale runs (cancelling the current run advances
        its epoch, so a run still in cleanup is stale);
      - remove its `dep` edges and clear its prefix candidate sets;
      - cancel the tasks in its basis;
      - if it has a result or is held (§9.4), make it **idle**. Only a result of
        the current epoch is validatable from the removed edges'
        `(debtor, version)`; a dirty result, including one re-demoted after a
        failed validation, records `invalid`; if any edge never consumed a
        version, the whole record is `invalid`. Otherwise the entries are
        recorded in descending effect-site order, and within a site the most
        recently allocated edge first. A computation without a result stays
        `fresh`;
      - otherwise, if one of its runs still has a cleanup entry, it stays as
        that entry's tombstone until its last unretired run retires;
      - otherwise remove it;
   4. detach every source or task whose owner was removed in this round.
      Closing a detached source can finalize it; T10 cascades inside the loop.

   The loop terminates: each round that changes something decreases the
   number of non-done runs plus non-idle, non-tombstone computations.
2. **Detach** (inside step 1 and once more after step 3): every surviving
   source or task whose owner was removed gets `owner := ⊥`, and so does
   every such computation, without being cancelled. A detached source is
   closed. A detached task was already cancelled by its owner's demotion or
   scope closure and only finishes its cleanup.
3. **Remove** every row that is not in the final `live`, not in `storage`, not
   in `cleanup`, and not admitted by §9.4.

Normalization is proved separately: it terminates and leaves no non-done run
and no non-idle, non-tombstone computation outside `live`. The filter in
step 3 then gives I3, and L1 follows.

### 9.4 Rows kept without an engine reason

Some rows are kept only because the host may ask for them again.

**Inherited rows (2026-12-03).** In a derived world (a fork, a basis or an
instance), a computation, task or source is **inherited** iff the world did
not create it (its creator is an ancestor and it was visible at the cut);
every other row is the world's **own**.
`held(x) := (own and handles(x) > 0) or (inherited and T21 has not started)`.
- An inherited row is admitted until T21, even with no refs and no handles.
  Its handle count is frozen at the cut, never read or written in the derived
  world.
- A row removed before the cut was not visible at it and stays removed.
- Deactivation is not removal: an inherited computation outside `live` is
  demoted and becomes idle, never removed, until T21. Scopes, runs, edges,
  activations and resources keep their normal lifecycle.

**Handle generations.** In the creating world a row's handle count is 0 or 1.
A generation starts at `handle-new` after the previous one has ended. Aliases
that join it share a carrier; collecting that carrier, or explicitly releasing
every alias, ends the generation once (T19).

What a held row keeps:
- **An idle computation** keeps only result, version, validity, inputs and
  body; a fresh one has no result and is kept for its handle. Evicting an idle
  cached result is implementation policy (the default has no limit). It must
  be dropped when not held, unless it is the tombstone of a run in cleanup.
- **A held source** is admitted; reached from a root it is also live. For an
  own source, the end of its last handle generation (T19) ends handle-based
  admission, and Rule R removes it once every reason has ended. A source
  cannot be recomputed, so it is never evicted.
- **A completed, held task** keeps only its result.
- **A publication with handles** keeps its basis (§11.1). While its edge is
  armed it is a root; afterwards it keeps only its basis.

**Validation.** Demand on an idle computation `C` (by `await`, `observe`,
`dep` or adoption) first validates it, walking its validity entries in order:
1. An idle computation debtor is validated recursively when its entry is
   reached. A dirty debtor, or one with a run in progress, counts as
   **changed**, so validation never waits.
2. `C` is valid iff every debtor still exists, in the validating world, with
   the recorded version. A validity entry holds its debtor, so a cut keeps
   every debtor of every idle computation it can see; checking stops at the
   first failure.
3. **Valid, and the demand is reactive** (`observe` or `dep`): `C` is
   reactivated (`idle := false`, `done-epoch := epoch`) and gets `dep` edges
   with continuation `restart` on its validity debtors, with the recorded
   sites and baselines, in validity-entry order, after the recursive checks.
   A final debtor gets no edge. Restoring an edge raises the creditor's rank
   as in T6; an edge that would close a cycle is omitted. A later change
   re-runs `C` from the start.
4. **Invalid:** `C` is re-run (T11). Debtors restored earlier in the walk
   keep the edge ids they took; Rule R may demote them again in the same item.

Each idle computation is validated at most once per demand: validating it
clears its idle flag, so every later path reaches it as non-idle and only
compares versions. The kernel proves that the ordered worklist drains within
`2 + #computations + 3 × #validity entries` jobs on any input (jobs only, not
table lookups or rank raises). On reachable worlds the walk follows an acyclic
graph: entries come from `dep` edges, which are acyclic (I12), and an idle
computation's entries are frozen until it is validated. Ranks do not bound the
walk; they are maintained for live `dep` edges only (Z#60, I14). Reactivation and validation happen in the demanding transition
(Z#33); when a body must run, T5 starts a fresh computation and T11
dispatches a replacement.

**Result versions and equality.** `version` increments on each completion
whose result differs from the previous one. The comparison is `=`, evaluated
inside the completing slice before the run is marked done, falling back to
`identical?` for values without value equality. The cutoff assumes a finite,
side-effect-free `=`; comparing infinite sequences is unsupported (B9). A comparison that throws counts as a change: the result
publishes as changed (`version += 1`, delivered once), and the journal
records `:changed`.

---

## 10. Forks

A fork is a copy of a world that continues on its own. It is cheap: the child
shares the parent's rows copy-on-write and copies a row only when one side
changes it. A fork sees everything as it was at the cut, and nothing either
world does afterwards is visible to the other. The only way back is an
explicit settlement (§11.4).

### 10.1 Taking a fork (D3, F1–F7)

**D3 – fork.** `fork(W)` is an effect of the active slice; by D0 the fork
boundary is that effect's commit. It is refused in a computation body, in a
nested slice and in a run of a fork-local task (the child would retire the
forking run, Z#77). After an accepted task `fork`, the parent continues with
`[:parent W′]`; the copied run, if it resumes in the child, gets
`[:child nil]`. A host fork (between slices) has the same cut semantics.

The child `W′` gets:
- copy-on-write views of `W`'s tables: it sees every row as it was at the fork;
- `lineage = {parent: id(W)}`;
- the inherited `observe` edges and host waits, which keep their demand in the
  child; their callbacks belong to the world that registered them, and the
  child never invokes them;
- **no** world-lifecycle rows: forks, publications, pending activation and
  ingress start empty; close state, child acknowledgements and host close
  subscriptions are fresh; an inherited lexical waiter takes its sealed
  fork-error continuation.

In `W` a fork marker `M = {child, owner: current scope}` is created and kept by
its owner scope. A host fork is owned by `W`'s root scope or, when named, by
the root scope of another world of the same family (2026-11-14), so copies of
a world can outlive it. An owner already released releases the fork.

**Handle lineage.** A handle reaches a row in a world only if that world
inherited it: the world created the row, or an ancestor created it below the
cut of the fork leading to the world (each row records its creator, each world
its `[ancestor, cut]` chain). Otherwise the operation fails
`::invalid :lineage`. World and row ids are unique within a family; family
identity is checked first. A handle names the creator's row, whichever world's
image it was made from (F1), so it rebinds into every world that inherited the
row.
- A row Rule R removed is refused to every handle operation with
  `::released`; a released world keeps T21's rules for the handles it revoked.
- A handle of a row `W` inherited acts on `W`'s image until `W` ends; one
  removed before the cut fails `::released` at its first operation.
- A `Ref` is not an allowance: resolved in the row's creating world, its alias
  joins a live generation, or starts one iff the row has an engine reason and is
  not removed, else fails `::released`.
- Publication operations in a slice check the savepoint resource's lineage: a
  descendant that inherited the resource has no authority to resume, abandon,
  consume or dispose of the ancestor's publication and gets `::forked`.

**Mode (Q3, decided).** A fork is **frozen**: rows it does not touch read as at
the cut. Computations in `W′` are always local. Following forks (a child that
tracks its parent's later changes) are deferred (2026-11-30).

**F6 – fork-local runs.** Fork-local tasks are work that must not be
duplicated by a fork (a connection, an agent turn). In every child `W′` (a host
fork, a `(fork)` effect, a savepoint basis or instance, any derived world), the
fork-local runs unretired in its source at the cut are retired by T28: no body
slice, finalizer, cleanup slice or host callback runs for them, and none of
their resources is activated, fired, acknowledged or re-armed. No operation on
`W′` observes them. T28 is `W′`'s first item, at its first gate entry, before
any ingress item, normalization or dormant activation, also in an unborn
instance. (Retiring at copy time would cost time under the parent's gate on
every fork; no operation can tell the difference.) What `W′` inherited outside
its own `live` (runs parked on `W`'s pending publications, whose root stays
with `W`) is collected at the same first entry, after T28. A child never entered
is collected or completed without it. Router obligations raised while unborn are
owed (§5.4).

**Inherited work.** Apart from fork-local runs:
- Parked runs, their activations and edges are copied as values (B6). The
  forking run's copy is parked at the `fork` effect and resumes with the child
  result (Q4).
- Physical resources are inherited as **dormant descriptors**, activated when
  `W′` is first scheduled: timers re-arm with their deadline; external waits,
  offloads and native operations fire `err ::forked` into their edges and are
  joined at once (they never had a physical counterpart in `W′`). Each fire is
  a fresh `::forked`, recorded on `W′`'s image of the owning run before it
  fires (the evidence for the link retry, §5.3).
- Inherited savepoint edges, other than `W′`'s pending activation, also fire
  `err ::forked`: the child has no publication for them.
- **Inherited cleanup waits.** Fork captures descriptors lazily (O(1)
  creation). The child inherits no parent physical controller, callback or host
  subscription authority. Its first activation resumes each inherited pending
  (or queued but not resumed) cleanup wait through its sealed error
  continuation with `::forked`, exactly once; no copied parent success may
  resume the child. This is a local failure of observation, not a re-run of
  the physical close.
- An explicit cleanup operation is a world-origin capability: using a captured
  parent operation in a child fails `::forked` before adapter registration.
  Children allocate their own operations and resources.
- This activation work is G3's term "inherited armed resources", plus inherited
  cleanup wait descriptors.

**F1 – no live references.** `W′` holds no reference to `W`'s live context:
only ids and its lineage (tokens, copy maps). It reads `W`'s rows through
clones and versions, never the live row. A live copy keeps its origin row (not
its world) alive, held but never read, so a handle of the copy names the
creator's row and every world that inherited it resolves its own image.

**F2 – when a fork ends.** Marker `M` is removed when `W′` is released, which
happens when:
- `M`'s owner scope closes (T21 closes every open explicit scope not belonging
  to a run in cleanup, so their markers go with the release); or
- `discard(W′)` is called; or
- **idle release (Q12):** `W′` has no runs (a run parked on a consumed savepoint
  does not count, S8), pins, `observe` edges, open explicit scopes, pending
  activation or handles; its root scope does not count. Physically, a `fork`
  effect's marker holds `W′` strongly (its owner scope bounds it); a host
  fork's or activated instance's marker holds it weakly. Such a `W′` stays
  reachable while anything can act in it (the host, a timer, an offload, a
  drainer) and is collected once nothing can. Its parked runs can never resume,
  so their finalizers do not run.

Dropping the last handle of a fork with live work does not release it: its
work is owned through `M`.
- A body fork accepted in a live world with an open current scope counts once
  on that scope until the child completes or is collected; the owner then
  processes `[:owned-done scope child]` (also after release), drops the count
  and rechecks scope removal and world completion.
- Host forks and instances count on their owner's world-level child
  obligations without a scope count. A host fork's obligation starts at
  creation, before its `[:fork-host W′]` commit (under `W`'s gate for its default
  owner; for a designated owner before its holder is dispatched). An instance's
  starts at its activation.
- A fork or publication basis copies the scopes awaiting normalization with the
  parent's counted scopes; its derived world drains them with `[:normalize]` on
  its first turn (at activation for an instance). Pending counts or
  normalization keep a scope from removal and a born world from completion. An
  unborn instance can instead be abandoned (E4).

**F3 – each world collects its own.** Each world applies Rule R to its own
tables. A fork copies outstanding prefix candidates at the cut, and each world
revisits or releases its own copy. A row's saved versions are dropped when no
reachable token covers them; this is physical reclamation, not a semantic
reason.

**F4 – discarding.** Discarding an activated fork cancels its runs and joins
their cleanup (T21 in `W′`). Frozen or unborn instances discarded without
activation run no finalizer, detach or physical-close callback. Release before
first execution respects that distinction and cannot detach the parent.
Activated forks finish their inherited finalizer chains and retire
independently of the parent's pending physical operation.

**F5 – memory bound.** The layer-1 invariants hold in every world. Physical
storage is bounded by the sum over live worlds of: their own rows and copies;
the versions live forks and anchors (publications) can read; the origin rows of
live copies; the copies of inherited rows each live world wrote or bookkept,
until it finishes; and the debtors of the idle computations a live world can
see. At finish a world gives up its copies, merge bases, lineage maps and
tokens (its descendants' captured maps and a basis's claims are theirs). The
owner's version index holds at most one entry per saved version, plus stale
entries of ended forks whose prune is queued. Census keys: `:copies`,
`:merge-bases`, `:saved-versions`, `:lineage-depth`,
`:inherited-rows-by-kind`.

**F7 – how a host fork is born (2026-11-22).** With its default owner (`W`'s
root scope):
- **Initial state.** `W′`'s application state is
  `init-state(copy(W.state), {world-id: id(W′)})`, or the copy without an
  `init-state`. `init-state` is pure; the fork item evaluates it after
  allocating `id(W′)` and before any other change of `W`, so its throw is the
  fork's and leaves only an unused id. Application state is outside the model.
- **Refusal at item time.** The item re-checks that `W` is born and not
  released (an item admitted before T21 can run after it; a fork from a host
  item of `W` bypasses ingress admission). A refused fork allocates and logs
  nothing.
- **Acceptance fixes the outcome.** In order: the private child (initial state,
  merge fields), its marker owned by `W`'s root scope (the `kids` count and the
  holder installed under `W`'s gate), then acceptance (Rule R, the logged
  `[:fork-host W′]`). The commit observer is isolated: its throw is reported and
  skips neither publication, handoff nor the return of `W′`.
- **Publication after the commit.** `W′` gets its collection action, then is
  published by insertion into the family registry. Automatic dispatch cannot
  enter `W′` before. Then, in order of possibility: the family's atom
  maintenance can enter `W′` on its own thread (also while `W`'s gate is held);
  the fork item puts `W′` on `W`'s after-gate list, so it is handed off once the
  processing gate is released (the caller adds no handoff, so a queued caller's
  reply never runs `W′` under the gate); and if publication fails before the
  insertion, `W′` stays accepted and owned but unpublished: its host admission
  is shut at once, its release (T21) is queued and handed off after `W`'s gate,
  and the fork throws to its caller with `W′`. A failure after insertion is the
  published `W′`'s: reported, `W′` stays published and owned. A caller holding
  `W′` may still act on it earlier, as on any world.
- **Designated owner.** A host fork with owner `O ≠ W` takes no `init-state`
  and is published at construction. Its obligation is ordered without waiting
  for `O`'s gate (E3): under `O`'s close monitor, an `O` already closing takes no
  reservation and the child is closed; otherwise `O`'s `kids` counts the child
  at once and it is published. The holder is enqueued on `O`'s ingress while
  `W`'s gate is held, `[:fork-host W′]` commits in `W`, and `O`'s handoff runs
  after `W`'s gate (a draining `O` may run the holder before `W` commits). A
  released `O` closes the child when it runs the holder; an open one holds it
  by its root scope. The reservation survives a T21 of `O` in between.
- An instance (S3) is published with all its birth fields set; a savepoint
  basis is published unborn (S1).
- **The `fork` effect** follows the same order: `W′` built privately, its marker
  counted on the run's current scope (F2, C1c), `[:fork R W′]` commits, then
  `W′` is published and handed off after `W`'s gate. A failure before insertion
  leaves the committed `W′` unpublished, its host admission shut (a host
  operation on it is refused as released), its release queued and handed off;
  the run continues with `[:parent W′]`.

### 10.2 Representation: copy-on-write with versions (MVCC, 2026-11-15)

Non-normative for behaviour, normative for memory (F5).
- A row is an identity plus its owner world's current state. The owner (the
  world whose epoch stamps it: its creator, or the fork that copied it) changes
  it in place.
- A world's epoch has an ordinal that advances at each fork it makes; a fork
  at ordinal `o` gets a token for `o`, held strongly by its lineage (and its
  descendants') and weakly by the owner.
- Before its first change to a row after a fork, the owner saves the row's
  state as a version `[k m image]` (the state seen by forks with ordinals
  `k..m`), only if a token in that range is still reachable, and restamps the
  row.
- A fork resolves an inherited reference through its lineage
  `[owner cut ordinal token copy-map]`, nearest first: an ancestor's copy as it
  was at the fork, or the owner's row at the fork's ordinal (the live row,
  cloned, if unchanged since; else its version). It copies what it writes into
  its own map. Owner and reader synchronize per row (a monitor held for one
  row clone). A root world keeps no forwarding state; a fork's copy map is
  bounded by the rows it inherited.
- **Token end.** A token ends when unreachable (held by the lineage of every
  world object, live or released and uncollected; by a publication's basis
  until `dispose`; by instances through the shared basis lineage), **or** at its
  fork's finish if unshared: the fork is released, its metadata closed, and it
  has no pending work and no armed resource. Deriving a world from a fork marks
  its token shared, which is sticky, so a shared token ends only when
  unreachable. A finished world resolves no inherited row again. When a token
  ends, its owner prunes the versions it listed (a completion item under the
  owner's gate); a version stays while any live token covers its range.

---

## 11. Savepoints and settlement

A **savepoint** stops a task at an effect and hands "the rest of the body" to a
handler as a publication. The handler can resume it once in place, or
instantiate it any number of times as frozen forks, each continuing with its
own value: particles in inference, branches in a search, retries of an agent
step. **Settlement** is how a fork's results come back: a fork can be sealed,
compared with its parent and merged, or closed.

### 11.1 Publishing and resuming (S1–S9, R#7, R#17)

- **S1 – publish** (effect `savepoint addr`). The run `R` of entity `E` parks in
  an activation (mode `one`) whose single member is a `savepoint` edge `E_sp`.
  A publication `P = {edge: E_sp, basis}` is created and the handler receives
  its handle.
  - **Only in tasks (2026-11-30).** It is refused in a computation body, like
    `fork`: with a handler for its site the effect fails there; without one it
    is the identity on its payload, as in any body. A computation run can be
    replaced and has creditors waiting for its coherent result, so neither
    in-place resume nor consume is defined for it. A computation that must
    re-run from a changed choice reads the choice as a dependency (S5).
  - **Not after T21 (2026-12-01).** No savepoint is armed in a released world.
    The wind-down cancels every run not in cleanup and a finalizer cannot
    publish (B8), so no run reaches the effect; as a guard it still fails
    `::released` in the body before any change. Without a handler it stays the
    identity. Only savepoint arms are refused: a cleanup run's timer, offload,
    op or external still arms.
  - **Publications after T21 (2026-12-01).** T21 cancels the run parked at a
    pending publication like any other. The publication survives as a snapshot:
    no longer pending (`:abandoned`), its basis an anchor until S9. Resuming or
    abandoning it does nothing and returns nil, so a handler racing the release
    does not throw. Instantiating and consuming keep working on the basis (S8
    becomes `k` instantiations, owned by the given owner, by default the
    released world, whose release then discards each instance at activation).
    The same holds for every ended publication: any cancellation of the parked
    run and the owner's abandon end it as T21 does.
  - **The basis** is a frozen basis of `W` at this commit, never run or changed,
    only forked (2026-11-22). It is unborn (E4) from construction, before it is
    published to its family, so nothing runs the work it copied. It is frozen:
    every host admission to it is refused (`::invalid :frozen`), including
    `activate`, world-state and handler changes, sent items, spawns, release
    and close requests (S9 ends it, not T21). Its family membership, atom
    sweeps and collection action are those of any world.
  - `P` is host data. It pins only its basis pages and retains `E_sp`.
- **S2 – in-place resume** (affine). The handler fires `E_sp` in `W` with a value
  (T9's savepoint branch), at most once; `P` then keeps only its basis. Once `R`
  was cancelled `E_sp` is gone, and a resume does nothing.
- **S3 – instantiate.** `instantiate(P)` creates a frozen fork `W′` of the basis
  *without activating it*:
  - Its marker is created at activation (S4), owned by the root scope of its
    owner: by default the slice's own world in a slice (which must contain the
    publication in its lineage), the publication's world on the host.
    `(instantiate p {:owner w})` names another owner of the same family (a
    session's root, say) so that instances outlive the publishing world. S3
    reads the frozen anchor and leaves the original savepoint edge alone. The
    handler runs as host code.
  - Until activation `W′` is **unborn**: host items commit, but its inherited
    work and dormant resources wait for S4. Before activation the handler may
    write in `W′` (trace entries, weights, counters, handlers).
  - Refused (`::fork-local`, Z#77) when `R` is a run of a fork-local task: every
    instance would retire it (F6). In-place resume stays allowed.
  - `R`'s copy in `W′` is parked on its copied savepoint edge, which becomes
    `W′`'s pending activation; every other inherited savepoint edge fires
    `err ::forked`.
  - `W′` is published to its family with all birth fields set (unborn, pending
    activation, owner, initial state); no thread enters it before.
- **S4 – activate.** `activate(W′, v)` fires the pending activation with `v` and
  clears it. Instantiating `P` `n` times gives `n` independent particles. Owed
  router obligations run first (§5.4). An activation whose pending savepoint is
  no longer armed is refused (`:missing`).
- **S5 – incremental re-execution.** Re-running from a changed choice is either
  S3/S4 with the new value, or T11 at the choice's `dep` edge. Both adopt the
  creations made before the site.
- **S6 – resources.** As for forks, inherited external waits fire
  `err ::forked`. A handler may refuse to publish while any exist (the portable
  savepoint restriction).
- **S7 – abandonment.**
  - When `P`'s handles reach 0, or `abandon(P)` is called, while `E_sp` is
    armed, `R` is cancelled (T14) and its creditors get `err ::abandoned`. The
    basis is freed once no fork made from it remains.
  - Dropping an unactivated instance collects it without running anything:
    nothing in it ever ran, and running its copied finalizers would repeat the
    source's side effects once per dropped particle. Discarding it releases it
    (F4).
  - Collecting a publication while `E_sp` is armed abandons it. The collector
    requests S7's item (never running it itself) under a finish reservation, so
    an accepted request runs before T21 finishes the world; one arriving after
    T21 was published submits and journals nothing.
  - A handler returning without resuming is **not** abandonment: `P` stays
    valid while it has handles.
- **S8 – consume.** `(consume! p k {:owner w})` continues `R` only in `k` new
  instances, never in its own world (2026-11-14).
  - Requires `E_sp` armed, `R` holding no resource besides its savepoint (S6)
    and not fork-local; otherwise refused and `P` stays pending.
  - The optional initializer factory and the state transformations it returns
    are pure; they use the supplied index or snapshot state and cannot re-enter
    the engine.
  - In one commit of `W`: `k` instances are created (S3, owned by `owner`), and
    `E_sp` becomes *consumed*: `R` stays parked on it, can no longer be resumed
    or abandoned, and its finalizers never run in `W`. Its continuation lives
    on in the instances only. A run parked on a consumed savepoint does not keep
    `W` alive (F2's idle release ignores it).
  - An ended (`:abandoned`) `P` whose basis is not disposed has no continuation
    left: S8 is then `k` instantiations of its basis. A resumed, consumed or
    disposed `P` is refused.
- **S9 – dispose.** `dispose(P)` ends a publication used as an anchor: if `E_sp`
  is still armed it is abandoned first; then `P` drops its basis and every
  reference to `W`. `instantiate` of a disposed publication is refused. A
  publication holds `W` only while `E_sp` is armed.

### 11.2 Addressing effect occurrences

Handlers and inference need stable names for "the third `sample` inside
particle 7's second step". Spindel gives each effect occurrence a structural
address and an optional readable path.

**Addresses (2026-11-14).** A registered effect receives, besides its `site`,
the occurrence's `key` (the site and a per-run ordinal of that site; never
keyed by `with-key`) and its `frame`: the creation keys (§8.2) of the entities
that created the run's entity, outermost first, and of the entity itself
(empty for an entity the host created). A keyed creation's frame entry
carries its keys, so a keyed child's effects are addressed by key. The frame
follows creation, not ownership, so `detach` keeps it. A consumer's address for
an occurrence is `[frame key]` or an explicit id. The ordinal is counted when
the effect is entered, before a savepoint freezes the run, so instances
continue the count of the run they copy. In task runs and their instances keys
are stable; in a computation run re-entered by T11 only creation counts are
restored, so effect-only keys after the re-entry point count from there.

**Registered effects and the savepoint op (B6).** A registered effect's
handler is `(fn [args ctx] op)`, called inside the slice.
- *Context:* the contract keys are `:effect`, `:site`, `:frame`, `:key`,
  `:path` (an address needs the last three) and `:run`, an opaque equality
  token: non-nil, equal throughout one run, distinct across successive runs of
  the same frame in a world. A computation re-run re-entered at a `dep` edge
  does not execute earlier occurrences again, so the values they returned,
  tokens included, are the earlier run's. `:effect-index` is diagnostic only.
- *Ops:* `[:value v]`, `[:error e]`, `[:external f]`, `[:await h]`,
  `[:savepoint site payload]` and `[:savepoint site payload {:address a}]` (the
  fourth element nil or exactly `{:address a}`). The three-element form
  publishes with address nil, as the built-in `savepoint` does. Any other op
  settles `::invalid :effect` through the body's error path.
- *The address travels beside the payload:* a publication carries
  `(:address P)` next to `(:payload P)`; its documented keys are `:site`,
  `:payload`, `:address` and `:world`. The payload is never wrapped: with no
  matching handler the effect evaluates to the payload itself on every path,
  also for a payload shaped like an address envelope.

**Paths (P1–P6, 2026-11-14).** Readable hierarchical names (like Gen's
`:step => i => :x`), so callers can name sites from outside.
- **P1 – label.** `(with-path p body)` (`p` a vector) appends `p` to the run's
  path for the extent of `body`; a registered effect receives the run's path
  when it is entered. Paths nest.
- **P2 – restore.** `with-path` is a `finally` region: when `body` exits by
  return, throw or cancellation the path is restored. Like any new engine-owned
  region it is not admitted inside a finalizer; restoring an entered path is.
- **P3 – inheritance.** Every run records its entity's path at creation (the
  creating run's path then; empty for a host-created entity). It changes only
  by P1/P2. The path follows creation, not ownership.
- **P4 – adoption.** A computation adopted under a different path is adopted as
  one whose inputs changed and takes the new path; a task spawned in a
  computation run under another path is replaced. An empty path is the same as
  none.
- **P5 – suspension and copies.** The path belongs to the run, so it survives
  suspension and is copied by forks and instances. Re-entry (T11) never starts
  inside a path (the region makes the `dep` edges inside it non-re-entrant), so
  a new run starts with its entity's path. Keep path regions narrow in
  computations: an invalidation inside one restarts the body.
- **P6 – metadata.** A path determines neither identity nor ownership; only P4
  compares paths. Outside a body `with-path` runs `body` unlabeled.

### 11.3 Sealing, closing and observing a close

- **`quiescent?(W)`** requires every run retired, every cleanup entry and
  outstanding resource cleared, and the ingress queue and pending work
  (callback deliveries included) empty. Host starts in flight at the seal count
  too: a start that passed admission keeps the fork busy until queued or
  running, so a merge cannot miss it.
- **`seal(W)`** refuses new host admissions (host task and computation starts,
  observations) and host source changes (write, swap, deliver, post, permit
  release, append, close, rerun). Bodies and propagation continue. A waiting
  caller gets `::sealed`. A host change or start admitted before the seal but
  processed after it records its refusal; an observation in that position
  delivers the refusal to its callback. Forks and instances start unsealed.
  `unseal` is refused after release or a close request.
- **`release-world!`** is T21's request interface and returns nil; completion
  is reported by `on-complete`/`complete?`, leftover rows by
  `diagnostics/census`.
- **`close-world!`** requests closure and returns an opaque cleanup operation,
  which `await-finalization` can wait for and host observers can subscribe to
  and withdraw from. Repeated close or observation sees one terminal outcome;
  withdrawal affects only that subscriber.
  - **Origin versus target.** `close-world!(child)` in a parent slice returns a
    parent-origin capability targeting the child; the parent's finalizer may
    await it if the downward owned-join check passes. The origin does not become
    the child because the child is the target. All capabilities for one target
    share its single physical close and terminal outcome; a new observer does
    not restart it. A copied parent-origin capability still fails `::forked`
    when awaited in a child, even its target. A host caller must select the
    observation-origin world explicitly (an origin argument or the selected
    world binding); the target is never an implicit origin. Host subscription
    needs no engine slice and grants no authority to await in another world, and
    origin selection does not bypass the ownership/join restrictions.
  - An unborn instance admits close by its designated owner, also when its
    activation found the owner released and discarded it automatically (E4),
    and even without an accepted child reservation. E4 abandons the instance's
    copied work.
  - Terminal close needs all local root-subtree obligations and resources and
    the owned children's acknowledgements. A pending child is recorded before its
    live ownership marker is dropped. Acknowledgements that need an owner turn
    queue ingress after releasing the child's gate; no thread acquires a foreign
    gate while holding one. Production counters track pending work
    independently of the verify-only census. Root-owned fork references stay
    weak; a pending close may hold its target until acknowledgement, then clears
    every controller, closure, world reference and subscriber, keeping only the
    outcome.

### 11.4 Diff, merge and transfer

- **`diff(W′)`** reports each changed inherited source with its value at the
  basis and its current value. The child records the basis on its first copy,
  before it changes the row. A source created in the child is not in the diff.
- **`merge!`** (L12, signals only) refuses unless `W′` is quiescent and sealed.
  Stamping, durability and recovery belong to the settlement layer above. For
  each inherited source the fork touched, the engine keeps
  `[identity version-number]` at the fork; change and conflict checks compare
  version numbers, and the write goes through the identity resolved in the
  parent. Only the recorded parent is an eligible target: another family throws
  `::invalid :lineage`, another world of the same family gives a refused merge.
  Every changed source must still resolve to an open signal in the parent. For
  a signal changed on both sides, the caller's pure resolver gets the identity,
  basis value, parent value and child value under both gates and returns the
  merged value; returning `::refuse` or throwing refuses the whole batch. The
  default resolver refuses every conflict. Links are not part of a merge's
  basis; a stream the fork appended to is, so such a merge is refused (C2).
- **When a merge commits (2026-12-03).** `merge!` decides in one item of the
  parent, holding the child's gate from the guard through the writes and the
  child's close request: the guard (child sealed, quiescent, born, not
  released; parent not released, shut, closing or sealed), the diff and
  resolver, the writes (T2 each, in id order), the close request. Synchronous
  parent watches run under both gates after all of it. A `true` result means
  every adopted write is in the parent's log and the child takes no further
  change. The child's physical close completes later, like any requested close.
- **Transfer of ownership.** A child owned through a root scope may move to
  another owner of the same family. The new owner reserves a child obligation;
  under the child's gate the old owner retargets its completion token and
  releases its own obligation; the new owner's holder is queued before the child
  can complete. The move logs no item; failure rolls back the reservation.
  Refused: a completed, released or scope-counted child; a released or complete
  new owner; the current owner; the child itself; any move forming an ownership
  cycle (including through a designated owner awaiting acceptance or an
  outstanding cleanup join). Lineage is unchanged.

### 11.5 Managed store settlement

When forks carry external stores (databases, files), deleting a fork's stores
must wait until nothing can still use them.
- A managed fork reserves its parent holder before reading store bases and
  keeps the reservation through publication or construction rollback. A closing
  holder seals admission; a racing fork registers before the seal or fails
  construction. An ordinary managed root owns these obligations too.
- Deleting a fork's stores needs three acknowledgements: the world has
  completed; its host users have physically exited; each direct child has
  finished the cleanup and hooks that can use those stores. Explicit discard,
  parent-ended discard and deferred cleanup obey the same rule. While an
  obligation is open the adapter keeps the exact record, store handles and
  cleanup policy needed to retry. Observing a terminal merge or discard
  decision does not discharge it, and the outcome stands if a later hook fails.
  Settlement hooks run after successful physical cleanup, also when the world
  completed after the decision; a status observer can see the decision first.
- The host supplies its local cleanup when it constructs the fork. Successful
  steps are kept on retry; a host action that can commit before throwing must
  tolerate replay. A root owner joins child settlements before releasing its
  own stores. A deadline returns the outstanding children and their state;
  failure and timeout leave the obligation open.
- Partition leaves share the physical holder and its host cleanup; each leaf
  owes its hooks. An explicit abandonment hands intact stores to boot cleanup
  and must keep any in-process obligation that still needs them.
- The per-holder safety model is `formal/src/spindel/layer2/settlement.clj`. It
  assumes each child acknowledgement belongs to the registered incarnation and
  each host acknowledgement truthfully reports physical exit. Restart recovery
  needs durable, reconstructible actions from the host.

### 11.6 Not specified yet: following forks

A *following* fork, one that keeps receiving its parent's writes to sources it
has not written itself, was designed but deferred (2026-11-30): it is not
implemented, not modelled and has no consumer. Forks are frozen. The design is
kept in the engine specification's §8.3 for when a vertical needs it.

---

## 12. Invariants and temporal laws

The invariants say what every committed state looks like; the laws say what
happens over time. Invariants hold after every commit. Inside a commit a
constraint may be broken for rows the commit is still processing (a cancelled
run's task before its result is written, the live runs of a closed scope
before the cascade cancels them); no uncommitted state is observable, since
every commit runs under the gate and every reader goes through it. The formal
model calls these parts "deferred within a step".

| # | Invariant |
|---|---|
| I1 | **Ownership.** Every non-root scope has an existing parent, except a computation run's scope and the run scope of a computation-owned task (Z#26). Every resource, non-detached task and non-detached source has an existing owner or belongs to a cleanup entry; a router's control and topic streams are held by its running row until its close obligation closes them, and router ids are unique. Every run belongs to an existing entity (possibly a tombstone). A detached source is closed; a detached task only finishes its cleanup. |
| I2 | **Referential integrity.** Every edge's creditor and debtor exist. Every activation's run and unfilled member edges exist, and its `dep` members belong to the run's computation. Every basis member exists or is idle. Prefix candidacy adds no retention reference. |
| I3 | **Liveness.** Every row is in `live(W)`, in `storage(W)`, in a cleanup entry, or admitted by §9.4. |
| I4 | **Work is reachable.** Every run not done is in `live(W)`. Every done, unretired run has a cleanup entry. |
| I5 | **Consumption.** No `wait` edge exists without its activation, except a pending host wait. No armed `dep` edge has a final debtor. An `observe` edge's `seen` never exceeds its debtor's version. |
| I6 | **Continuation placement.** Engine continuations exist only in activations, in `dep` edges (as re-entry points), in a run's active finalizer boundary and optional sealed cleanup waiter, and in its scheduled slice. Publications may hold immutable continuation values, free of engine objects (B6). |
| I7 | **Idle shape.** An idle computation has no edges, no run, an empty basis, no adoption and no prefix candidates. |
| I8 | **Closed scopes.** A closed scope owns no unfinished task run and no open source. A computation it owns is neither retained nor cancelled by it, so it may keep a run. |
| I9 | **Unwinding.** A run in `unwinding` mode has no ordinary activations and no savepoint edges; its ordinary resources are `cancelling` or `fired`; its only permitted suspension is a sealed cleanup waiter, which grants no activation or demand. |
| I10 | **Runs.** A computation has at most one current run; every other run of it is stale and retiring. A task has exactly one run until it completes. At most one run in the world holds the slice (D0). |
| I11a | **Retention comes from obligations.** Every row is part of the fixed per-world allowance (root scope and world record) or reachable by the edges of §9.2 from an outstanding obligation, a cleanup entry, a §9.4 admission, or a finalizer ref of a reachable run. Obligations: open explicit scopes; unfinished runs; outstanding resources; open or active finalizer boundaries and pending cleanup waiters; pending world close and owned-child acknowledgements; `observe` edges; pins; host handles; the pending activation. |
| I11b | **Bounded fan-out.** No table is keyed by history; a derived world's inherited rows are bounded by its cut. Each row's references are bounded by its current content: a computation's edges, basis and adoption by its last two runs' effect indices (each candidate lasts at most one run); an activation's members by its operands; a run's finalizers by lexical nesting, with at most one cleanup waiter; an operation's subscriptions and a closing world's child obligations by current observers and children; failures by the current close report; a delta log by `B`; a mailbox queue by posted minus taken; a world's lineage by its fork depth (the one bound not by current content, 2026-11-14). With I11a, retained rows are a function of the obligations' current content; the census gate measures the constant. Physical pages are bounded separately (F5). |
| I12 | **Rank.** For every `dep` edge between computations, `rank(creditor) > rank(debtor)`. Adding an edge that would break this raises the creditor's rank and propagates the raise; if the propagation reaches the edge's debtor, the transition refuses with `::cycle`. The model's precheck reports a cycle exactly when the proposed debtor reaches the creditor through computation dependencies (active edges of awake computations, saved reads of idle ones with a cached result), before version comparison and reactivation. |
| I13 | **Coherence as guards.** T9 delivers a computation's result only if it is `live`; T14 separately notifies cancellation; T12 sets a result only for a current run. |
| I14 | **Validity is acyclic.** The graph from each idle computation to the computation debtors in its validity has no cycle, so validation terminates. Witness: entries strictly decrease in (demotion pass, rank at demotion). Rank alone is not a witness: a live debtor can be raised after its creditor's demotion. |
| I15 | **Coherence of results.** (a) A `live` computation's delivered `dep` reads all have `seen` equal to their debtor's current version, and its result is the one its current run produced from all its reads (a delivery from a final debtor is immutable and needs no edge; a skipped edge is absent at completion; a rewired, undelivered member has no delivered version; a continuation inherits earlier reads in effect order). (b) An idle computation whose validity is not `invalid` has `done-epoch = epoch`, and each entry records the version its result read. (c) Hence validation reactivates a result only when every debtor still has that version. Equality is the completion comparison (`=`, else `identical?`). A stale read violates (a) or (b). |
| I16 | **Fork-local closure.** A task owned by a fork-local scope is fork-local. Every counted fork marker has a nonlocal owner scope, checked at admission. A world with pending fork-local retirement has processed no item. |

| # | Temporal law |
|---|---|
| L1 | **Prompt reclamation.** If a transition removes the last reason of a row, after it the row is removed, demoted, admitted by §9.4, in storage, or in a cleanup entry (from I3 and Rule R). |
| L2 | **Join, conditionally.** Assume each finalizer starts finitely many cleanup joins, declared joins are acyclic, physical operations complete, resources and owned children acknowledge, slices are finite and dispatch is fair. Then each wait resumes, each finalizer exits once, each run retires when its resources acknowledge, and a world closes once its owned children acknowledge. Engine-lane work runs before user callbacks, so no callback can hold it back. B9 alone does not prove asynchronous finalizer termination: loops or non-acknowledging adapters can stay pending forever, observably, and no timeout certifies a join. The extended progress proof is pending. |
| L3 | **Serial execution.** At most one slice of a world executes at any time, and host ingress never waits for the gate. |
| L4 | **No resurrection.** An operation with an invalid token changes nothing. |
| L5 | **Admission.** *Safety (proved):* if no slice is runnable and some demanded computation is dirty, then its dirty cone contains an entity blocked on a non-computation debtor, or an eligible computation needing a run exists, or the cone contains a parked task that is not blocked (which can coexist with eligible work). Deriving a cyclic wait when the first two are excluded is open. *Liveness:* under weak fairness of T11 selection, continuous eligibility leads to a dispatch; progress beyond that also assumes that once external changes cease, only finitely many successive cuts invalidate their installed run. In a released world L5 is vacuous. |

---

## 13. Goals, gates, and what is verified

### 13.1 Workloads and goals (G1–G5)

Spindel is built for three workloads: probabilistic programming (SMC particles
as frozen forks of savepoints, MCMC re-executing incrementally from a changed
choice, replay by deterministic addressing), incremental data and UI
pipelines, and long-lived agent processes whose IO goes through deferreds.
Cheap forks, multi-shot savepoints and re-entry at an effect site are
first-class.

- **G1 – memory.** Every retained row is reachable from an outstanding
  obligation (I11a); fan-out is bounded by current content (I11b); a row loses
  retention in the commit that removes its last reason, with no deferred sweep.
  Host garbage collection decides only about *own* rows with no engine reason:
  idle caches, unreferenced sources, completed results and publications held by
  the host. An inherited row's retention ends with its world's admission (T21),
  its storage when the world finishes (F5).
  - **A fork is a snapshot (2026-12-03).** Handle collection reclaims only own
    rows. A derived world never drops, removes or hides an inherited row.
    `release!` is local to the handle object; nothing crosses worlds.
  - The collected carrier of a signal's or cell's generation ends it (T19).
  - **Known mode difference.** Production keeps no row registry, so a
    computation's, task's, deferred's or mailbox's generation is carried by the
    row itself: collection never ends it (only releasing every alias does), and
    a `Ref` reaching the row can join it. T21 cannot find a computation that is
    already idle and held only by handles; it is not removed, so the rows it
    owns are not detached and its sources not closed. Verify mode does both.
    Computations demoted at or after T21 are removed in both modes.
- **G2 – resources.** Every run and resource has exactly one owner; cancelling
  an owner reaches everything it owns; a run retires exactly when it is done,
  its slice has exited, its finalizers (and any active boundary) have exited,
  it has no cleanup waiter and no outstanding resources (T13).
- **G3 – forks.** A fork costs O(1) at creation, O(touched pages) for later
  writes, and O(inherited armed resources + inherited cleanup waits) at
  activation. A terminally closed fork pins nothing. Lineage is held as ids.
- **G4 – performance.** Hard gate: median ≤ 10× missionary `m/cp` on JVM and
  Node at steady state (JVM after ≥ 100,000 warmup updates per arm); 10,000-update
  cold-start figures are reported, not gated. Goal ≤ 1×. Allocation per update
  ≤ 20× missionary. Fork and savepoint resume are reported, not gated, against
  missionary (which has no isolation, cleanup or ownership).
- **G5 – verification.** Safety is a proof gate in ansatz over opaque
  continuations (§13.2); `formal/STATUS.md` records every item. Join progress
  (L2) needs the cleanup assumptions. The engine is checked against the
  compiled model by differential testing.

**Non-goals for Spindel:** settlement capabilities and custody, durable
records and recovery, coordinated cuts, choosing merge policies (the engine
applies a caller-supplied resolver, Z#74). These belong to yggdrasil and
dvergr, built on §11.

**Gates.**

| Gate | Check |
|---|---|
| census | I11 at each quiescent point, counts by kind compared with the warmed baseline over 10⁵ iterations on JVM and Node (task loops creating fresh computations, deferreds and timers; render/unmount churn; fork churn; savepoint publish/abandon churn; signal churn). Measures the constant of the row bound. |
| perf | Paired driver, ≥ 5 interleaved trials: fanout 100, chain 50, diamond, fanin 50, switch, switch-reactive, child per run, task lifecycle, task await, fork plus savepoint resume. |
| proofs | as G5 |
| oracle | 10k generated programs with no divergence at any commit |
| api | existing public suites pass; the 0.1 → 0.2 changes (§14) approved |

### 13.2 What is proved

The ansatz model represents rows as structures in association lists, reuses
one `Reach` inductive for `live(W)`, blockedness and L5, and computes fixpoints
with fuel-bounded worklists whose `converged` flag is proved to imply the
exact result. The step is `world-step w it = then-rule-r (raw w it)`.
Preservation is proved once for the invariant as a tree of lemmas following
the step (primitive edits, composites, transitions, Rule R), restated over any
part of the invariant. Size (2026-12-01): about 81k lines in 77 namespaces,
about 6,200 hand-written and 10,600 generated theorems, all kernel-checked.

- **Proved for every reachable world:** the top invariant
  `inv := chain ∧ i5-seen ∧ inv-i9 ∧ inv-i10-slice ∧ i3` holds initially, is
  preserved by every item, accepted or refused (`inv-step`), and so holds in
  every reachable world (`reach-inv`). It covers I5, I9 (synchronous
  finalizers), I10, I12's rank order, I14, I3, I11a for the roots layer 1
  creates, I13 as guard theorems, L4 and the safety half of L5; `reach-i4` and
  `reach-l1` give I4's first half and L1 (layer-1 worlds); `reach-d0` gives L3's
  one-slice bound. Rule R's normalization lemma is proved once.
- **Layer 2:** every system reachable by the layer-2 operations
  (`SysReach`, with their premises such as fresh ids) satisfies `sysinv`:
  every live world and publication basis satisfies `inv`, completion is sound
  (a complete cell is released, has no run, every kid is done, no marker
  remains), live worlds are quiet-compatible, host joins are well formed.
- **Physical (MVCC):** in every reachable MVCC state, every active physical world
  reads each id of its ghost domain as the ghost copy tables have it
  (`mv-refinement`); a representation relation gives read correspondence to
  layer 2 and is kept by pruning and by drop/finish of an unshared slot.
- **Partial:** I1 (the model allows parent 0 for every scope kind and owner 0
  for every task); I2 (member edges of current computation runs only); I6 and
  I7 (no incoming wait or observe edge is oracle-checked only); I8 rests on a
  model-only guard whose never-firing (P10) is open and oracle-checked; I11a's
  lexical-boundary and world-close parts; I12's raise budget and its `::cycle`
  correspondence; I15 (certified traces and a restart witness, not part of
  `inv`); I16 (the run half of LOC1 and LOC3; the oracle checks the rest). L2
  proves per-run retirement under fair selection; whole-world release is open.
  T23–T26 have separate per-transition proofs (I6 at the sealed waiter, stale
  and once-only completion, descriptor preservation across T14, I9) outside
  the main induction.
- **Open:** the extended L2 progress measure for suspended finalizers; the
  simulation between `SysReach` and the MVCC representation (so no theorem yet
  says the engine's MVCC state reads as the layer-2 system); full id
  correspondence between engine and model across executions (L2-1b); D1's last
  clause; settlement on demotion and removal (reading B5); runtime
  linearizability of host histories (§6.4); L5's cyclic-wait derivation.
- I11b is a census gate, not a proof.

### 13.3 What is tested against the model

- **Oracle.** The engine writes a test-only commit log; replay checks each
  item against the model and, after each commit, compares the projected state
  (id-keyed sets, routers included), runs executable invariant checks as
  tripwires, and compares refusals. Generated programs run on a controlled
  executor that serializes allocation; a divergent program and schedule are
  shrunk greedily to a smaller witness. The **replay determinism gate** runs
  each program twice under one schedule and requires identical family
  journals.
- **Value ids.** An opaque value's id is its identity (nil is 0), interned
  weakly per family; logging never hashes, compares, traverses or forces a
  value, so verify, rows-only and production worlds behave alike.
- **Control channel.** Engine cancellation and closed signals are recognized
  by provenance (an engine-owned weak identity set), never by class or data.
- **Recorded outcomes.** Where the engine compares user values (the `=` cutoff
  at T12, capture comparison at adoption and re-spawn), the item records the
  outcome, and replay and I15 take it as evidence. A comparison that answers
  wrongly is invisible to replay; what follows from it is checked.
- **Limits.** The layer-1 model has no creation path, so a path-only
  replacement with identical inputs diverges. Ids an item draws but does not
  record are not checked; the samples do not certify per-item contiguity or
  serialized execution.
- **Body contract:** B1–B8 property tests in partial-cps and Spindel.
- **Census, soak and perf** read counts through `diagnostics/census` on worlds
  made with `:verify-rows? true`.

### 13.4 Diagnostics

Tooling, not semantics: nothing here is an item, transition or obligation,
and an engine whose diagnostics are never called does no diagnostic work.
`diagnostics/census` returns an immutable map of counts read under the
receiver's gate:

| Key | Count |
|---|---|
| `:worlds` | entries in the family's weak registry (every live world of the family) |
| `:runs` | the receiver's unretired runs; a fork not yet entered still counts the inherited runs its first entry retires (T28) |
| `:pins` | distinct rows the receiver pins |
| `:watches` | entries in the receiver's weak watch index |
| `:handles` | logical handle allowances of registered computations, tasks and sources, inherited ones included; nil without a row registry |
| `:rows-by-kind` | registered rows by `:scope`, `:computation`, `:task`, `:run`, `:source`, `:edge`, `:activation`, `:resource` (root scope included, absent kinds omitted); nil without a row registry |
| `:complete?` | as `complete?` |

The map holds only keywords, numbers, booleans and nil. The read neither
enters ingress nor drains work, so it may sample a released world with pending
cleanup or a complete one; weak entries may await finalizer removal. A call
from the receiver's own gate reads in place; a call while processing another
world is refused (B7). Census measures retention and does not itself check
I11. `(world {:verify-rows? true})` keeps the row registry without the commit
log, journals, interner or commit observer; forks and instances inherit the
mode. `:verify? true` keeps the full verifier and implies the registry.
Yggdrasil's `fork-handle?` recognizes a fork handle in any settlement state;
`fork?` asks whether a world is a fork.

The implementation design (the evidence behind the representation choices
and the measured costs) is non-normative and stays in the engine
specification's §10 and in [engine.md](engine.md).

---

## 14. Changes from 0.1

| 0.1 runtime | 0.2 |
|---|---|
| `spin` | computation |
| `spawn!`, work `task` / `submit-work!` | task (structured; `detach` for fire-and-forget) |
| `task` with options | `task-with {:fork-local? true}`; `:limits` reserved (§8.1) |
| `run-spin!` | a host wait-style delivery |
| `render-spin!`, subscriptions | `observe` |
| `parallel` | reactive computation over `await(all)` |
| `race`, `timeout` | eager one-shot task over `await(any)`: the first completion wins, errors included; ready ties go by input order; losing computations lose this race's demand; shared input tasks keep their owner. Create the race inside the task or scope whose cancellation should cancel it. |
| explicit reactive selection | `spin (await-any …)` |
| `signal`, `atom`, `deferred`, `mailbox`, `semaphore` | sources (§5.2) |
| `mult` | none: a position is already a tap |
| `debounce`, `throttle` | not in 0.2 |
| `pub`, `sub` | a router (§5.4) |
| `rerun!`, `trace/update`, `what-if`, `mark-dirty!` | writes to rerun sources (§5.1) |
| `spindel.blocking` | `offload` |
| `in-callers-world` | cross-world ingress (H4) |
| `fork-context` | forks (§10; frozen) |
| `engine.addressing/with-scope` | `with-path` (§11.2) |
| `engine.addressing/with-key`, `spin/keyed` | `with-key` (§8.2) |
| savepoint in-place resume | S2; new `instantiate`/`activate`/`abandon` (S3, S4, S7) |
| `stop-context!`, `release-context!` | `seal` / `release` |
| `with-context`, binding `*execution-context*` | `with-world`, or `set-default-world!` for a program with one world (§6.1, effective world) |
| `snapshot-context` / `serialize-context` | frozen fork plus basis serialization |

Behaviour changes (approved 2026-11-03 to 11-05): lazy invalidation (Q2) of
unobserved computations; `track` in a task is a snapshot read; forks are
frozen; structured tasks; `race` and `timeout` are one-shot tasks; `await` in
a task is one-shot; dependents wait for asynchronous recomputation unless the
dirty debtor is blocked (Q11); implicit release of idle forks (Q12); savepoint
instantiate/activate and abandonment of dropped publications; `spawn!` inside
a computation is owned by the computation; serial worlds (one slice at a time
per world on the JVM as on JS; enqueueing never waits; blocking work moves to
`offload`).

---

## Appendix: rule index

Where each rule is stated here (§) and in the engine specification (spec §).

| Rule | § | spec § |
|---|---|---|
| G1 | 13.1 | 0 |
| G2 | 13.1 | 0 |
| G3 | 13.1 | 0 |
| G4 | 13.1 | 0 |
| G5 | 13.1 | 0 |
| D0 | 2 | 1 |
| D1 | 5.1 | 4.1 |
| D2 | 5.1 | 4.1 |
| D3 | 10.1 | 8.1 |
| H1 | 6.1 | 5.0 |
| H2 | 6.3 | 5.0 |
| H3 | 6.3 | 5.0 |
| H4 | 6.3 | 5.0 |
| T1 | 7.1 | 5.1 |
| T2 | 7.4 | 5.1 |
| T3 | 7.1 | 5.1 |
| T4 | 7.1 | 5.1 |
| T5 | 7.1 | 5.1 |
| T6 | 7.2 | 5.1 |
| T7 | 7.2 | 5.1 |
| T8 | 7.4 | 5.1 |
| T9 | 7.3 | 5.1 |
| T10 | 7.3 | 5.1 |
| T11 | 7.5 | 5.1 |
| T12 | 7.6 | 5.1 |
| T13 | 7.6 | 5.1 |
| T14 | 7.6 | 5.1 |
| T15 | 7.3 | 5.1 |
| T16 | 7.6 | 5.1 |
| T17 | 7.2 | 5.1 |
| T18 | 7.3 | 5.1 |
| T19 | 7.4 | 5.1 |
| T20 | 7.4 | 5.1 |
| T21 | 7.8 | 5.1 |
| T22 | 7.4 | 5.1 |
| T23 | 7.7 | 5.1 |
| T24 | 7.7 | 5.1 |
| T25 | 7.7 | 5.1 |
| T26 | 7.7 | 5.1 |
| T27 | 7.4 | 5.1 |
| T28 | 7.9 | 5.1 |
| T29 | 7.2 | 5.1 |
| B1 | 8.3 | 7 |
| B2 | 8.3 | 7 |
| B3 | 8.3 | 7 |
| B4 | 8.3 | 7 |
| B5 | 8.3 | 7 |
| B6 | 8.3 | 7 |
| B7 | 8.3 | 7 |
| B8 | 8.3 | 7 |
| B9 | 8.3 | 7 |
| B10 | 8.3 | 7 |
| I1 | 12 | 6 |
| I2 | 12 | 6 |
| I3 | 12 | 6 |
| I4 | 12 | 6 |
| I5 | 12 | 6 |
| I6 | 12 | 6 |
| I7 | 12 | 6 |
| I8 | 12 | 6 |
| I9 | 12 | 6 |
| I10 | 12 | 6 |
| I11a | 12 | 6 |
| I11b | 12 | 6 |
| I12 | 12 | 6 |
| I13 | 12 | 6 |
| I14 | 12 | 6 |
| I15 | 12 | 6 |
| I16 | 12 | 6 |
| L1 | 12 | 6 |
| L2 | 12 | 6 |
| L3 | 12 | 6 |
| L4 | 12 | 6 |
| L5 | 12 | 6 |
| F1 | 10.1 | 8.1 |
| F2 | 10.1 | 8.1 |
| F3 | 10.1 | 8.1 |
| F4 | 10.1 | 8.1 |
| F5 | 10.1 | 8.1 |
| F6 | 10.1 | 8.1 |
| F7 | 10.1 | 8.1 |
| S1 | 11.1 | 8.2 |
| S2 | 11.1 | 8.2 |
| S3 | 11.1 | 8.2 |
| S4 | 11.1 | 8.2 |
| S5 | 11.1 | 8.2 |
| S6 | 11.1 | 8.2 |
| S7 | 11.1 | 8.2 |
| S8 | 11.1 | 8.2 |
| S9 | 11.1 | 8.2 |
| P1 | 11.2 | 8.2 |
| P2 | 11.2 | 8.2 |
| P3 | 11.2 | 8.2 |
| P4 | 11.2 | 8.2 |
| P5 | 11.2 | 8.2 |
| P6 | 11.2 | 8.2 |
| C0 | 5.3 | 4.3 |
| C1 | 5.5, 7.6 | 4.3, 5.1 |
| C2 | 5.3, 11.4 | 4.3 |
| C3 | 5.3 | 4.3 |

**Found while distilling** (to settle in the traceability check):
- `E3` (cited in F7 for a designated owner's obligation ordering) is not
  defined in the engine specification. `E4` is defined only in the
  formal plan's history (`formal/notes/history/PLAN.md`: "an unborn instance
  released before activation is complete at once"); it is used here in that
  sense.
- The engine specification calls `pub` "Rule 1 of §5.0", which does not
  exist; read here as an ordinary creation under H1.
- `C1` names both the sequence change (`await-op`, `idle?`) and the
  cancellation and completion change (T14's children, `runs` and `kids`); `C1c`
  and `C1 R4` refer to the latter.
