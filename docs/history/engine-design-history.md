# Engine design history

The [engine specification](../engine-spec.md) defines the current behavior.
This record preserves decisions in the order they were discussed. Later
entries can supersede earlier ones. Section numbers and rule names refer to
the specification. The review tags identify the discussion that led to a
change, so older proofs, traces and issue reports can still be read in context.

## Design decisions

**Resolved 2026-11-03 (user):**
- Q1, Q2 (lazy invalidation of unobserved computations), Q3 and Q10 are
  accepted. Q3's following mode was deferred on 2026-11-30 (§8.3).
- Q11 (dependents wait for every dirty debtor) and Q12 (implicit release of
  idle forks) are accepted as proposed.
- Savepoint `instantiate`/`activate` is approved.
- `spawn!` inside a computation is owned by the computation.
- The computation/task split is accepted.
- `await` in a task does not re-run on upstream change.

**Resolved 2026-11-04 (user):**
- **D0, serial worlds**, together with non-blocking host ingress (H1–H4) and
  `offload`.
  - Evidence: the spike (§10).
  - A read-only audit of dvergr and foerster found no structural reliance on
    parallel slices inside one world. The work it found:
    - dvergr: about 5 durable `post!` sites in `discourse/llm.clj` should use
      `offload`;
    - foerster: `compiled.clj:146` must use `offload`; two `theta-smc` loops
      may;
    - foerster's multi-chain HMC/NUTS driver must run each chain's driver in
      its own world (H4).
- **Strict source ownership (Z#18):** a source created by a task run is
  owned by its run scope, and is closed when that run retires, even if it
  was handed out. A long-lived source is created in an outer scope or at top
  level, or detached.

**Specification choices made in v1.3 (signed off 2026-11-04):**
- Q11 is refined by the transitive *blocked* case (§4.5.6–7).
- Re-entry (T11) is possible only at `dep` sites where the run holds no
  `finally` region and no resource (§2). Other sites restart the body. The
  stale run is cancelled normally, so nothing transfers between runs.
  Z#66 permits only explicit cleanup-operation waits in finalizers; ordinary
  parking and spawning remain forbidden (B8).
- Computations carry explicit ranks (I12).
- The row-bound constant is measured by the census gate, not proved (I11b).

**Open:**

| # | Question | Proposal |
|---|---|---|
| Q4 | Does the forking run exist in the child? | Yes: parked at the `fork` effect, resuming with a child-side result. |
| Q6 | Are mailboxes bounded? | Unbounded by default (messages are live data); optional capacity for back-pressure. |
| Q7 | What is the idle-cache eviction policy? | Must drop at `handles = 0`; may drop under a configurable cap (default unbounded). |
| Q8 | Which sources are final when unreferenced? | Unkeyed sources with `handles = 0`. Keyed sources are final only when closed. |
| Q9 | Effect-index truncation in forks and savepoints | Carry over formalism §3.4, and re-verify against foerster replay. |

## History and tags

Status: **v1.5.1, signed off 2026-11-04, with numbered spec patches.**
Q4 and Q6–Q9 proceed with their proposals (§12). **Z#66 covers lexical cleanup operations, fork isolation and world close/join.** §11.3 records the kernel-checked scope and
the remaining obligations for formal acceptance.

- v1 incorporated the decisions of 2026-11-03 and the review of v0
  (25 findings, `R#n`).
- v1.2 adopted **serial worlds** (D0) and fixed the review of v1.1
  (19 findings, `V#n`).
- v1.3 fixes the review of v1.2 (14 findings, `W#n`). It also applies the
  ansatz feasibility read (`A#n`):
  - **A#1:** opaque continuations;
  - **A#2:** an explicit cleanup table;
  - **A#3:** Rule R as a filter by `live`;
  - **A#4:** I11 split into I11a and I11b;
  - **A#5:** I13 as transition guards;
  - **A#6:** explicit ranks;
  - **A#7:** restricted finalizers;
  - **A#8:** L5 split into its safety and liveness halves;
  - **A#9:** no downward scope edges.
- v1.4 fixes the review of v1.3 (12 findings, `X#n`). Its main change is to
  make re-entry restricted, with no transfer of state:
  - a `dep` edge is re-entrant only at a site where its run holds no
    finalizer and no resource;
  - re-entry cancels the stale run normally and starts a new run from the
    edge's continuation (T11).
- v1.5 fixes the targeted review of v1.4 (`Y#n`). The fixes are local:
  - unchanged settlement requires a completed current run;
  - replacement cancels only the run being replaced;
  - group-await sites restart;
  - the inline budget counts ingress items;
  - a running run retains its finalizer refs;
  - detaching sources happens inside normalization.
- v1.5.1 clarifies retention after the ansatz §3 model (`Z#n`); no
  behavioral change:
  - `needs-run` is defined through `C.run` (Z#1);
  - creations are held through handles, with no "consumed" marker (Z#2);
  - finalizer refs are sources, and are kept as storage (Z#3);
  - armed publications with handles are roots (Z#4);
  - every source with `handles > 0` is admitted (Z#5).
- v1.5.1 also settles questions raised by the ansatz transition batch
  (Z#6–Z#19): resource debtors, slot positions, epoch steps, observe
  firing, refusals, effect indices, creation handles, pin counts, the
  `track` domain and the retirement order.
- Spec patches after sign-off, from the engine and the model (Z#20–Z#25):
  - Z#20: a settle, changed or not, delivers to unfilled activation members;
  - Z#21: suffix baselines keep retaining their debtors until adoption ends;
  - Z#22: on restart, E's baseline advances when the new run reads it;
  - Z#23: computations owned by a removed scope get `owner := ⊥`;
  - Z#24: validity uses the version each edge last consumed;
  - Z#25: detach also runs after the filter; T13 clears `K.run`; T10 cascades fully;
  - Z#26: a task run's scope has the task's owner scope as parent; a
    computation run's scope has none;
  - Z#27: pending host waits are roots (T22);
  - Z#28: T6 always allocates the activation id, even on the fast path;
  - Z#29 (fork = snapshot, 2026-12-03): `handles` counts the unended
    *generations* of a row in its creating world. A generation has one
    carrier, shared by every alias that joined it there; `handle-new` starts
    one (after the predecessor's `handle-drop`, so the count is 0 or 1) and
    T19 ends one: the carrier's collection, or the explicit release of every
    alias that joined it. A derived world never counts an inherited row: its
    `handles` is frozen at the cut and not read;
  - Z#30: a settle fires every dep out-edge whose consumed version differs
    from the debtor's version (covers a debtor that completed changed while
    pending and then settles through the unchanged path);
  - Z#31: `await` on a signal or cell reads its current value at once (in a
    computation through a dep edge, like `track`; in a task as a snapshot);
  - Z#32: computations are never final in layer 1 (T3 replacement and
    explicit re-execution can always re-run them), so dep edges on them are
    not finalized (D1, T10);
  - Z#33: demand reactivates an idle computation in the demanding
    transition (`idle := false`, validity checked); a fresh one starts by T5 and an invalid predecessor is replaced by T11;
  - Z#34: a filled activation resumes its run in the filling commit; the
    run's next slice, like a new run's first, is a scheduling choice
    (`schedule r`); T12 includes the slice's exit;
  - Z#35: a cleanup slice unwinds the run's open finally regions innermost
    first, in one slice (the CPS error path runs them in sequence); each
    region's exit is a `finally-exit` item, so L2's measure still drops by
    one per finalizer;
  - Z#36: `deliver` is not a write: no computation consumed the undelivered
    deferred, so delivery marks nothing; it fires and finalizes (§4.3);
  - Z#37: host cancel of a run that holds the slice is refused (D0); posts,
    releases and writes to a closed source are refused; release-world drops
    every handle count to 0 (T21);
  - Z#38 (I1): a cleanup entry retains its run scope's ancestors as storage,
    so a scope's parent exists while any descendant scope is kept;
  - Z#39 (I5, T14): a cancelled entity becomes final; its dep creditors get
    the error delivery and their edges are removed (T10); T11 consuming an
    E whose debtor is final removes E instead of re-arming it;
  - Z#40 (B8, I9): a finalizer may write, deliver, post, release and close,
    nothing else: no creation, no track, no await, no offload; an unwinding
    run therefore holds no armed resource;
  - Z#41 (Z#26): `detach` re-parents the task's run scope to the new owner;
  - Z#42 (I10): demoting a computation steps its epoch when it cancels the
    current run, so a run kept in cleanup is stale;
  - Z#43 (T12, B-contract): completion with open finally regions is refused
    (the CPS body cannot produce it);
  - Z#44 (D0): host operations issued inside a slice (write, deliver, post,
    release, cancel, ...) are effects of the slice-holding run, processed at
    once; ingress from other threads is processed between slices;
  - Z#45 (§8.1): observe edges and host waits a fork inherits keep their
    demand in the child, but their callbacks belong to the parent's host
    and are not called there;
  - Z#46 (B6, Z#44): a host operation issued inside a slice acts on the
    slice's world, whatever world its handle was made in, so a body copied
    into a fork addresses the fork;
  - Z#47 (D3/Q4): `fork` is an effect of task runs (a computation's body
    cannot fork); the parent continues with `[:parent W']`, the child's copy
    of the run resumes at the effect with `[:child nil]`; forking from a
    nested slice (an inline demand) is refused for now;
  - Z#48 (I5, T7): `track` on a closed (final) source delivers its value
    once and its dep edge is consumed at once, as `await` on a final debtor
    (T6, T10);
  - Z#49 (log): a done run's slice that returns with the slice still held
    (a cleanup slice, an unwinding run) is the item `slice-exit r`;
  - Z#50 (I7, I10, model proofs): a result is `ok` or `err`, never none
    (T12); a filled activation resumes its run only when that run is parked
    on it, so a cancelled run never continues, and a savepoint `resume` or
    `activate` whose run is no longer parked there is refused (T9, S2, S4);
    `cancel(R, replace)` on a task run is an ordinary cancel (Y#2);
  - Z#51 (I5, §3.4): reactivation takes no dep edge on a debtor that became
    final while the computation was idle; a matching version keeps the
    result valid and the edge is consumed, as T6/T10/Z#48. In `slice-exit r`
    (Z#49), T13 retires the run within the item, as T12 does (Z#34);
  - Z#52 (I1, Z#38/Z#41): the ancestors a cleanup entry retains are its run
    scope's current chain through the parent fields, recomputed by each Rule R
    pass; a `detach` that re-parents a scope in the chain moves retention to
    the new parent. A run scope is removed no earlier than its run's
    retirement (T13 step 4), even when an ancestor's close empties its
    subtree first;
  - Z#53 (I5, T10, T16): closing a source fills its unfilled members and
    wakes its waiters (`dep` and `wait` edges alike): with the value for a
    signal, a cell or a delivered deferred, with `err ::closed` for a
    mailbox, a semaphore or an undelivered deferred. No run stays parked on
    a final debtor;
  - Z#54 (§4.3): `track` is for signals and cells; `await` on a mailbox is
    `take`; `await` on a semaphore, a group await with a consuming member,
    `track` on another kind and a host read of a mailbox or semaphore are
    errors;
  - Z#55 (T15, T17): a resource effect is one effect and one item
    `arm st kind k fresh` (resource, activation, wait edge allocated in that
    order); T15 retires the run (T13) within its own item, as Z#49/Z#51 do;
  - Z#56 (T21, §3.2, I1): a released world still accepts its finalizers'
    effects and its resources' completions, so cleanup joins (L2); a done
    task leaves its owner scope when its run retires, not when it finishes,
    so a cleanup entry keeps its tombstone and owner chain; the root scope
    is never removed;
  - Z#57 (§4.3, Z#53): `take`/`acquire` on a closed source consumes what is
    left; when nothing is, the effect fails at once with `err ::closed` (the
    take item is still committed, its wait edge consumed), instead of
    parking a run that nothing can wake;
  - Z#58 (F2, Q12, S3, S7; second lifecycle design): forks are owned through
    markers in a per-world table (never inherited); owner close and
    `discard` release the child through its ingress, scheduled after the
    parent's gate is left; `fork`-effect markers are strong, root-owned
    markers (host forks, activated instances) weak, so an unreachable
    root-owned fork is collected without running its stuck finalizers; an
    instance is
    unborn until activation, gets its marker there, and is collected
    without running anything when dropped unactivated; a dropped pending
    publication abandons its run;
  - Z#59 (§4.5.1, T11, L5): marking starts only from computations whose
    dep edge on the written source fires (armed); T11's `E` is the earliest
    fired dep edge in effect order (edge id breaks same-site ties) and its suffix
    is every later dep edge in that order. After T11 commits, any fired dep
    edge of C implies that the installed run is stale (C.epoch > R.epoch);
    C needs another dispatch when demanded and eligible;
  - Z#60 (§3.4, A#6): validation visits each idle computation at most once
    per demand and terminates by the acyclicity of validity entries, not by
    rank (ranks track live dep edges only); invariant I14 states the
    acyclicity;
  - Z#62 (§4.3, M6 parity): `semaphore(n)` starts with `n` permits and has
    maximum `n`; a release at the maximum is refused; a granted acquire
    delivers `:acquired`;
  - Z#63 (T15, T17, T18, §8.1; M6 R2): resource kind `external`. Its arm
    calls the host registration after the commit; its completion is a
    one-shot completion item (fire, then ack), accepted after release; its
    cancel calls the host cancel, which either answers `joined` (ack at once)
    or leaves the physical completion outstanding (it acks later, its value
    dropped). A resource's physical controller belongs to the world that set
    it: a copy in any other world holds none (F1), and an inherited external
    resource is dormant (§8.1);
  - Z#61 (T6, M6 parity with the old `parallel`): `await(all)` is fail-fast:
    its first `err` slot resumes the run with that error, and the unfilled
    members are released as `any` losers (loser tasks created for the await
    are cancelled);
  - Z#64 (§3.3 demotion, §3.4): a computation demoted while dirty (its
    result not for its current epoch: invalidated, or re-demoted at once
    after a failed validation) records validity `invalid`; validity is
    derived from its `dep` edges only when its result is current. Before,
    an idle chain read from the top returned a stale result.
  - Z#65 (§13; campaign decision 2026-11-05): public `race` and `timeout`
    are eager one-shot tasks. The first completion, including an error, wins;
    already-ready ties use input order. Shared input tasks are observed, not
    owned. Losing computations lose the race's demand. Create a race inside
    its owning task/scope to propagate cancellation; an externally created
    race is shared. Explicit `spin (await-any ...)` remains reactive.
  - Z#66 (§2–3, T12–T14, T21, T23–T26, B3/B8/B9, I6/I9/I11, §8.1,
    L2): explicit one-shot cleanup operations may be awaited only in
    lexical finalizers, including on normal entry. Cancellation publishes its
    result before cleanup retires, and preserves a sealed cleanup continuation.
    Inherited waits fail locally with `::forked`, including queued completions.
    World close/join additionally needs owned-child terminal acknowledgement
    (second slice). This supersedes Z#35's one-slice unwind and Z#40's prohibition
    of all cleanup waiting; ordinary offload remains forbidden. §11.3 records the
    proof status for these transitions.

  - Z#67 (C1, user decision 2026-11-16, `c1-cancellation-joins-design.md`):
    world completion (T21: released, every run retired, owned worlds complete
    or collected; host subscriptions that survive release), cancellation of
    the whole run-scope subtree at request time (T14, Q10), synchronous
    finalizers (B8 reduced to suspension), `await-op` with a race-safe
    controller and `idle?`. Task-level joins, deadlines and cross-world
    `spawn-in` follow; Z#66 slice 1 now implements cleanup operations.
  - Z#68 (T21, Z#40, Z#56; found by the C1 model): a released world takes no
    new root, also from its own cleanup slice: observe, pin and host waits
    are refused (`::released`, no item), so a quiet released world stays
    quiet. A Z#40 effect on a row Rule R already removed (a finalizer still
    holding a handle T21 revoked) reaches nobody and is not an item; the
    engine cannot record a finalizer's refs (§3.2 X#7) and relies on this.
  - Z#69 (Q10, Z#41; found by the C1c model check): `detach(K, S)` is refused
    when `S` lies in `K`'s own run-scope subtree (`K`'s run scope is on `S`'s
    parent chain). Otherwise re-parenting the run scope under `S` closes a
    cycle and neither scope is ever removed. Invariant: scope parents are
    acyclic.
  - Z#70 (C1c stage A, user decision 2026-11-16, `c1c-task-joins-design.md`
    v4, `c1c-options-evaluation.md`): **task completion.** A task is complete
    when it is done, its run has retired (T13) and its run scope was removed
    (Z#18) or never materialized; a scope is complete when its row is
    removed. Both are derived from the scope tree and stable. A run scope
    records its task when it is materialized. In T13, world completion (W1) is
    checked last, so a complete world implies every task in it is complete.
    Host `on-joined(K, cb)` / `await-joined` require a task handle in the
    target world's handle space. They deliver once K is complete, or
    once its world is (an unborn instance's tasks never run: abandoned). They
    make no row, edge, handle or id and no item, are admitted after release,
    and are not inherited by forks. Not covered (stage A): computations
    created in the body and the tasks they own (world completion only), and
    forks owned by the task's scopes (stage B, Z#72). `detach` is refused into a
    scope of another world (family and lineage).
  - Z#71 (L12, W6, H2; a flaky merge test): engine metadata jobs (MVCC
    version pruning, handle-token drops, atom sweeps) are never ingress items
    and never work: each takes the gate only by trying, retries later, and
    hands off. `merge!` returns only after its item ran (as `host-call!`; B7)
    and waits out a turn or metadata job that holds the child's gate; it
    refuses only on the L12 conditions, never because a gate was briefly
    held (at top level; a direct call from a nested entry only tries, H2
    two-world items, 2026-12-03). The wait forms no cycle; it is not
    guaranteed to end under unbounded contention (the gate is not fair). Before, version pruning was an ingress item, so a merge racing it
    saw a non-quiescent child, and a busy parent gate made `merge!` return
    false while the merge still ran later.
  - Z#72 (C1c stage B, `c1c-task-joins-design.md` v4 L2, model
    `spindel.owned`): **owned-fork counts.** A fork made by the `(fork)`
    effect while its world is live and the forking run's current scope `s`
    is open is counted on `s` (W-OWNED-N) until it completes or is collected;
    the owner then runs the internal item `[:owned-done s child]` (accepted
    after release), which drops the count and applies Z#18 at `s`. Host
    forks and instances are owned weakly by the root scope and are not
    counted. A fork, savepoint basis or instance inherits the parent's
    counted scopes, with what the parent has not normalized yet, as
    W-NORMALIZE; it drains them at its first turn (an instance at its
    activation) with `[:normalize]`, applying Z#18 at each. Z#18 keeps a
    scope with a count or in W-NORMALIZE, so a task joins (Z#70) only after
    the forks its scopes own. W1: a world completes only with no count and
    an empty W-NORMALIZE; `[:owned-done]` and `[:normalize]` re-check it. A
    host item may precede the first-turn drain (the inline fast path), and
    the release of a child may precede its owner's `[:owned-done]`: neither
    completes a world early.
  - Z#73 (Z#68, H2; found by the foerster re-pin): Z#68's refusal goes to the
    caller only while that caller still waits on the operation. An observe or
    pin admitted before T21 but processed after it, in a turn another thread
    drains, is revoked as T21 revokes roots: its observe callback receives
    `::released`, its pin is dropped; no item either way. Before, the refusal
    was thrown into the draining thread (foerster: `release-world!` threw an
    observer's refusal).
  - Z#74 (§9, L12, R2, R6; C2, model `formal/c2-merge` sys.clj; user decision
    2026-11-17, option C; eligibility amended 2026-12-03): **seal, diff,
    resolver merge, transfer.** A changed source merges when the parent's
    source is an open signal not removed in the parent (one predicate in
    every mode); the batch's writes all apply before any watch they notify
    runs.
    `seal(W)` refuses host admissions (task and computation starts from the
    host, observe) and every host source change (write, swap, deliver, post,
    semaphore release, append, close, rerun) until `unseal(W)`; bodies and
    propagation continue. A refusal throws `{:spindel/sealed true}` to a
    waiting caller; an item admitted before the seal and processed after it
    is a refused log entry (an observe's callback receives the refusal).
    Forks and instances start unsealed. `unseal` is refused in a released
    world. `diff(W′)` lists the inherited sources the mergeable fork changed,
    with base and current value; the base value is recorded at the fork's
    first copy of the row, which precedes its first change. `merge` uses this
    recorded basis and requires the child's recorded parent, in the same
    family, as its target (another family is refused with
    `:spindel/invalid :lineage`; another world of the family is a refused
    merge).
    It requires the child sealed and quiescent as above (no unretired run, cleanup entry
    or outstanding resource, empty ingress; model F2: a run parked on an
    armed resource could fire and write after the seal), and the parent
    unsealed. A source both sides changed is passed to the caller's
    resolver `(f source base parent-value child-value)`, which returns the
    merged value or a refusal; it runs under both gates, is pure, and a throw
    is a refusal; the default refuses (L12 as before). One refusal refuses
    the whole merge. `transfer(m, k2)` moves the ownership of a fork owned by
    a root scope (host `fork!`, `:owner`, an instance) to `k2` of the same
    family in two steps (model sys-xfer-reserve/-move): `k2` reserves the
    obligation (kids + 1), then the old owner, under `m`'s gate, retargets
    `m`'s token to `k2`, drops its holder and ends its own obligation, and
    `k2` takes the holder in an item queued before `m` can complete; any
    failure undoes the reservation. Refused: a counted `(fork)`-effect
    child (it stays in its scope), `k2` the current owner, released or
    complete, or `k2` = `m` or a world `m` owns. A move is also refused if it
    would close a cycle through a designated owner awaiting acceptance or
    an outstanding cleanup join. The token move is
    no log item. `descendant?(w, a)` is the lineage test; transfers change
    no answer.
  - Z#75 (I12, I14, §4.5.6, C1 Q5/Q8, T1/T2/T20; found by the ansatz formal
    review): (1) reactivation (validate) raises the creditor above each
    computation debtor as T6 does, and drops an edge whose raise would close
    a cycle: a debtor may be raised while its creditor is idle. (2) A host
    source change or host start admitted before T21 and processed after it is
    refused in its item (a refused log entry; a start allocates no id, its
    handle stays unbound), except a run's own slice (Z#40). (3) The blocked
    predicate and its propagation have no depth bound: from depth 64 on an
    exact iterative walk replaces recursion (a cycle is not blocked).
    (4) Kinds: write on signals and cells, deliver on deferreds, post on
    mailboxes, semaphore release on semaphores, take/acquire on mailboxes and
    semaphores, pin on computations, tasks and sources; misuse throws to the
    caller, or is a refused item when only the item sees it. Readoption by
    creation key (§5.2) needs the same kind; a rejected predecessor stays in
    the adoption basis. `await-any` of no input is an error.
    `world-id` is public (unique within a family).
  - Z#76 (C1 Q5/Q8, T1/T3/T4; user decision 2026-11-18, model `world-released` on
    body paths): a released world takes no new work from bodies either: a
    body's spawn, computation, source or sequence creation in a released
    world throws `::released` before any item or state change. (Releasing
    from a body already cancels every run: T21 cancels every run that is not
    already in cleanup, wherever its scope is (2026-12-01); the refusal
    makes the rule explicit rather than a consequence.)
  - Z#78 (H2, H3; found by the dvergr port, 5d): a throw from a queued host
    item or a host callback belongs to that item's or callback's caller. The
    thread that processes it (another caller's inline budget, or the drainer)
    reports it and continues the turn; before, it escaped into that thread,
    so e.g. `release-world!` could throw `::released` from a `send-world!`
    item that wrote a source in the released world. Items run inline by
    their own caller still throw to it. No transition changes (a throwing
    item commits nothing it has not committed).
  - Z#79 (H2; user decision 2026-11-21, dvergr step 6b): **opt-in
    per-thread queued dispatch.** A JVM host thread inside
    `without-inline-turns` that holds no gate takes the non-inline path for
    its own operations, with the queued-result semantics listed in H2. A
    rejected handoff runs the drainer on a fresh platform thread instead of
    leaving the world marked scheduled with its queue stranded; a gate
    holder hands off also when its item throws; a host fork schedules its
    child from the fork item. No
    transition changes (another legal commit order); the model needs no
    change.
  - Z#80 (B3; user decision 2026-11-21, dvergr step 6b): **hard abort of an
    SCI activation past an elapsed-time budget** (`sci`,
    `:slice-budget-ms`), checked at polls, so it can also abort finite
    code. An explicit B3 exception, see B3. No transition changes: the run
    completes through T12 with an ordinary error, after its open regions
    exit and leave in the model's order.
  - Z#81 (§2, B3, T11; user decision 2026-11-21, review of PR #340): **no
    re-entry inside a running finally clause.** A `dep` edge registered
    while its run executes a finally clause is not re-entrant, also for an
    `await` (before, the engine and the model's `await-cont` counted open
    regions only, the model's `track-cont` every finalizer). An invalidation
    there restarts the body. Before, T11 resumed the new run inside a clause
    it never entered: B8's suspension check saw no clause, and the clause's
    end left an orphan `finally-leave`, which the engine now refuses as the
    model does.
  - Z#82 (§5.2, §8.2; phase D, user decision 2026-11-22): keyed creation. A
    creation inside `with-key` has the creation key `(site, K, n)`;
    adoption, re-spawn and readoption find the predecessor by creation key.
    The model is unchanged: ids are item inputs.
  - Z#83 (§5.2, T12, T29; user decision 2026-11-26, review of the keyed
    restart fix): **a rejected predecessor from `basis` joins the adoption
    basis.** A restart from the body re-creates its kept prefix (T11); a
    creation that rejects such a predecessor (a captured non-scalar is
    compared by identity) moved nothing before, so every restart left one
    more running generation in `basis` (unbounded, against I11b), and the
    engine's keyed adoption map lost a generation at the next full cut. The
    new item `[:reject R X]` (T29) moves `X` to the adoption basis, so T12
    releases it as it does a rejected suffix predecessor, and `basis` holds
    each creation key once.
  - Z#77 (§1, §2, T4, T28, §5.2, I16, §8.1 F6, D3, S3/S8, §13; user decision
    2026-11-18, dvergr F9, `fork-local-design.md`): **fork-local tasks.**
    - A task started with `task-with {:fork-local true}` is fork-local, and
      so is every task its runs spawn under their scopes (fixed at creation;
      computations and their tasks never).
    - In every world derived from one that holds fork-local runs (host fork,
      `(fork)` effect, savepoint basis and instance, a fork of a fork), those
      runs are retired by the internal item `[:retire-local]` (T28),
      processed at the child's first gate entry before any other item, turn
      or activation:
      - no slice, finalizer, cleanup slice, host callback, resource fire,
        acknowledgement or timer re-arm happens for them;
      - their tasks without a result become final with `err ::forked`
        (`:spindel/fork-local true`), which inherited waiters receive, and
        complete (Z#70) in the child;
      - the sources their scopes own are closed (Z#18).
    - Everything else is inherited live as before.
    - Refused (`{:spindel/invalid :fork-local}`): `(fork)` in a fork-local
      run; `instantiate`/`consume` of its publication; the option inside a
      computation; `detach` of an unmarked task into a fork-local scope (a
      refused item).
    - Before this item, the inline fast path could process a host item in a
      never-entered fork before its first turn. That stays true for dormant
      activation and normalization; T28 precedes it.
