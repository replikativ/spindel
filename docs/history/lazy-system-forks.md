# Design draft: every fork forks its systems, lazily

Status: accepted 2026-12-18 and implemented on this branch (spec §9 "Engine forks of worlds with stores"). Not normative; kept as the design record. Touches
`src/org/replikativ/spindel/yggdrasil.cljc` (the adapter, not engine core)
and, if we pick option H2 below, one small engine extension point.

## Problem

A Spindel world can hold registered Yggdrasil systems (Datahike, Geschichte
worktrees, CRDT sets). Today only `ygg/fork!` makes a world that can branch
them. Every other fork is *unmanaged* (F10): `sp/fork!`, the `fork` effect,
savepoint `instantiate`/`consume!` and `fork-world!`. An unmanaged world:

- cannot resolve a system for writing (`system` throws `::unmanaged-world`);
- reads a system only at its nearest managed ancestor's *recorded base*
  (`view`), and is refused (`::no-frozen-base`) when that ancestor registered
  the system itself, because the registering world records no base.

Consequences:

- Foerster particles under `:world-policy :fork` cannot see a caller's
  systems at all. They are savepoint instances of a plain fork of the caller.
- In a dvergr room, `smc-infer` with a model that writes a file fails with
  "Current world has no filesystem" in every particle.

On Spindel 0.1 a registered system was a signal-like value in the world.
Every fork overlaid it, so particles wrote to their own branches. The 0.2
port dropped this by accident.

## Goal

One forking mechanism. Every fork of a world forks its systems, and pays
nothing until it writes:

- a world that never writes a system pays nothing beyond today's fork;
- its reads see the system as of the fork cut, like any inherited row;
- its first write branches the store lazily at that cut, which is the
  existing `branch!` path that dvergr relies on since #503;
- every durable branch is discoverable for crash recovery (dvergr's journal);
- no durable branch outlives an abandoned world beyond a bounded, named
  window.

Non-goal: a second, in-memory speculation tier. Rejected 2026-12-18.

## Design

### D1. A system's head is world state

Today `[::systems sid]` is `{:base b :meta m}`, with `b` nil in the
registering world. Add `:head`, the snapshot id the world currently sees:

- in the registering world, the canonical handle's head;
- in a branched world, its overlay's head;
- otherwise, inherited.

Because `:head` lives in world state, every engine fork copies it at the cut
through MVCC, with the same race rule as a signal (spec "Which value does a
fork inherit?"): a store commit belongs to the cut iff its head was
committed to the world's state before the cut. The store holds the content;
the world holds the version.

How the head gets into world state:

- **W1, writes through the layer (primary).** `ygg/write!` (new; also used
  by dvergr's workspace gate and Foerster's helpers) resolves the handle,
  runs the write, then stamps `:head` with `swap-world!` before returning.
  An offloaded body write therefore stamps before the body continues, so
  before the run's next savepoint. To check: host ingress order of
  `swap-world!` versus the offload's completion.
- **W2, host writes not through the layer.** A `Watchable` watch on
  canonical and overlay handles stamps the head asynchronously after each
  commit. That is "the write committed after the cut" for any fork that
  races it, which is allowed by the fork semantics.

Reads: `view` in a world without its own handle opens `as-of :head` on the
nearest handle. This removes `::no-frozen-base`: the head is the frozen base.
A world with its own handle (registering, branched) reads that live handle.

### D2. The first write mints a holder

The "refuse unmanaged" branch of `holder-for-write!` / `system` goes away.
In a world with an inherited holder and no own holder, the first `system`
call:

1. mints a holder for `w`, marked **lazy**;
2. registers a settlement record under the world's **durable anchor**
   (D3), with `:bases {sid {:snapshot head}}` taken from `w`'s state;
3. branches with the existing `branch!`, which opens an overlay at the base
   on the anchor's handle (D4).

Single flight per world, as in `branch!` today. A world that never writes
never reaches this.

### D3. Lazy records hang off a durable anchor, not off their fork parent

Particles are consumed: `copy!` ends the source particle's world, and F11
discards the unsettled children of a world that ends. A lazy record
therefore never names another lazy holder as its parent. Its parent is the
nearest **durable** managed ancestor: a world made by `ygg/fork!` or a
registering world, such as dvergr's room or Run fork, or the application
world Foerster forked from. The chain of inherited holder keys finds it.
The lineage between particles is kept only as data in the record
(`:derived-from`), for recovery and diagnostics.

Consequences:

- Overlays never stack per resampling generation (D4).
- A lazy record inherits the anchor record's `:meta` and `:journal` (and
  `:locate` through the parent chain), not `:before-cleanup` or `:on-discard`,
  which act on the anchor's runtime (dvergr review, 2026-12-18). dvergr's fork journal therefore gets a row,
  with locators, when a particle branches, before its first write lands, and
  `recover!` after a crash discards it like any other row.
- F11 still applies at the anchor. When the room, Run or caller world ends,
  every unsettled lazy branch under it is discarded.

### D4. Branches open on the anchor at a sibling's commit

`branch!` today opens the overlay "over the immediate parent's handle", and
the record's parent is that same holder. A lazy record keeps both on the
anchor: it settles there (D3), and its overlay opens on the anchor's handle
at `:head`, which may be a commit made on a sibling's or ancestor's branch.
That works because every overlay of a system shares the store, provided
`:head` names a store-level version. Overlays therefore never stack per
resampling generation.

Checked in a REPL on 2026-12-18 (Spindel 5b7bc068, Yggdrasil 0.3.52):

- **Datahike shares one store.** An overlay opened on the root handle at a
  commit made on a sibling fork's branch sees the sibling's write, and still
  sees it after the sibling is discarded.
- **Geschichte: use checkpoint origins, not logical snapshots.** Each
  workspace is a Datahike branch with its own logical commit catalog, so a
  *logical* snapshot taken on a sibling is unknown at the root ("Unknown
  Geschichte historical snapshot"). But all workspaces share one Datahike
  store. A **checkpoint origin** `{:version 1 :kind :datahike :commit
  <datahike-commit> :source {:store … :repository …}}`, taken on the
  sibling's branch and passed as `{:checkpoint origin}`, opens from the root
  handle. The resulting workspace:
  - sees the sibling's committed files and its uncommitted worktree state;
  - leaves the root unchanged;
  - survives the sibling's discard.

  Yggdrasil 0.3.52 and Geschichte main already support this. No Geschichte
  change is needed. For Geschichte, `:head` is therefore the checkpoint
  origin of the workspace's current Datahike commit. Missing: an exported helper that returns a system's
  current checkpoint origin. The test builds it by hand, from
  `d/commit-id`, the store identity and the repository id. Retention is a
  separate question: "an origin conveys neither authorization nor GC
  retention", so D5's root rule applies to Datahike commits named by
  `:head`.
- **Other adapters.** The convergent CRDT systems (`yggdrasil.convergent.*`:
  sets, maps, cdvcs) keep their nodes in one content-addressed store; still
  to test like the Datahike case. Rule for every adapter: `:head` must name
  a store-level version that an overlay opened on the anchor can resolve, as
  a checkpoint does. An adapter without one supports only first-generation
lazy branches. It refuses a base from a sibling with a clear error.

### D5. When a lazy branch may go away

A lazy branch's commit can be the base of descendants that have not
written yet. Deleting the branch ref is fine; collecting its commits is
not, while such a descendant lives.

- **Default: bulk at the anchor.** Lazy branches live until the anchor
  settles, or until the owner prunes them explicitly (P1). That matches
  F11, needs no reference counting, and bounds the window to one inference
  or Run.
- **P1: explicit prune.** `ygg/discard!` on a lazy record (`ygg/fork-of w`
  finds it). Foerster knows its particle ancestry and can discard the branch
  of a particle with no live descendant, at each resampling step. dvergr
  discards an Attempt's branch when the Attempt is abandoned.
- **Store GC** must treat commits named by live records (`:bases`,
  `:derived-from` heads) as roots. To check that `datahike_cleanup` and the
  Geschichte cleanup only delete refs and leave collection to a separate,
  root-aware pass.

Rejected for now: counting live descendants per lazy holder. It needs an
engine notification per derived world (H2), and it would put a cost on
every pure fork.

### D6. Body access

B7 stays: `system`, `view` and `write!` are host operations. An offload
must not call into a world synchronously (spec §5.0), and these read and
write world state, so a body does not reach them through `offload`.
Instead (changed after review, 2026-12-28) a body's access has three steps:

1. at its site, the body reads `(ygg/plan state)` from its own world state;
2. an offload runs `write-planned!` or `view-planned` with that plan: it
   mints a lazy record when needed (host registries and the journal only),
   resolves the handle, runs the store I/O and reads the new head with an
   order number; it calls no world;
3. when the body resumes, `(sp/swap-world! w ygg/commit c)` records the
   holder and the head, unless a later head is recorded.

`ygg/offload-write!` and `ygg/offload-view` package the three steps. A fork
cut while the offload runs inherits the old head, which is the cut rule. A
run cancelled between 2 and 3 leaves a record the world does not name; its
anchor or scope discards it. The order numbers also settle concurrent
writers in one world: the head read later wins, in `write!` too.

### H. Engine changes

- **H1 (none, preferred).** D1–D6 need no engine change: heads ride in world
  state, and lazy minting happens at the first `system` call.
- **H2 (only if D5's counting is wanted).** A host-side derivation callback
  `(on-derive parent child)`, queued as a completion item. Not proposed now.

## Compatibility

- **dvergr.** `ygg/fork!`, merge, discard, recover and the journal are
  unchanged. Room, Run and Attempt forks are durable anchors. Particles
  inside them branch lazily, are journaled through the anchor's
  `:journal`, and are discarded with the Attempt or Run or explicitly. A
  pure Attempt still makes no branch. Files: sandbox writes through
  `workspace-write!` call `ygg/write!` on the particle world; a writing
  particle gets its own Geschichte workspace on its first write. Open:
  external binaries on the fallback allowlist need a physical directory,
  and nested worktree mounts.
- **F10 changes meaning.** "An unmanaged world resolves no store for
  writing" becomes "an unmanaged world becomes lazily managed on its first
  write, under its durable anchor". `view` of an unmanaged world reads at
  the inherited `:head`. Spec §9 "Managed store settlement" and the
  yggdrasil namespace doc need updating.

## Formal impact

`formal/src/spindel/layer2/settlement.clj` models one holder: register,
seal, world done, host done, ack, delete, hooks. A lazy record is a `register`
under the anchor that happens late, at the first write instead of at fork
time. The existing rule "a racing fork registers before the seal or fails
construction" already covers it. The anchor's deletion still waits for every
registered child's acknowledgement. New obligation: a first write in a world
whose anchor is sealed fails cleanly (`::fork-not-open`), and the write does
not land. No layer-1 change.

Status (2026-12-28): the obligation holds and is tested for a settled anchor
and for an ended `scope!` (`yggdrasil_lazy_test`); the layer-2 model is not
extended yet.

## Tests

- A Foerster particle per system kind (g-set, Datahike, Geschichte):
  - each writing particle sees its own writes;
  - siblings and the caller do not;
  - resampled copies inherit the head;
  - a pure particle makes no branch;
  - the caller is unchanged after inference;
  - every lazy branch is discarded at inference end, or adopted with
    `merge!`.
- The races of D1: a write versus a fork cut, and an offload stamp versus
  the next savepoint.
- Crash recovery: kill between mint and discard; `recover!` from the journal
  finds and discards the branch.
- Fork-cost benchmark with a Datahike arm: writing versus pure particles.

## Open questions

1. W1 ordering: settled. `swap-world!` is synchronous host ingress and
   returns the new state. In 2,000 runs of a task that stamped a value from
   an offload and read it after resuming, every read saw it (REPL,
   2026-12-18). Still to confirm against the spec's host-ingress rules (§5.0).
2. Adoption: is adopting a particle `merge!` of its lazy record into the
   anchor? Merging needs the record to be a direct child of the anchor,
   which D3 guarantees.
3. Should pure-reader worlds get a cheap `view` cache per head?
4. ClojureScript: the layer's resolution and settlement are JVM-only. Do
   lazy forks stay JVM-only too?

## Changes after review (2026-12-18)

- dvergr: `:before-cleanup` closes the anchor room's runtime, so lazy records
  must not inherit it; they inherit `:meta` (dvergr keys journal rows by it).
- dvergr: a merge, transfer or partition of the anchor discards its lazy
  children after its claim (reason `:parent-settled`) instead of refusing
  with `::open-children`, so engine forks anywhere in a Run do not block its
  merge.
- W2 (watching handles) is dropped: neither the Datahike nor the Geschichte
  adapter implements `Watchable`. Callers that write handles directly call
  `sync-heads!` (optionally for one system); measured at about 12 µs per call
  against about 2.3 ms per Datahike transaction (memory store).
