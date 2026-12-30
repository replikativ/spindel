# Engine memory: storage and ownership representation

Status: describes the implemented storage and ownership representation of
the world runtime in
[`impl.engine`](../src/org/replikativ/spindel/impl/engine.cljc),
[`impl.rows`](../src/org/replikativ/spindel/impl/rows.cljc),
[`impl.lifetime`](../src/org/replikativ/spindel/impl/lifetime.cljc),
[`impl.host`](../src/org/replikativ/spindel/impl/host.cljc) and
[`diagnostics`](../src/org/replikativ/spindel/diagnostics.cljc).
[engine-spec.md](engine-spec.md) is normative: §2 (state), §3 (retention),
§5.1 (transitions), §8.1 (forks, including the MVCC representation) and §10
(implementation design). This file is non-normative. Where it and the spec
disagree, the spec decides and the difference is a defect in one of them.

This file replaces an earlier design candidate that
used the transition and law numbering of `engine-formalism.md` Part 4. Its
material was audited against the code. Sections of the old file and what
happened to them:

- *Goal and unit of publication*: rewritten as §1. The private ancestry
  owner frames of the native backend were dropped (superseded: that backend
  no longer exists).
- *Engine flow and visibility*: dropped (superseded). The `StoreHead`/CAS
  flow, bodies running outside the gate, and parked-bundle sharing for
  following forks do not describe the implementation; §1 gives the current
  flow.
- *Physical layout*: dropped (superseded: `WorldHandle`/`StoreHead`/
  `WorldVersion` and hash-map tables were not built). §2 describes the
  implemented row layout.
- *Builder, freeze and publication*: dropped (superseded: there is no
  immutable store head and no CAS publication).
- *Exclusive mutable execution path*: in-place editing under a gate and
  owner tokens retained, rewritten as §1 and §3. Dropped: one store gate
  covering all worlds (superseded: one gate per world), node reference counts
  and the `persistent-sorted-set` comparison (not implemented).
- *Forks and reads*: copy-on-first-write and fork-time pinning retained,
  rewritten as §3 and §4. Dropped: transient-map tables, the cell journal,
  `owned-store/pin-world` and the diagnostic `snapshot` (superseded), and
  following-fork read-through (not implemented: `fork!` creates frozen
  forks only).
- *Observable transitions*: dropped (moved to the spec; the old table uses
  the Part 4 numbering, which differs from engine-spec.md §5.1).
- *Refinement and performance gates*: dropped (the L/TL laws belong to the
  old numbering; the REPL probe figures are historical; verification and
  evidence are in engine-spec.md §10–§11).
- *Implementation sequence*: dropped (a completed migration plan).
- *Public state boundary*: dropped (superseded: `PState`, `PRuntimeCells`,
  RuntimeAtom, transforms outside the gate with revalidation, following-
  lineage cell shadowing, reaping receipts and the family dirty-ID queue).
  §6 describes world state and atoms as implemented. The Node `--expose-gc`
  DOM regression note: unverified, dropped.
- *Planned restricted cleanup operations (Z#66)*: moved to the spec (§2
  finalizer state, §3.2 storage, §5.1 T23–T26, §7 B8, §8.1 inherited cleanup
  waits) and implemented. §8 records only its storage representation.
- *Existing native protected-finalization profile*: dropped (superseded:
  cleanup tickets, `:cps-exit?`, protected thunks and the native Deferred,
  Mailbox and timer adapters belonged to the removed owned runtime).
- *Explicit native world release*: dropped (superseded:
  `context/release-context!`). Release is T21; §7 describes the metadata
  close that follows it.
- *Native execution owners*: dropped (superseded: `engine.lifetime/open-scope!`
  and `PExecutionScopes`).
- *Native world custody and composed release*: dropped (superseded:
  `PWorldCustody` affine capabilities). Ownership transfer of forks exists as
  `sp/transfer!`; it was not audited here.
- *Replacement acceptance*: dropped (the replacement is the only runtime;
  acceptance gates are in engine-spec.md §0 and §11).
- Unverified, dropped: dropping unprocessed notifications given committed
  staleness evidence; direct execution of statically non-parking bodies.

---

## 1. The gate and the unit of commit

Each world is one row (§2) with its own gate in `W-LOCK`: a
`ReentrantLock` on the JVM, a one-element flag array on CLJS. There is no
gate shared by several worlds.

**Entry (H1, H2).** A host operation enters through `host!` (or `internal!`
for resource completions, which are accepted after release). A thread that
already holds the world's gate runs the operation at once. Otherwise, when
the world allows inline turns, its ingress queue is empty and `try-lock!`
succeeds, the caller runs the item and then a bounded turn on its own
thread. In every other case the item is added to the world's MPSC ingress
queue (`W-INGRESS`: a `ConcurrentLinkedQueue`, a JS array) and the world's
drainer is scheduled on `W-EXEC` (by default a virtual-thread-per-task
executor on the JVM). A turn (`run-turn!`) ends after `W-BUDGET` units
(default 4096) or once the time slice `W-SLICE` has passed (none by default
on the JVM, 5 ms on CLJS). After releasing the gate, `handoff!` schedules the
drainer again if work remains, so queued work is never stranded.

**What runs under the gate.** Row edits are made in place. Body slices, host
items, host callbacks (`W-CALLBACKS`, delivered between items as units of
the turn, H3) and source/atom watch callbacks all run on the thread that
holds the gate. Only actions queued in `W-AFTER` run after it is released:
handoffs of child worlds, completion and close observers, owner
acknowledgements and cleanup-adapter registration (§8). When the releasing
thread is still inside another world's gate, these actions move to that
world's `W-AFTER`, so no thread processes two worlds at once.

**Commit.** A transition ends with `commit!`: Rule R (`rule-r!`), then, in
verify mode only, an entry in the commit log `W-LOG` and the commit observer.
`refuse!` changes no row; it only appends a refused entry to the verify log.
There is no undo journal in `core`. engine-spec.md §5.1 requires a refused
transition to change nothing, so each refusal has to be decided before its
transition's first write.

**Cross-world calls (B7).** A thread processing one world never waits for
another. `host-call!` from inside a different world's gate is refused;
`send-world!` enqueues the item and hands the target off after the current
gate is left.

**Metadata work.** Atom sweeps (§6), MVCC pruning (§4) and the T19 of a
collected signal's or cell's generation (§5) run on a dedicated metadata executor (`hs/metadata-later!`: one daemon
thread named `spindel-metadata` on the JVM, `setTimeout` on CLJS). They take
the gate only with `try-lock!`, reschedule themselves when it is busy, never
drain engine work, and hand off after releasing the gate.

## 2. Row representation

Rows are object arrays with named field indices, defined in `impl.rows`.
Every row starts with `TYPE` and `ID`. Row types are `T-WORLD`, `T-SCOPE`,
`T-COMP`, `T-TASK`, `T-RUN`, `T-SOURCE`, `T-EDGE`, `T-ACT` and `T-RES`.
Field prefixes: `W-` world, `S-` scope, `C-` computation, `K-` task, `X-`
source, `Z-` resource, `R-` run, `E-` edge, `A-` activation. Debtor rows
(computations, tasks, sources and resources) share fields 2–11 (`WORLD`
through `HREF`), so edge code does not depend on the debtor's kind.

`new-row` appends three slots after the fields:

1. the ID of the world that created the row (`creator`), used for handle
   lineage (§5). A fork's copy holds its *origin* there instead, the
   creator's own row it was copied from (`rw/origin`; `rw/creator` reads the
   ID through it);
2. the row's saved MVCC versions (`versions`, §3);
3. the owner epoch (`stamp`, always the last slot).

The world row is made with neither creator nor epoch; `sp/world?`
recognizes it by its length (`W-SIZE` + 3) and type.

Mutable containers inside rows are host collections from `impl.host`:
`ArrayList`/JS arrays for lists, insertion-ordered `LinkedHashMap`/JS `Map`
for ordered sets, `ArrayDeque`/JS arrays for mailbox queues. Accessors are
macros: `g`, `gl` (long field), `s!` (write) and `gm` (fetch a container
for mutation).

**No global row table.** In production a row is reachable only through
other rows, world queues, `W-PINS`, `W-ROOTS` and handles. The ID-to-row
registry `W-REG` exists only in worlds created with `:verify?` or
`:verify-rows?`. IDs come from the family counter `W-NEXT` (an `AtomicLong`
on the JVM), which a world shares with all its forks.

**Retention fields.** `REFS` counts retention reasons (out-edges, basis
memberships, pins); `HOT` counts demand; `HANDLES` counts logical handle
allowances. A row whose `REFS` drops to 0 is pushed onto `W-RQ`, and
`rule-r!` processes that queue at the end of every transition and drain
step. Pins are kept in `W-PINS` as row ID to `[row count]`; observe edges
and host waits are kept in `W-ROOTS`.

**Physical controllers.** A resource's host controller (offload wrapper,
`ScheduledFuture`) is stored on its row in `Z-CTL`, with the ID of the world
that set it in `Z-ORIGIN`. A copy of the row in any other world drops
`Z-CTL` (F1).

**Write checks.** With `-Dspindel.check-writes=true` (test builds, JVM),
`s!` and `gm` expand to a check that the world being processed owns the
row's epoch. A violation throws `::invalid :invariant` with the row (`:row-type`, `:row`, `:field`).
World rows are not checked. The flag is read at macro expansion, so
production code contains no check.

## 3. Ownership epochs and copy-on-write forks

An `Epoch` names a world and an ordinal. Each world holds its current epoch
in `W-EPOCH`; every row it creates or copies is stamped with that epoch
object. The `rv` macro resolves a row reference for the processing world:
if the row's stamp is identical to the world's current epoch, the row is
the world's own and is edited in place. Otherwise `resolve-row` runs. When
`rv` reads a reference from a field of an owned row, or from an element of
a list, it writes the resolved row back, so later reads take the fast path.

**Fork (D3, `fork-world*`).** A fork does not walk the parent's rows. The
parent:

- clones its world row and allocates the child's ID;
- registers a token for its current ordinal `o` (§4) and marks its own
  token shared;
- replaces its epoch with a new `Epoch` at ordinal `o + 1`. From then on
  none of its existing rows matches its epoch by identity, so its first
  write to each such row goes through `resolve-row`.

The child gets the lineage entry
`[parent-id cut ordinal token copy-map]`, consed onto the parent's
lineage (nearest first). `cut` is the child's ID: parent rows with smaller
IDs are inherited. `copy-map` is the parent's `W-FWD` at the fork (a
persistent map, so this is a constant-time snapshot). The child
gets fresh administration: its own lock, ingress, callback list, watch
index, lifecycle and close fields, and an empty `W-FWD`. It gets copies of
the queues `W-READY`, `W-RESUME`, `W-START`, `W-CLEANUP` and `W-RQ`, of
`W-PINS` and `W-ROOTS`, and of the outstanding-resource set. The fork's cost
is therefore independent of the number of rows, but proportional to the
sizes of those queues and maps. In verify mode the child's registry is a
copy with an image of every row, which is proportional to the row count.

**Owner side (`preserve!`).** When the owner resolves one of its own rows
stamped with an older epoch, it looks for the newest live fork token whose
ordinal lies between the row's stamp ordinal and its current ordinal minus
one. If one exists, the row's current state is saved as a version
`[k m image]` (the state seen by forks with ordinals `k..m`) and the row is
listed on that token's cell. Versions no live token covers are pruned at the
same time. The row is then restamped and edited in place. If no live fork
can read the row, nothing is saved.

**Fork side.** The child resolves an inherited reference as follows:

1. its own copy, from `W-FWD`, if it has one;
2. otherwise `view`: walk the lineage nearest first. If the ancestor's copy
   map at the fork has a copy of the row, use that copy's state at the fork
   ordinal. If the row is owned by that ancestor, use the row's state at the
   fork ordinal. If no entry applies, the reference fails lineage
   (`::invalid :lineage`);
3. `version-of` returns a clone of the live row if its stamp ordinal is not
   newer than the fork ordinal, else the saved version covering that
   ordinal. It never returns the live row (F1). A missing version throws
   (`MVCC: no version for a live fork`).

`own-copy!` then stamps the copy with the child's epoch, points its creator
slot at its origin (the creator's own row; a live copy keeps its origin row,
not its world, alive: held, never read, and no row reaches a world), gives it its own
mutable containers (`copy-containers!`), clears the handle slot `HREF`,
drops a foreign `Z-CTL`, records the copy in `W-FWD` and, for a mergeable
fork, records the source's fork-time basis in `W-MBASE`. `peek-row` gives a
read-only view of the same resolution without making a copy.

The owner and a reading fork synchronize per row: `locking-row` (a JVM
monitor on the row, a no-op on CLJS) covers saving a version and cloning a
row. The cost of a fork's first access to an inherited row is the lineage
walk plus one clone. A fork's copy map is bounded by the inherited rows it
has touched.

**Instances (S3, `instance-world*`).** A savepoint basis is never run, so
instantiating it changes neither the basis's ordinal nor its tokens. The
instance reads through the basis's lineage, and the basis's token is marked
shared.

## 4. Token lifetime and version pruning

A `Token` holds an ordinal and a cell `[ordinal state rows owner]`. `state`
is `:live`, `:shared` or `:dead`; `rows` lists the owner's rows whose saved
versions this fork reads; `owner` is the owner world, held weakly. The
owner lists the cells of its forks in `W-TOKENS`, in ascending ordinal
order. The token itself is held strongly by the child's lineage, and so by
the lineages of the child's descendants.

A token ends in one of two ways:

- **Collection.** The token's collection action holds its cell weakly;
  when the token is collected it marks the cell `:dead`.
- **Finish.** `maybe-finish-token!` ends the token when the forked world is
  released, its metadata is closed (§7), no finalizer waits, no work is
  pending and all runs have retired (or E4 discarded them), unless the token
  was shared. Cancellation disarms a resource before its last acknowledgement
  can run retirement against the fork's copy map.
  `share-token!` (deriving a fork or an instance from the world) is sticky.

**Finish relinquishes (fork = snapshot, SF2).** When the token finishes,
the world also clears `W-FWD` (its copies of inherited rows), its merge
bases and the inherited images of its registry, and strips `W-LINEAGE` to
`[ancestor cut]` pairs (lineage checks still answer; no copy map or token
stays referenced), and sets `W-FINISHED`. A descendant's captured maps and a
basis's claims are theirs. An unborn instance (E4) also drops the run queues,
roots, pins and dormant resources it copied and never ran. Until it finishes
a world keeps every inherited row it wrote or bookkept: reads never copy
(`peek-row`, `row-view-of`); only a mutation does (`rv`).

`rows` is an identity set, and a cell is responsible for at most one version
of each row it lists: the version whose range `[k m]` holds the cell's
ordinal, while the cell is the newest one in that range that has not been
pruned. A row's version ranges are disjoint, so each saved version is listed
on exactly one cell and the index holds at most one entry per version.

When a cell dies, its owner prunes the rows listed on it (`prune-cell!`) as a
metadata job under the owner's gate (`prune-later!`). For each row, only the
version this cell was responsible for changes hands: the owner picks, once
and under its gate, the newest other cell in the version's range that is not
pruned yet (live, or ended with its prune still queued), keeps the version
and lists the row on exactly that cell; without one the version goes. The
row's other versions stay listed on their own cells; versions no live fork
reads are dropped. A pruned cell leaves `W-TOKENS`; an ended cell whose prune
is queued stays until then, so it can still be chosen. `preserve!` also
prunes a row's versions whenever it saves a new one. The diagnostics census
reports the index as `:token-index` (`{:cells :listed :versions}`) in every
world; `:listed` exceeds `:versions` at most by stale entries of ended cells
whose prune is still queued (a version they listed can already be gone).
Together with the version pruning, this bounds the index by the versions live
forks can read plus the entries of cells whose prune is queued, as F5 requires
(2026-12-03; before, a dying cell relisted every surviving version of each
row, so overlapping snapshots doubled the registrations at each release).

## 5. Handles and handle lineage

A `Handle` holds its world's anchor (`W-ANCHOR`, `[world family]`, one per
world, shared by all its handles) and a four-slot cell: the row (always the
creator's own row, so an alias never keeps a fork's copy past its finish),
the source capsule (§7, watch callbacks only), handle metadata, and the
alias's *slot*. A released world's completion clears the anchor's world
(joins are accepted until then): every host operation through a handle of a
released world fails with `::released` (`on-joined` on a completed one calls
back at once), and a handle kept by a row, a body or a snapshot no longer
reaches the world.

**Generations (fork = snapshot, 2026-12-03).** An own row's allowance in
its creating world is a sequence of generations (`[row world created
released state carrier]`; state live, ended, applied). `HREF` holds the
current one. Its *carrier* is held strongly only by the slots of the
aliases that joined it, and its collection action holds the generation,
never the carrier, so neither a `Ref`, a copy's origin pointer, the capsule
nor a watch owner keeps it alive. In production a computation's, task's,
deferred's or mailbox's generation is its own carrier, with no collection
action (G1): only the explicit release of every alias that joined it ends
it. Transitions take the generation's monitor:

- *join* (`in-world`, `resolve-ref`, readoption, a delivered position)
  needs a live state and a reachable carrier, and counts `created`;
- *spend* (`release!`) counts `released`; reaching `created` ends it;
- the carrier's *collection* ends it;
- *apply* (T19, `handles -= 1`, Rule R, `[:handle-drop]`) runs once,
  under the creating world's gate: an explicit release in its own item
  (through that world's ingress, never charged to another world's slice),
  a collection as a metadata job (signals, cells) or a host item (registry
  modes). A late job finds the generation applied.

Before a new generation starts (`[:handle-new]`), the gate applies the
predecessor if it ended or its carrier was collected, so `handles` is 0 or
1. An alias that found no live generation is *unbound*: its first
operation, under the gate, joins one or starts one iff the row has an
engine reason and is not removed, else fails `::released` (A4: a `Ref` is
not an allowance). An alias of an inherited row has no slot: a derived
world never counts, takes over or drops an inherited row's count, which is
frozen at the cut. `release!` sets the slot to released: every later
operation through that object fails `::released` in every world (`row-of`,
`row-view-of`, `admit-kind!`, `in-world`, `world-ref`, the watch APIs),
including an item admitted before and processed after it.

**Stream positions.** A stream's tail and a realized link's next pointer
are engine aliases, never returned: `position` and every delivery of a link
value give a fresh public alias, so releasing a position invalidates only
that object, and append, close and traversal go on.

**Removed rows.** `unregister!` marks a debtor row it removes (`REMOVED`,
in every mode, not only with the registry). `row-of` and `row-view-of`
refuse a marked row to a handle with `::released`, so a body that still
holds another alias of a row whose last generation T19 ended never
relinks a row Rule R removed. A fork never marks an inherited row before its
T21; an inherited view can carry an ancestor's pre-cut removal. A released world keeps T21's rules for the handles it revoked:
an item admitted before T21 is refused in its item, and a finalizer's
effects reach nobody (Z#40, Z#68). A live row reached through
a released handle is unaffected.

**Lineage check.** A world may reach a row only if it created the row, or
if an ancestor created it below the cut of the fork that leads to the world
(`inherited-id?`, using the row's creator slot and `W-LINEAGE`). Within a
world, a resolved row is inherited iff its creator is another world
(`inherited-row?`, one slot read and a compare).

**No world in a row.** A held snapshot never keeps a released world alive:
release is how a world is freed. Rows are shared along a family
(copy-on-write, basis pointers, a basis's copied lists and root maps), so a
fork or a basis, a savepoint publication held as an anchor among them,
reaches its parent's rows. No engine- or layer-placed reference to a world
lives in a row, and those the host places there end at release:

- a handle reaches its world only through the world's anchor, which the
  released world's completion clears; a handle cached in a row (`HREF`) or captured by a body (its
  closure, its inputs, a continuation) then reaches nothing;
- a host edge's callback (an observe, a host await) lives in its world's
  `W-HOST-CBS`, keyed by edge id and never inherited (Z#45); the edge row
  holds only a marker;
- a run's binding frame captured from host code drops `*world*` (inside a
  body, `current-world` is the slice's world; on ClojureScript `*world*` was
  never conveyed);
- a resource's controller is cleared at its acknowledgement and dropped from
  saved versions; a savepoint's holds the publication's cell weakly.

One engine edge is bounded rather than cut: a fork (a basis among them)
inherits the resources armed at its cut as dormant, holding the parent's own
resource rows, whose controllers (an op's, a timer's, an offload's or an
external operation's) close over the parent world. The edge ends when the
parent acknowledges the resource (T15 clears its controller), and the
parent's release cancels whatever is still armed.

The exceptions: a world dropped without being released, whose anchor still
names it, so a snapshot holding one of its handles keeps it; and a released
world whose cleanup never finishes (a finalizer waiting forever), which
stays reachable through its anchor: alive because its cleanup has not
finished. Other host
data stored in a world (its state, a value a computation returned) is the
host's: it is part of every snapshot of the world, and whatever it
references lives as long as any of them.

## 6. World state and atoms

**World state (`W-STATE`).** One persistent map per world.
`swap-world!`, `reset-world!`, `assoc-in-world!` and `update-in-world!` run
the update function inside the world's gate (via `host-call!`) and commit.
A fork shares the map by value: the cloned world row points to the same
immutable map, and a host fork may replace it through `:init-state`
(F7). A `Handle` stored in world state is refused (`::invalid
:world-state`); store a `world-ref` instead.

**Atoms (`W-ATOMS`).** A persistent map from atom ID to
`[weak-wrapper value]`. The `RAtom` wrapper names an ID and a family, not a
world: each operation acts on the current world of the same family, inside
its gate, and fails with `::invalid :missing-state` if that world has no
entry. The update function runs under the gate. When the value changes,
watches are called synchronously under the gate, with no run active (they
have no body or finalizer capability). Forks share the map by value.

**Sweeps.** Each wrapper registers a collection action that increments the
family's generation and requests an atom sweep in every registered world of
the family (`atom-collected!`). `atom-maintenance!` removes entries whose
weak wrapper is gone and records the generation in `W-SWEEP-GEN`. A newly
registered world compares its copied generation after it is published and
requests a sweep if the generation is stale.

## 7. Detached lifetime metadata (`impl.lifetime`)

This namespace holds weak lifetime metadata. None of its operations enters
a world or calls user code. Two locks are used, neither of them a world
gate: a global monitor for the weak registries and capsule memberships, and
each family's ownership lock for ownership paths and cleanup joins.

- **Family.** `worlds` (world ID to weak world), `generation` (atom sweeps),
  `joins` (cleanup joins, indexed by target and by waiting world and run),
  `ownership-lock`. A world and all its forks share one family
  (`W-FAMILY`).
- **Registration.** `register-world!` installs the world's single
  collection action, then inserts the weak entry (which publishes the world
  to family maintenance), then compares the sweep generation. A throw before
  the insertion propagates and the world stays unpublished. The collection
  action clears the world's watch index, removes its registry entry and its
  joins, and, for a fork or instance, acknowledges its owner (the kid
  collector). It holds only IDs
  and weak references, never the world.
- **Capsules.** A world's watch index (`W-WATCHES`) maps a source or atom ID
  to a weak capsule holding watch callbacks. Handle aliases of one source
  share its canonical capsule (`source-token!`), attached to the handle cell
  before the weak entry is published. A capsule carries no allowance and has
  no T19 action (a generation's carrier does, §5). An `Owner` (an atom wrapper, or a
  handle acting on a foreign world) holds capsules strongly per world;
  capsule membership is weak. A collected capsule removes its index entry.
  The watch index is never inherited: a fork starts with an empty one.
- **Metadata close.** When a released world's root scope has no tasks and
  no children left, `finish-metadata!` sets `W-META-CLOSED`, empties
  `W-ATOMS`, clears the watch index (detaching its capsules from every
  surviving owner and dropping their callbacks) and removes the world from
  the family registry. Token finish (§4) can follow.

**Census.** `diagnostics/census` reads, under the receiver's gate, the
family registry size, the receiver's unretired runs, pins and watch-index
entries, the receiver's copies (`:copies`), merge bases, the versions it
saved for its live forks (`:saved-versions`) and its lineage depth, and, in
worlds with the verification registry, own handle generations, row counts
by kind and the inherited rows among them (`:inherited-rows-by-kind`). It returns an immutable map of keywords, numbers,
booleans and nil. It is refused while the calling thread processes another
world (B7).

## 8. Fork ownership and cleanup storage

**Fork markers (F2).** A child world is held by an owner scope through a
holder `[strong-child weak-child released-flag]` in the owner's `W-OWNED`
table (scope ID to holder list; dead holders are pruned when the list
doubles). A child of the `(fork)` effect is held strongly and counted per
scope in `W-OWNED-N`; host forks and activated instances are held weakly.
Owner obligations are counted in `W-KIDS`; each child carries its
acknowledgement token in `W-KID-TOKEN`, which the child's completion or
collection finishes exactly once. Closing the owner scope releases its
children through their own ingress, after the owner's gate (`W-AFTER`). The
close monitor is the intrinsic monitor of the world's gate object; when a
cut also needs the ownership graph, the family ownership lock is taken
first.

**Lexical cleanup (Z#66).** The normative rules are engine-spec.md §2, §3.2,
§5.1 (T13, T14, T23–T26), §7 (B8) and §8.1. They are stored as follows:

- `R-FINS` holds one immutable map per run: the region `:generation`
  counter, the open `:regions`, the active boundary `:pending`
  (`[region outcome k ek]`) and at most one `:wait`
  (`[origin region sequence target k ek operation joining?]`). `R-INFIN`
  counts executing finally clauses.
- `W-WAITING-FINALIZERS` maps run ID to run for every run with a waiter.
  It is a persistent map, so a fork captures it by reference:
  `W-INHERITED-WAITS` is set to its `seq`, and the child's drain resumes
  each inherited waiter once through its error continuation with
  `::forked` (`drain-inherited-wait!`, taken before any other internal work
  in `drain-step!`). An unborn instance released before
  activation clears both fields and runs no finalizer.
- A `CleanupOperation` records its origin as the origin world's gate object.
  `await-finalization` in any other world, a fork included, fails with
  `::forked` before adapter registration. The waiter is installed under the
  gate; the adapter is registered from `W-AFTER`; completion is enqueued as
  an ingress item and validated against origin, region and sequence. The
  first terminal claim wins (`register-cleanup!`). Once settled, the
  operation's state holds only `{:outcome result}`.
- World close state is `W-CLOSE` (`{:path :cut :result}`; the `:result`
  atom holds the target and current subscribers until it is replaced by
  `{:outcome report}`). Cancellation cleanup failures after the close
  request are collected in `W-CLOSE-FAILURES`, a sorted map from run ID to
  `[region release error]` entries in the order the finalizers exited;
  earlier ones are logged after the gate as `:world/cancellation-cleanup-failure`.
  Pending child acknowledgements during a close are kept strongly in
  `W-CLOSING-KIDS`. Cleanup joins are indexed in the family's `joins`.
