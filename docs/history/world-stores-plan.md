# World stores: plan of the restart

Status: plan, 2026-12-29, before any code. It replaces the settlement layer of
`org.replikativ.spindel.yggdrasil` and the unreleased redesign of it
(branch `feat/ygg-adapter`).

## 1. Why restart

A world is an immutable value; forking one copies a pointer. The layer put live
store connections beside it. Then the world and the connection both say which
version a store has, writes to stores pass by the world's queue, and merges
change a store that others are using. Every operation had to be made safe
against every other one: reservations, counts of users, publications,
handovers, recovery. Three reviews of the redesign found 15, 11 and 8 defects,
nearly all where two of these meet. More rounds would not end that.

What the restart has to do is to make those states impossible, not to handle
them.

## 2. The one idea

**A world holds versions, never connections. A store changes for a world, or for
its parent, only by one compare-and-set.**

World state:

    {sid {:store s, :version v}}

- `s` is the registered store: an opaque host object that can open versions.
  Forks share it. It has no notion of a "current" version.
- `v` is a *version*: an immutable value `{:id commit-id, :hold h}`. `h` is an
  opaque object standing for the private branch that `id` is on, nil when it is
  on the store's own branch.

Everything else follows from who may change that map, and how.

| Operation | What it does |
|---|---|
| fork (any engine fork, copy, savepoint) | nothing. The map is copied with the world state |
| read | opens `id` as an immutable snapshot, calls `f` with it |
| write | makes a new commit on a private branch, then CAS `v -> v'` in the world |
| land in a parent world | CAS in the parent's world state, all stores in one step |
| land in the store's own branch | CAS of that branch's head (fast-forward) |

If a CAS fails, nothing has happened, and the work is done again from the new
version. There is no state in between that anybody can see.

## 3. Contract of phase 1 (forking, reading, writing)

C1. **Isolation.** A world sees the versions it was forked with and its own
writes. Nothing else changes what it sees, until it asks for a newer version of
the store (`refresh!`).

C2. **A write happens in a world when the body goes on after it.** Before that
it has not happened, for the world and for forks of it. A write whose function
throws, is interrupted or is cancelled has not happened. What the store still
does later for it lands on a branch that no world refers to.

C3. **Forking costs no store access.** A world that does not write makes no
branch.

C4. **A version in use can be opened.** As long as a world, a savepoint or a
running read refers to a version, the layer does not remove the branch it is
on. Limits: garbage collection with a cutoff, and other processes (section 6).

C5. **Nothing stays behind.** When the scope that an inference runs in is over,
all branches made below it are removed. When removing fails, it is tried again,
and then reported. After a crash the branches are found by their names.

Not promised:

- `f` runs once. A write that lost its CAS, or was copied by a fork while it ran,
  runs again. `f` may touch only the store it is given.
- Uncommitted state. A store's version is a commit. What `f` leaves uncommitted
  (files in a Git worktree) refuses the write.
- Protection of a connection or snapshot that `f` hands out.
- Stores that cannot open an old commit (Datahike with `:commit-graph? false`).
  `register!` refuses them.
- ClojureScript, in phase 1.

## 4. Design of phase 1

**Read** (`view sid f`, a macro at a body's site): reads the entry, runs `f` in
an offload on the snapshot, returns what `f` returned. The offload's closure
holds the version, so C4 covers it.

**Write** (`write! sid f`, a macro at a body's site):

1. At the site, read the entry `{:store s :version v}` and the world's id.
2. In an offload: take a private branch whose head is `v.id` and that belongs to
   this world; else open a new one at `v.id`. Call `f` with a connection to it.
   The new head is `v'`.
3. The body goes on with `[result v']`, and in that same slice, in the world it
   goes on in, sets the entry to `v'` if it is still `v`. If it is not, a
   parallel task of the same world wrote meanwhile: go to 1, a bounded number of
   times, then `::contention`.

Step 3 uses `swap-world!` on the *current* world at resumption. A fork made
between the end of the offload and the resumption copies the activation, so it
records `v'` for itself, which is right: for it, too, the write happened. It
does not own the branch, so its next write opens one. A fork made while the
offload runs gets the engine's `::forked` and does the write again, on a branch
of its own.

**Who may append to a branch.** Only the world that opened it, and only while its
head is the version the world has. The branch object holds the world's id and
the head. A write takes the branch out with an atomic claim on that object and
gives it back with the new head; a write that fails never gives it back. So
two parallel writes use two branches, a failed one leaves its branch unused,
and a late commit of an interrupted transaction harms nobody. The claim never
waits.

**Lifetime.** `h` is one object per private branch. The branch may go when no
version refers to `h`: then no world, savepoint or read can reach it. Two ways to
learn that:

- the scope is over: all its worlds are complete. Deterministic, always done;
- before that, `h` became unreachable on the heap (`java.lang.ref.Cleaner`).
  Only an optimization for long inferences. It may come late, never early.

No counting, no registration of forks, no hook in the engine. The set of a
scope's branches is one atom that only grows by "opened" and shrinks by
"removed".

**Branch names** are `spindel-<session>-<uuid>`, written before the branch
exists: `leftovers store` lists them, `remove-leftovers!` removes those of a
session that the host says is over.

**Refresh.** `refresh! w sid` (host) sets the entry to the present head of the
store's own branch, by CAS. `register!` is the first refresh. The application's
own connection is its own business; the layer never sees it.

**What a store has to offer** (a small protocol, implemented over Yggdrasil):

    (head s)               id of the store's own branch
    (snapshot s id)        immutable value at id
    (open-branch! s name id) -> connection
    (head-of conn)         id, or throws when something is uncommitted
    (close! conn)
    (remove-branch! s name)  idempotent, also when it does not exist
    (branch-names s)

Public functions: `register!`, `refresh!`, `versions`, `view`, `write!`,
`scope!`, `leftovers`, `remove-leftovers!`. Eight.

## 5. Phase 2: landing (dvergr, simmis)

Not built before phase 1 is in Foerster. Written down so that phase 1 does not
rule it out.

1. **Prepare.** Fork the parent world: the *candidate*. Merge the child's changes
   into it with ordinary writes. Resolve conflicts, run tests, ask people: all
   ordinary work in a world, as long as it takes. No callback runs inside the
   layer; what dvergr does in `:precheck` and `:guard` happens here.
2. **Land.** For a parent that is itself a fork: one CAS in its world state that
   replaces all versions, if they are still those the candidate started from.
   Atomic over all stores. No store is touched.
3. For a root: each store's own branch is fast-forwarded from the expected head.
   That is atomic per store, not over several. Before the first one the
   intention `{sid [from to]}` is written to the host's journal. A repeated
   fast-forward does nothing. When a later store moved meanwhile, that store is
   prepared again; what landed stays landed, and is reported so.

"Did it land?" is: is `to` an ancestor of the head, or the head?

A store made in a fork is an entry in the map like any other, and lands with it.
Discarding is releasing the world. There is no settlement state.

**Convergent stores (CRDTs).** Their version is a value or a root id, and a lost
CAS is answered by a join, not by doing it again: `join(theirs, delta)`. So
they need no candidate and cost only the delta. It is the same primitive with
another answer to "somebody was faster". Saving a joined head needs a
conditional write in Yggdrasil, which it does not have today.

## 6. Garbage collection

What protects a commit, in this order:

1. A living branch protects its history. The store's own branch protects the
   versions from `register!` and `refresh!`, a private branch those written on it.
   For a collection without a cutoff nothing else is needed, in any process.
2. A collection **with a cutoff** (`remove-before`) keeps only branch heads of what
   is older. Versions in use that are no head need a pin: one per commit, not
   per fork. Phase 1: `versions-in-use` (weakly held) lets the host pin them
   before it collects in the same process; a cutoff younger than the oldest
   running scope is not allowed from another process. This is documented, and
   tested in one process.
3. **Datahike 0.9**: one leased root per process that names all commits it uses,
   instead of one root per commit; and an order between "a pin was published" and
   "its data was deleted", which `doc/gc.md` says is missing today. Both are
   Datahike's work and are not needed for phase 1.

No pin is taken at a fork, and none is needed when a branch is removed, since
it is removed only when nobody uses its commits.

## 7. Steps

Each step ends with a check that decides whether the next one starts.

- **S0. Prototype on real stores** (Datahike, Git, Geschichte; a script, thrown
  away). Fork by id, remove other branches, collect, reopen cold, read and write.
  Fast-forward against a moved head. Time to open a snapshot, open a branch,
  commit, remove; also with 1,000 branches, since Datahike keeps all branch names
  under one key. *Stop if* an id cannot be opened without a connection of another
  world, or if branches do not scale to what Foerster needs.
  First results with Datahike 0.8.2080 on a file store (3,000 entities, busy
  machine, so only the order of magnitude counts): opening a commit by id 0.4 ms,
  `branch!` 15 ms, a small transaction 37 ms, a pin 16 ms with 200 pins there.
  After its branch was removed and garbage collected, a pinned commit could be
  read cold and branched again. One without a pin was gone, and the query on it
  returned an *empty result, no error*: opening has to check that the commit is
  there. A fast-forward landed, did nothing when repeated, and was refused
  when the head had moved. Git, Geschichte and 1,000 branches are not tested yet.
- **S1. Oracle first.** Random programs of forks, copies, savepoints, parallel
  tasks, reads, writes, throws, interrupts, releases and collections against a
  model that is a plain map from world to value. The difficult fake store and
  the scheduler of `feat/ygg-adapter` are taken over; its formal model is not.
- **S2. The layer**, at most 400 lines, in `spindel.yggdrasil` (the old file is
  deleted, nothing is kept compatible). *Stop and think again if* it needs a
  lock, a wait, a count of users or a job queue.
- **S3. Errors put back.** Each rule of section 4 is broken once and must be found.
  Tests with the three real stores, on disk, with a cold reopen.
- **S4. Foerster**: two macros and `scope!`. Its store tests, then all suites.
- **S5. Codex reviews the layer** against section 3. Two findings of the same kind
  mean that the design changes, not the code.
- **S6. Land phase 1**, release, pin in Foerster, rerun what the paper needs.
- **S7. Phase 2** gets its own plan, after a prototype in which a landing is
  interrupted at each step and the parent moves during it.

## 8. What happens to the existing work

- `feat/ygg-adapter`, `feat/ygg-core`, `design/ygg-lazy-forks`: kept locally until
  phase 2 has landed, not developed further. Draft PR #527 is closed, and issues
  #522 to #526 with it, once phase 1 has a PR.
- dvergr and simmis stay on the released Spindel until phase 2. Spindel's main
  has no settlement between S6 and S7, so a dvergr release cannot take a new
  Spindel in that time. That is the price of the order.
- Yggdrasil's named overlays are used for branch names and removal. Its
  `merge-outcome` and the recovery of half-made merges are probably not needed
  any more; whether that branch is cut down is decided after S0.
