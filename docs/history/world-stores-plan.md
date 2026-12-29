# World stores: plan of the restart

Status: third draft, 2026-12-29, after two reviews. No code yet.
It replaces the settlement layer of `org.replikativ.spindel.yggdrasil` and the
unreleased redesign of it (branch `feat/ygg-adapter`).

## 1. Why restart

A world is an immutable value; forking one copies a pointer. The layer put live
store connections beside it. Then the world and the connection both say which
version a store has, writes to stores pass by the world's queue, and merges
change a store that others are using. Every operation had to be made safe
against every other one. Three reviews of the redesign found 15, 11 and 8
defects, nearly all where two operations meet. The restart has to make those
states impossible, not handle them.

## 2. The one idea

**A world holds versions, never connections. It gets another version only by one
compare-and-set, in the slice in which the body goes on.**

World state: `{sid entry}`, with `entry = {:store s :version v :lifetime l}`.

- `s`: an opaque descriptor of the registered store, with an id of the
  registration. It opens versions. It has no "current" version.
- `v`: a portable value that names one exact durable state of the store. For
  Datahike a commit id, for Git a commit, for Geschichte the physical checkpoint
  of the workspace (not its logical commit, which another workspace cannot
  resolve). It protects nothing by itself.
- `l`: the lifetime (section 4) that new branches belong to, nil in a root. A world
  gets one once, at its birth. Replacing one by another is refused, since the
  versions the world has may be on branches of the first.

Forks, copies and savepoints copy the map with the world state. The layer does
nothing then.

A failed attempt changes no world's version. It may leave a branch in the
store, which nobody refers to and the lifetime removes.

## 3. Contract of phase 1: fork, read, write

C1. **Isolation.** A world sees the versions it was forked with and its own
writes, until the host calls `refresh!`.

C2. **A write happens in a world when its task goes on after it.** Before that it
has not happened, for the world and for forks of it. A write whose function
throws, or that is cancelled, has not happened.

C3. **Forking costs no store access**, and a world that does not write makes no
branch.

C4. **Inside its lifetime, a version can be opened.** What starts after `close!` is
refused with `::closed`. What had finished before may still arrive in a world
afterwards: it is right, and the next operation is refused.

C5. **`close!` removes every branch of the lifetime.** It returns at once, with
something the host can wait for that says "done" or names what is left. Called
again, it gives the same, or tries what is left once more. After a crash the
branches are found by name.

What the host has to see to:

- Writes are for tasks. A `spin` that runs again writes again.
- `f` may run several times. It touches only the store it is given, waits for all
  it begins, and returns plain data. It commits what it changes: a Git
  worktree with uncommitted files refuses the write.
- Whatever is made inside a lifetime (worlds, savepoints, copies) is not used
  after `close!`. If it is, C4 says what happens.
- From `register!` on, the store's own branch only grows: no reset, no forced move.
  And it is collected **without a cutoff**, also between two inferences, since the
  root goes on using the version it has. Whoever wants either registers anew
  afterwards. On Geschichte a cutoff is never allowed.
- Datahike is collected in the process that writes. `git gc` does not run while a
  lifetime is open.

A root can register, refresh and read. It cannot write: its application does that
with its own connection, then calls `refresh!`. A root's read enters a lifetime
that `register!` makes for it.

Refused by `register!`: a store that cannot open an old commit (Datahike with
`:commit-graph? false`, indexes that are being built, imported Git history that
Geschichte has not loaded yet), a Git repository without a commit, and a second
store of the same name. JVM only.

## 4. Design of phase 1

**One private branch per write attempt.** It is opened at the version the world
has, written once, and closed. It is never written again, so there is nothing
to own, claim or give back. A failed, a late and a successful write differ only
in whether a world has the version.

**Lifetime.** A host object with one atom:
`{:phase :open|:closed|:removing|:done, :running n, :left {name state}, :result promise}`.
One per inference, shared by everything below it; there is no nesting. The host
makes it before it asks for the fork, and it is put into the world state when
the fork is born (`:init-state`), before any inherited work can run.

- A physical operation, a read too, runs on a thread of the layer, not on the
  engine's offload thread, which a cancellation interrupts. On that thread it
  enters (`running + 1`, refused when closed) and in a `finally` leaves. So an
  operation that was never started is not counted. A cancelled task stops
  waiting; the operation goes on to its end and its result is dropped.
- A branch's name is noted before the store is asked to make it. Names contain a
  random session and attempt id. One that turns out to be taken by somebody
  else is taken off the list, not removed.
- "Closed and nobody running" is turned into `:removing` by one swap, so exactly one
  thread removes, outside of any gate. When it is through, `:result` is delivered:
  `:done`, or what is left and why. The next `close!` then makes a new attempt
  with a new promise for just that.
- `close!` never waits, so it can be called from inside. Only the host waits for the
  result.
- An operation is over when the store says so, not when a call returns. If it
  cannot be learned whether a connection is closed, its branch stays on the list
  and is reported.

**Read** `(view sid f)`: take the entry at the site; in an offload enter, open the
version, check that it is really there, call `f`, leave. It reads the version
from when it was called, also if a parallel task writes meanwhile. A copy of the
world that has to start it again reads what that world has then.

**Write** `(write! sid f)`: take the entry `e` at the site. In an offload: enter, note
the name, open the branch at `e`'s version, call `f` with its connection, check
that the connection is still on that branch and that nothing is uncommitted,
take the version, close, leave. When the task goes on, in the world it goes on in:
if the entry is still `e`, set the new version, else do all of it again, at most
a fixed number of times, then `::contention`.

**Forks in between.** The engine injects `::forked` when a fork inherits a running
offload. Both macros then start again with the entry of the world they are in.
What `f` throws comes back as data, so it cannot be mistaken for that. A fork made
when the result has already arrived sets the version for itself. The world is
looked up again when the task goes on, never taken from before.

**Refresh**: read the head, then set the entry if it is still the one from before,
else read again. Only for roots, so there is no private write to lose. If the
caller is interrupted, it may have happened.

**The store protocol**: `head`, `with-snapshot` (version, f), `write-branch!` (name,
version, f; returns the result and the new version, with everything closed),
`remove-branch!` (idempotent), `branch-names`. No function returns a connection.

**Public**: `register!`, `refresh!`, `versions`, `lifetime`, `close!`, `view`,
`write!`, `leftovers`, `remove-leftovers!`.

**Dropped from the first draft**: reuse of branches, removing them early when the
heap forgets them, a list of the versions in use, pins. They were the parts
the review broke. Cost: a write also opens a branch (about 20 ms with Datahike,
beside 40 to 60 ms for the transaction itself), and an inference keeps the
branches of all its writes until its end. S0 measures whether Foerster can
live with that. Only if not, reuse gets a design of its own.

## 5. Garbage collection

In phase 1 nothing is ever unprotected while it is used, so no pin is needed: a
version is on the store's own branch, or on a private branch that stays until
the lifetime is over, and a new branch is opened only from such a version.
That argument needs what section 3 asks of the host: no cutoff, and a branch that
only grows, for as long as the store is registered.

For later, in this order:

1. **Retained versions**: a version that has to outlive its lifetime (dvergr's
   reviews, simmis' history) needs an owner in the store until it is given up. In
   Datahike that is a `:ref` root, which keeps the ancestry too; a `:pin` does not.
2. **Datahike 0.9**: publication of a root ordered against deletion. Today a pin, or
   a branch opened from an old commit, can succeed while a running collection
   deletes its data (`doc/gc-memory-model.md`). Until then the two must not
   overlap.
3. **Datahike 0.9**: one leased root per process naming all versions it uses.
   Then a cutoff is possible while lifetimes are open, from other processes too.

## 6. Phase 2: landing (dvergr, simmis)

It gets its own plan. What is known, so that phase 1 does not rule it out:

- **Candidate.** Merge into a private world forked from the parent, resolve and
  test there. Then freeze an immutable plan: the parent's entries it started
  from, the child's original basis, the chosen stores and their new versions.
  Work that the candidate inherited must not go on running in it.
- **Into a fork**: one swap of the entries in the parent's world, all stores at once.
- **Into a root**: per store "move the head from exactly this version to that one".
  Datahike's `fast-forward!` checks only ancestry, so a head that moved along the
  way would be accepted: it needs an expected head. Git moves files apart from
  the ref. Geschichte has `:expected-checkpoint`.
- **Several stores in a root** land one after the other, in the host's order, with its
  guard before each. A store that changed is prepared *and approved* again.
  The journal keeps what landed, what did not, and what is unknown. Ancestry is
  evidence that a commit landed, not that a grant or a hook was done.
- **Retention** apart from execution: a review outlives its worlds.
- **Uncommitted work** is part of dvergr's and simmis' normal flow. A version names an
  exact workspace state, so Geschichte can have it already. Git needs more.
- **Identity**: hosts compare stores by registration, not by connection object.
- **CRDTs** answer a lost compare-and-set with a join instead of a repetition.

## 7. Steps

**S0. Prototype on the real stores**, thrown away afterwards. With the versions that
Foerster will be released with.

- The five protocol functions for Datahike, Geschichte and Git, each through a full
  life: open, write, close, open from the result, remove the branches, collect,
  reopen cold, read old data (index queries, files, blobs).
- The same with the branches **still there**: close the writers, collect, reopen cold,
  read all versions. Data that nothing protects has to be gone in the same run,
  else the test shows nothing. Collections at each step of opening a branch.
- Closing a connection for certain. Datahike's `release` returns before accepted
  transactions are through, and Yggdrasil keeps connections until the branch is
  removed.
- An interrupted write, a write that ends after `close!`, a refused thread, a removal
  that threw, `close!` twice and from inside. Many branches made and removed in
  parallel.
- One branch per write against one per world that is reused while its last write was
  clean, since a version hides which it is. If fresh ones are too expensive, the
  store part gets reuse, and its rules are reviewed first.
- One real Foerster model that writes, with the macros roughly in place: birth of the
  canonical fork, resampling, cancellation, on an executor with one thread.
- Cost with Foerster's real number of writes and parallel worlds: time, memory,
  open files, disk, and how long `close!` takes.
- Results so far, Datahike 0.8.2080, file store, busy machine: open a commit 0.4 ms;
  open a branch 16 ms, the same at 200 and at 1,000 branches; connect 3 ms; first
  transaction 61 ms, second 44 ms; remove a branch 9 ms. A query on a commit
  that was collected gave an *empty result, no error*: hence the check in `view`.

*Stop* if a store cannot open an exact version after the writing connection is
closed, if an operation can still change something after its removal succeeded,
if a cold read of a version in an open lifetime fails after a collection, or if
the cost is too high for Foerster.

**S1. Tests before the layer.** An oracle that is a plain map from world to value, and
beside it what a map cannot show: running attempts, results that arrived but were
not taken, savepoints, open and closed lifetimes, branches in the store. The
writes are ordered and not repeatable without notice, and end on their own time
after an interruption. The scheduler of `feat/ygg-adapter` and parts of its fake
store are taken over, its formal model is not.

**S2. The layer.** The old file is deleted. *Stop and think again* if something has to
wait under a world's gate, or two operations need each other's progress. About
400 lines is the expectation, not a criterion.

**S3. Errors put back**, one per rule of section 4, each must be found. The real stores
on disk. An executor with one thread, and one that refuses work.

**S4. Foerster**: lifetime at the birth of the canonical fork, `close!` when the
inference ends, the two macros, its tests. Results must not keep whole worlds
just for their id. Then all suites, CLJS included.

**S5. Codex reviews layer and tests.** One reproducible schedule that breaks C1 to C5
stops the release. If its cause is a missing case, not a slip, the design changes.

**S6. Land and release**, pin in Foerster, rerun what the paper needs.

**S7. Phase 2**: plan, prototype with a landing interrupted at each step, review.

## 8. What happens to the existing work

- `feat/ygg-adapter`, `feat/ygg-core`, `design/ygg-lazy-forks` stay as local branches
  until phase 2 has landed, and are not developed further. Draft PR #527 and
  issues #522 to #526 are closed when phase 1 has a PR.
- dvergr and simmis stay on the released Spindel until phase 2. Between S6 and S7 a
  new Spindel has no settlement of stores, so they cannot take it.
- Yggdrasil's named overlays with the Git refusals (`feat/named-overlays-git-refusal`)
  give phase 1 names and removal. S0 shows whether it can be used as it is.
