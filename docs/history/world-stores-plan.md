# World stores: plan of the restart

Status: approved by the maintainer on 2026-12-29; the rules are fixed. Step 2 is next.
It replaces the settlement layer of `org.replikativ.spindel.yggdrasil` and the
unreleased redesign of it (branch `feat/ygg-adapter`).

## Tracked reads (V1–V6)

A registration survives many writes. A version can recur. A successful write
creates a distinct entry even when the backend checkpoint stayed the same.
Track the **entry change** of an inherited binding. Keep the version in the
map alone. Reuse the engine's T7 read and T2 invalidation for that change and
a separate dependency on membership. Allocate dependencies only on demand,
so a particle that only takes snapshots pays for neither. Install a batch
before invalidating any reader. Asking an observer to update signals later
would permit a cut between the commit and invalidation.

The executable [query model](../../test/org/replikativ/spindel/stores/query_model.clj)
compares entry identities at completion. The implementation instead uses
engine dependency edges and inherited operation retry. The model checks
observable answers and cuts independently of those mechanics. The existing
engine model covers the T1, T2, T7, T20 steps. It treats application state
and query results as opaque. There is no kernel proof of the correspondence
between a store commit and its dependency writes, or of provider liveness,
authorization or physical protection. Controlled schedules exercise those
boundaries on the JVM.

## 1. Why restart

A world is an immutable value; forking one copies a pointer. The layer put live
store connections beside it. Then the world and the connection both say which
version a store has, writes to stores pass by the world's queue, and merges
change a store that others are using. Every operation had to be made safe
against every other one. Three reviews of the redesign found 15, 11 and 8
defects, nearly all where two operations meet. The restart has to make those
states impossible, not handle them.

## 2. The design

It is in the specification: [World stores](../engine-spec.md#world-stores), rules V1
to V18. This plan has no rules of its own. When something does not fit, the
rule is changed first, reviewed, and then the code.

It extends §9 and changes nothing in sections 1 to 8. In §9 it replaces "Managed store
settlement". What that said about deletion (three acknowledgements, a deadline
does not end an obligation, steps that succeeded are not repeated) stays, now for
one holder instead of for each fork, and so does its proof. Gone are the split of a
settlement into leaves (a part of a change set lands alone), and the record that each fork had to have.

After the first review of the rules (2026-12-29, "do not approve") two things changed:

- The store map is application state, not a signal. `merge!` took a signal's map along whole, also
  into a root world, and closed the child with it. Now `merge!` never touches stores.
- A landing is one compare-and-set of an immutable change set, and the target makes its own
  branch for each version first. Before, branches moved from the child's holder to the
  parent's, and an interruption between could delete what had landed. The child no longer has to be
  sealed or quiescent, a part can land alone, and a review can outlive its fork.

The second review kept this design and asked for corrections. The rules now begin with the principle
(immutable values, four things that change) and were run as a model, `world-stores-model.clj`, before
they were written down again. The model made some rules simpler: a retained change set needs one branch per
store, and waiting for the world is not needed for the stores. Left out: landing several times from one
fork that goes on (make a new fork of the target), and taking up a holder again after a restart (retain the recorded
change set anew).

The third review said "approve after these corrections". They are in the rules, and the model was made weaker where it had been
kinder than the text: a refresh reads and commits in two steps, a prepared version need not have the source in
its history, constructions fail, and at the end only the root and the retained change sets are closed by the host.

For the prototype, from the same review: a Datahike collection stopped between reading the list and the
heads; data missing below an existing commit; `fast-forward!` when the head moved to an ancestor of the target
(it accepts, V13 has to refuse); Geschichte's `publish!`, which writes another physical state than the approved one; Git
files that are repaired after the branch moved on; removal while the store still works; the end of an inference on one
thread. For dvergr: a room that is given up is hidden by the host at once, and its store is deleted when the last
holder that can reach it is gone.

Checked on the engine at 8fd84708 with small scripts, without stores: the slower of two writers begins
again, also when a landing was faster; one store of a change set lands alone after the child has ended,
then the whole set is refused and nothing changes, then the rest lands; a copy of an armed
write gets `::forked`; `init-state` is seen by inherited work; completion waits for a cancelled
`await-op` and for owned forks, not for forks of another owner. In the source of Datahike 0.8.2080:
a collection reads `:branches` once, and `delete-branch!` leaves the head until a collection.

## 3. Rules, tests, and errors to put back

Each rule has a test that fails when the error beside it is put in. The test is written
before the code. "P": in the random programs, checked after every run. "S": on the
three real stores, on disk, with a cold reopen.

| Rule | Tested by | Error put back |
|---|---|---|
| V1 | model, P: register in roots and forks, the same `sid` in two children, two `sid`s for one branch, a world without a holder | a taken `sid` is replaced; two names for a branch land |
| V2 | P: each world reads what its own history says; count of store calls while copying is 0 | the map is kept in a shared mutable cell |
| V3 | P, S: a view during a write; the commit record removed; data below it removed | a missing version reads as empty |
| V4 | P: no write is lost or seen early; throw and cancel before the commit; exactly the set number of contentions | commit without comparing; commit in the world of the site |
| V5 | P: fork while armed, after firing, between injection and retry, twice; `f` throws `::forked` | an error of `f` is retried; a queued injection is delivered |
| V6 | P: calls to the layer inside `f`; attempts with different results | the result of a lost attempt is returned |
| V7 | S: uncommitted file, moved HEAD, reset branch, transaction still running | the version is taken before the transaction ended |
| V8 | model, P: after every step; S with a collection stopped between reading the list and the heads | the branch is made without the source's holder |
| V9 | P: inherited work at birth; an interrupted fork that is made anyway; `init-state` throws; an operation that ends after its cancellation | the child enters after the fork; leaving when the call returns; no admission |
| V10 | model, P with failing removals and actions: the conditions at every removal that is tried; replay in `HolderReach` | each of the three conditions left out; a finished step repeated |
| V11 | P: the world writes on after `changes`; parts in both orders, with *unchanged* entries | the change set reads the world when it lands; a part loses its conditions |
| V12 | model, P: land, refuse, a part, into two targets, a grandchild meanwhile; fail, interrupt, close source or target at each step | the branch is made after the commit; compare by version instead of id; an entry that is not concerned is dropped |
| V13 | S, P: stop after each step; head moved to a descendant; lost reply with a late effect; a store registered below, its `sid` taken meanwhile; never written, with a crash before and after the host's decision | ancestry instead of the exact version; a lost reply counts as refused |
| V14 | P: two refreshes, refresh and landing, nothing new | commit without comparing; a new entry for the same version |
| V15 | model, P, S: source closed and collected, then land, also with private *unchanged* entries; crash after each branch | ready before all branches exist; *unchanged* ones get no branch; a failed one is left behind |
| V16 | model, P, S: both inputs closed and collected, then every version opened cold; the target moves meanwhile | carried versions get no branch |
| V17 | S: a collection at each step of a write, a landing and a removal, with a control that has to vanish | - (an obligation; the control shows that the collection works) |
| V18 | S: process killed at each step, then cleaned up, or retained anew while a cleanup is tried; making a branch fails while the holder closes | the name is recorded after the branch |

V11 to V16 are specified now and tested on the fake store from the start. They are built for
hosts after Foerster, except V14.

## 4. Steps

1. **Specification.** Review, corrections, approval by the maintainer. Then it is fixed.
2. **Prototype on the real stores**, thrown away afterwards, with the versions that
   Foerster will be released with: for Datahike, Geschichte and Git the operations of
   V3, V4, V7, V8, V10, V13, V15 and V17, each rule marked S; and one real Foerster model that
   writes, on an executor with one thread. Cost: time, memory, connections, disk,
   and the end of an inference, with a new branch per attempt (V7).
   Results so far, Datahike 0.8.2080, file store, busy machine: open a commit 0.4 ms;
   open a branch 16 ms, the same at 200 and at 1,000 branches; connect 3 ms; first
   transaction 61 ms, second 44 ms; remove a branch 9 ms. A query on a collected
   commit gave an empty result and no error (V3).
   *Stop* if a store cannot satisfy a rule. Then the rule or the choice of stores changes.
3. **Tests**: random programs with the model as oracle, a fake store and a scheduler. The table above.
   All of it is written anew: nothing is taken from the earlier branches, tests and test tools included.
4. **The layer**, V1 to V10, V14, V17, V18. The old file is deleted.
5. **Foerster**: a holder at the birth of the canonical fork, the two effects, its tests.
   Results must not keep whole worlds for their id. All suites, CLJS included.
6. **Review** of layer and tests against the rules. A schedule that breaks a rule stops
   the release.
7. **Land, release**, pin in Foerster, rerun what the paper needs.
8. **V11, V12, V13, V15, V16** for hosts, then dvergr and simmis.

### Changes of the rules since they were fixed

- 2026-12-29, V9 and V10, from the review of the layer: a holder without a parent has the session's
  holder as its parent. An anchor and its holder refer only to each other, and the engine holds a
  host fork weakly, so a collection took both and the branches stayed. And a construction that
  failed gave nobody a holder to ask again. The parent is taken in the item of the fork: before,
  a first registration in between gave the fork entries without their holder.

- 2026-12-29, from the second review. V1: a registration at another version than the head is gone. Nobody
  needs it, V9 gives a fork a retained version, its source was not protected if the caller was
  interrupted, and V13 takes what was registered below as canonical. V3: says what is found out about an
  incomplete version. V9: a refused child has no holder. New: which faults the rules cover.
- 2026-12-29, from the third review. V3: when a missing part is looked for. A store can only find what its
  library reports: Geschichte answers a missing payload with a `NullPointerException`, which stays that.
- 2026-12-29, from the fourth review. V10: an action does not wait for another. Without a bound, many slow
  deletions take all threads of the process; with it, actions that wait for each other can stop each other.
- 2026-12-29, from the fifth review. V7: a version of a Git file is what Git stores. `ident`, line ends and
  filters change a file by the wish of the repository, and Git itself reports it as committed.
- 2026-12-29, not changed: the model starts with a root that has a holder. First registrations and the
  session's holder are in the random programs only.
- 2026-12-29, not changed: a private Git branch that `f` made a symbolic one to nothing, in a process that
  died before the adapter refused it, is not among the leftovers. It has no history, and `f` broke V6.

## 5. What happens to the existing work

- `feat/ygg-adapter`, `feat/ygg-core`, `design/ygg-lazy-forks` stay as local branches
  until step 8 is done, and are not developed further. Draft PR #527 and
  issues #522 to #526 are closed when the layer has a PR.
- dvergr and simmis stay on the released Spindel until step 8. Between steps 7 and 8 a
  new Spindel has no settlement of stores, so they cannot take it.
- Yggdrasil's named overlays with the Git refusals (`feat/named-overlays-git-refusal`)
  give the layer names and removal. The prototype shows whether it can be used as it is.

## Adoption and preparation

V12 stages only new registrations privately while ordinary writes can use the target
holder. A failed comparison cannot shadow a later authorized provider. V16 requires
an explicit merge to replace an absence check with a presence check. A read guard
is stronger than an instruction to reopen the latest version. Refuse a moved guard
so the host can repeat its decision. The executable model checks both target-only
and two-parent histories. The implementation tests collect the helper's unrelated
history after a target-only merge.

Canonical activation is a host membership decision separate from backend dispatch.
Retaining or recovering a plan, even a plan with no backend moves and every result
included, leaves the root's registration map alone.
