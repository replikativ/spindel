# World stores: plan of the restart

Status: fifth draft, 2026-12-29. The design is now in the specification. No code yet.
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
| V1 | P: register in roots and forks, the same `sid` in two children | a taken `sid` is replaced |
| V2 | P: each world reads what its own history says; count of store calls while copying is 0 | the map is kept in a shared mutable cell |
| V3 | P, S: a view during a write; a version that was removed | a missing version reads as empty |
| V4 | P: no write is lost or seen early; throw and cancel before the commit; two writers | commit without comparing; commit in the world of the site |
| V5 | P: fork while armed, after firing, between injection and retry, twice; `f` throws `::forked` | an error of `f` is retried; a queued injection is delivered |
| V6 | P: `f` counts its runs, the store counts effects per world | the result of a lost attempt is returned |
| V7 | S: uncommitted file, moved HEAD, transaction still running | the version is taken before the transaction ended |
| V8 | P: after every step each version in use has a branch; S with a collection at each step | the old branch is removed before the new one is made |
| V9 | P: inherited work at birth; an interrupted fork that is made anyway; `init-state` throws; an operation that ends after its cancellation | the child enters after the fork; leaving when the call returns |
| V10 | P with failing removals and hooks; replay of the trace in `HolderReach`; anchor ended by its owner | each of the three conditions left out; a finished step repeated |
| V11 | P: the world writes on after `changes` | the change set reads the world when it lands |
| V12 | P: land, refuse, a part, twice from one source; stop, interrupt, and close source or target at each step | the branch is made after the commit; compare by version instead of id |
| V13 | S, P: stop after each step; head moved to a descendant; lost reply; a store registered below | ancestry instead of the exact version; a lost reply counts as refused |
| V14 | P: two refreshes, refresh and landing | commit without comparing |
| V15 | P, S: both sides changed; the target moves again meanwhile | the new set has the old entries before |
| V16 | P, S: source closed, collected, restarted; then land | only the versions after are retained |
| V17 | S: collection at each step of a write, a landing and a removal, with a control that has to vanish | - (an obligation of the host; the control shows that it matters) |
| V18 | S: process killed at each step, then cleaned up; a removal that fails while the holder closes | the name is recorded after the branch |

V11 to V16 are specified now and tested on the fake store from the start. They are built for
hosts after Foerster, except V14.

## 4. Steps

1. **Specification.** Review, corrections, approval by the maintainer. Then it is fixed.
2. **Prototype on the real stores**, thrown away afterwards, with the versions that
   Foerster will be released with: for Datahike, Geschichte and Git the operations of
   V3, V4, V7, V8, V10, V13 and V16, each rule marked S; and one real Foerster model that
   writes, on an executor with one thread. Cost: time, memory, connections, disk,
   and the end of an inference, with a new branch per attempt (V7).
   Results so far, Datahike 0.8.2080, file store, busy machine: open a commit 0.4 ms;
   open a branch 16 ms, the same at 200 and at 1,000 branches; connect 3 ms; first
   transaction 61 ms, second 44 ms; remove a branch 9 ms. A query on a collected
   commit gave an empty result and no error (V3).
   *Stop* if a store cannot satisfy a rule. Then the rule or the choice of stores changes.
3. **Tests**: random programs with an oracle, the fake store, the scheduler of
   `feat/ygg-adapter`. The table above.
4. **The layer**, V1 to V10, V14, V17, V18. The old file is deleted.
5. **Foerster**: a holder at the birth of the canonical fork, the two effects, its tests.
   Results must not keep whole worlds for their id. All suites, CLJS included.
6. **Review** of layer and tests against the rules. A schedule that breaks a rule stops
   the release.
7. **Land, release**, pin in Foerster, rerun what the paper needs.
8. **V11, V12, V13, V15, V16** for hosts, then dvergr and simmis.

## 5. What happens to the existing work

- `feat/ygg-adapter`, `feat/ygg-core`, `design/ygg-lazy-forks` stay as local branches
  until step 8 is done, and are not developed further. Draft PR #527 and
  issues #522 to #526 are closed when the layer has a PR.
- dvergr and simmis stay on the released Spindel until step 8. Between steps 7 and 8 a
  new Spindel has no settlement of stores, so they cannot take it.
- Yggdrasil's named overlays with the Git refusals (`feat/named-overlays-git-refusal`)
  give the layer names and removal. The prototype shows whether it can be used as it is.
