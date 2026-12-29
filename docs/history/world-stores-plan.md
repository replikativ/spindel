# World stores: plan of the restart

Status: fourth draft, 2026-12-29. The design is now in the specification. No code yet.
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
settlement into leaves, and the record that each fork had to have.

Checked on the engine at 8fd84708 with small scripts, without stores: a store map in one
signal is inherited, diffed and merged by the engine, a store registered in the child
included; both sides changing different stores merges with a resolver, the same
store is refused; the slower of two writers notices; a copy of an armed write gets
`::forked`; `init-state` is seen by inherited work; completion waits for a cancelled
`await-op` and for owned forks, not for forks of another owner.

## 3. Rules, tests, and errors to put back

Each rule has a test that fails when the error beside it is put in. The test is written
before the code. "P": in the random programs, checked after every run. "S": on the
three real stores, on disk, with a cold reopen.

| Rule | Tested by | Error put back |
|---|---|---|
| V1 | P: each world reads what its own history says; count of store calls at a fork is 0 | the map is shared by reference |
| V2 | P, S: a view during a write; a version that was removed | a missing version reads as empty |
| V3 | P: no write is lost or seen early; throw and cancel before step 3; two writers | set without comparing; set in the world of the site |
| V4 | P: fork while armed, after firing, and twice; `f` throws `::forked` | the copy takes the parent's result while armed; an error of `f` is retried |
| V5 | P: `f` counts its runs, and the store counts effects per world | - |
| V6 | S, P: write after a failed, an interrupted and a late one | a branch is continued after a failure |
| V7 | S: uncommitted file, moved HEAD, transaction still running | the version is taken before the transaction ended |
| V8 | P: inherited work at birth; nested holders | the holder is installed after the fork |
| V9 | P: operation that ends after its cancellation, after the seal | leaving when the call returns |
| V10 | P with failing removals; theorem `holder-delete-safe` by replay of the trace | each of the three conditions left out |
| V11 | P: every version of a live world opens, after a collection too; S | children are not waited for |
| V12 | P: merge, refuse, candidate, store made in the child, write running in the parent | branches move after the merge; compare by value |
| V13 | S, P: stop after each step; head moved to a descendant; lost reply | ancestry instead of the exact version |
| V14 | P: two refreshes, refresh and landing | set without comparing |
| V15 | P: canonical heads after a release | - |
| V16, V17 | S: collection at each step of a write and a removal, with a control that has to vanish | a branch is removed before the next protection is durable |
| V18 | S: process killed at each step, then cleaned up | the name is recorded after the branch |

V12, V13 and V15 are specified and tested on the fake store from the start, and built for
hosts after Foerster.

## 4. Steps

1. **Specification.** Review, corrections, approval by the maintainer. Then it is fixed.
2. **Prototype on the real stores**, thrown away afterwards, with the versions that
   Foerster will be released with: for Datahike, Geschichte and Git the operations of
   V2, V3, V6, V7, V10 and V13, each rule marked S; and one real Foerster model that
   writes, on an executor with one thread. Cost: time, memory, connections, disk,
   and the end of an inference, once with a new branch per write, once with one
   continued as V6 allows.
   Results so far, Datahike 0.8.2080, file store, busy machine: open a commit 0.4 ms;
   open a branch 16 ms, the same at 200 and at 1,000 branches; connect 3 ms; first
   transaction 61 ms, second 44 ms; remove a branch 9 ms. A query on a collected
   commit gave an empty result and no error (V2).
   *Stop* if a store cannot satisfy a rule. Then the rule or the choice of stores changes.
3. **Tests**: random programs with an oracle, the fake store, the scheduler of
   `feat/ygg-adapter`. The table above.
4. **The layer**, V1 to V11, V14 to V18. The old file is deleted.
5. **Foerster**: a holder at the birth of the canonical fork, the two effects, its tests.
   Results must not keep whole worlds for their id. All suites, CLJS included.
6. **Review** of layer and tests against the rules. A schedule that breaks a rule stops
   the release.
7. **Land, release**, pin in Foerster, rerun what the paper needs.
8. **V12, V13** for hosts, then dvergr and simmis.

## 5. What happens to the existing work

- `feat/ygg-adapter`, `feat/ygg-core`, `design/ygg-lazy-forks` stay as local branches
  until step 8 is done, and are not developed further. Draft PR #527 and
  issues #522 to #526 are closed when the layer has a PR.
- dvergr and simmis stay on the released Spindel until step 8. Between steps 7 and 8 a
  new Spindel has no settlement of stores, so they cannot take it.
- Yggdrasil's named overlays with the Git refusals (`feat/named-overlays-git-refusal`)
  give the layer names and removal. the prototype shows whether it can be used as it is.
