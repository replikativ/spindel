# Forking worlds

Suppose the counter from [Getting started](getting-started.md) is at three.
You want to try five and see the doubled result while someone else keeps
editing the original. A fork gives the experiment its own copy of the world:
it starts from the parent's state at the fork, changes only itself, and has an
owner who can discard it.

## Set up

```clojure
(ns forking
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! fork! in-world
                     signal write! spin track value
                     seal! diff merge!]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def parent (world))
(set-default-world! parent)
```

## Read and write a fork

```clojure
(let [counter (signal 3)
      doubled (spin (* 2 (iv/get-new (track counter))))
      child   (fork! parent)]
  (try
    (let [child-counter (in-world child counter)
          child-doubled (in-world child doubled)]
      (write! counter 4)
      (let [inherited (value child-doubled)]
        (write! child-counter 5)
        [(value doubled) inherited (value child-doubled)]))
    (finally (release-world! child))))
;; => [8 6 10]
```

Read the result from left to right. The parent sees four, so its spin returns
eight. The child first asks for the spin *after* that write, but its counter
still reads three, so it gets six. Setting the child's counter to five gives
ten there; the parent stays at four.

`in-world` gives you the child's alias of a handle: a separate handle for the
same source, bound to the child. It is not `=` to the parent's handle; to
identify a source across worlds, compare `(sp/world-ref h)` values.

## What does a fork share?

| At the moment of the fork | Later in the child |
|---|---|
| the parent's committed state | readable in the child; the child's first write makes a private change; rows the parent creates later are not visible |
| an existing signal or spin | reach it with `(in-world child handle)`; a host subscription keeps observing the world where you registered it |
| fork-safe atoms and the world's state map | each world updates its own copy; a mutable Java or JS object inside a value is still shared by reference (see [Atoms](atoms.md)) |
| work the parent owns | fork-local tasks retire in the child; a fork with live work has its own admission, cancellation and completion rules (see the [fork contract](engine-spec.md#81-forks)) |

Forks share storage. When the parent overwrites a value a child can still
read, the old version is kept for the child, and dropped once no fork can
read it. To refer to a signal in whichever world reads the data, store a
`(sp/world-ref h)` and call `sp/resolve-ref` in that world. The
[memory guide](engine-memory.md) follows versions through release.

## Merge signal writes back

A fork created with `{:mergeable? true}` keeps what it needs to merge its
signal writes into the parent. Seal it when you are done with host updates:
the seal stops further host changes while its running bodies continue. Merge
then requires the child to be quiescent, with every run, cleanup and resource
finished.

```clojure
(let [quantity (signal 3)
      child    (fork! parent {:mergeable? true})]
  (try
    (write! (in-world child quantity) 5)
    (seal! child)
    [(first (vals (diff child)))
     (merge! parent child)
     (value quantity)]
    (finally (release-world! child))))
;; => [{:base 3, :value 5} true 5]
```

If the parent also wrote a signal the child changed, `merge!` refuses the
conflict by default. Pass `{:resolve f}` to decide: `f` receives
`[ref base parent-value child-value]` and returns the merged value, or
`:org.replikativ.spindel.core/refuse`; a throw also refuses. `ref` identifies
the source: it is `=` to `(sp/world-ref h)` for any handle of it. The resolver
must be pure; calling world operations from it is unsupported. A refused merge
returns false and applies nothing. A successful one writes the accepted
values into the parent and requests the child's release. Sources the child
created, and the world's state map, are not merged.

## Own and close a fork

By default the parent owns its fork; `{:owner w}` names another world of the
same family. Ownership decides who shuts the child down; lineage decides what
it inherited. `release-world!` requests release, and `sp/on-complete` tells
you when shutdown and cleanup have physically finished. A body that must wait
for an owned child to close uses `sp/close-world!` with
`sp/await-finalization`.

A host that owns an external store needs to know when it may free it: request
release, then wait for completion. A managed Yggdrasil fork adds store cleanup
and final hooks; its owner awaits settlement and checks `:acknowledged?`
before reusing the store. [Historical workspaces](historical-workspaces.md)
walks through that.

## What if a write races the fork?

Above, program order puts the fork first. If another thread writes at the
same time, either can commit first: write first gives the child four, fork
first gives it three. Delaying the child's first read never changes which.

Two [kernel-checked theorems](../formal/README.md#runtime-linearizability)
back this example: one for the physical read of a row at the fork's cut, one
for the two possible outcomes for a root-owned signal in an otherwise empty world, for
any old and new values. A [JVM history test](../formal/test/spindel/oracle/fork_write.clj)
compares the child's first read with the executable model in six schedules.
Arbitrary histories of overlapping operations are still an open proof
obligation.

## Branch from inside a body

The `fork` effect branches from inside a task body: the parent continues with
`[:parent child-world]`, the branch with `[:child nil]`. To branch at a named
point and resume the rest of the body later, possibly several times, use a
[savepoint](savepoints.md).

```clojure
(release-world! parent)
(set-default-world! nil)
```
