# Concepts

## Worlds and handles

A world is an isolated state space for signals, computations, tasks and their dependencies. Host code selects the world for a new computation or task by binding `s/*world*`. Within a running body, creation and effects use the executing world. A host operation on a handle uses the world named by the handle. Use `in-world` to get a handle for an inherited signal or computation in a fork.

A world serializes its commits. A running body executes in slices between suspensions, and host work can enter the world between slices. Different worlds can progress independently. See the [engine overview](engine.md) for the rules the scheduler follows.

## Signals, spins and tasks

| Primitive | Behavior |
|---|---|
| Signal | A source with a current value. `write!` updates it. |
| Spin | A reactive computation. Demand runs it as needed and the world caches the result. |
| Task | An eager one-shot computation. It can suspend and resume, and its owner scope manages its lifetime. |

Inside a spin, `track` reads a signal and records a dependency. It returns an interval with a current value, an optional previous endpoint and any available deltas. The baseline is relative to the computation's prior read at that dependency site. Use `iv/get-new` when you only need the value and `iv/baseline?` when the distinction between an absent baseline and an old value of `nil` matters.

A spin can also `await` another computation. If its awaited result can change, the spin depends on it and can run again. A task's `await` is a one-shot wait, and `track` in a task reads a snapshot without subscribing. Use a task for a workflow that should advance from one suspension to the next and a spin for a result that should be recomputed when its inputs change.

## Effects run inside bodies

`spin` and `task` compile their bodies so that effects such as `await`, `track` and `sleep` can resume execution at the call site. Use these effects within a body. On the host, use `value-async` or `observe!`, or `value` for a blocking JVM read outside world processing.

An ordinary function callback keeps its own execution boundary. Put a suspending callback in its own `spin` or `task` and compose the returned handles explicitly. For straightforward sequential effects use `loop` and `recur` in the enclosing body.

## Demand and ownership

A one-shot host read holds demand until it gets a result or the caller withdraws it. An observation holds demand until it is removed. A computation can also be demanded by other computations and tasks. When a spin loses demand and goes idle, the world can cancel its pending run and reclaim unused graph state. A later demand can restart it.

Ordinary child tasks belong to the creating run's scope unless explicitly detached. `with-scope` gives children a narrower lifetime and cancels them when the scope exits. For task shutdown, `on-joined` observes retirement, including cleanup. Reading a task's result and joining the task serve different purposes because cleanup can still be running after a result becomes visible.

## Edges

An edge records who is waiting for or observing which row. The engine calls the subscriber the *creditor* and the source of the result the *debtor*. If a spin tracks a signal, a dependency edge connects the spin to that signal. A write can then invalidate the cached result. If a task awaits a deferred, a one-shot wait edge lets delivery resume that task. An observation from the host keeps demand alive until the caller unsubscribes. These records serve both scheduling and lifetime management. The [engine overview](engine.md#the-engines-state-in-one-picture) shows them alongside the rows they connect.

## Branching

Forking creates a child world at a committed point in its parent's history. Existing reactive state is inherited at that point. The child proceeds with its own state, and changes made in either world stay local. Store immutable application values in signals and world state so that the inherited values themselves have stable meaning. External resources and side effects follow their own lifetime rules. See [Forking](forking.md) for ownership, merge and savepoint behavior.
