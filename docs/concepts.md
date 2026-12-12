# Concepts

The [getting-started tutorial](getting-started.md) builds one signal, `counter`, and a spin that returns twice its value, `doubled`. The same pair illustrates which world a read uses, what a dependency does, and how long the engine keeps a computation active.

## Worlds contain reactive state

A world holds the current contents of signals, cached spin results and running tasks. The tutorial makes `parent` the default world, so its top-level creations land there. With several worlds, `with-world` selects one for the code inside it. Either way, the resulting handles identify both the objects and their world, so a later `(reset! counter 4)` updates the counter in `parent` wherever it is called.

A world serializes its commits. A running body executes in slices between suspensions, and host work can enter the world between slices. Different worlds can progress independently. The [engine overview](engine.md) describes scheduling and commits.

```mermaid
flowchart LR
    S["Signal holds 3"] -->|track| D["Spin computes 6"]
    D --> F{"Fork at this state"}
    F --> P["Parent writes 4"] --> R["Parent reads 8"]
    F --> C["Child keeps 3"] --> T["Child reads 6"]
```

The child can make its first read after the parent writes and still see
the earlier input. The [formal model](../formal/README.md) follows this
example from the rule for a fork to the check against the runtime.

## A track establishes a dependency edge

When `doubled` runs, `track` reads `counter` and creates a dependency edge from the spin to the signal. An edge is a record of which object depends on, waits for, or observes a result. The engine calls the subscriber the *creditor* and the source of the result the *debtor*. In this dependency, `doubled` is the creditor and `counter` is the debtor. The edge lets a signal write invalidate the spin.

`track` returns an interval with the current value, a previous endpoint when available, and any known deltas. The baseline comes from a prior read at that dependency site. Use `(:new (track counter))` for the current value or destructure `{:keys [old new deltas]}` to work with changes. Use `iv/baseline?` to distinguish an absent baseline from an old value of `nil`.

## A read and a subscription hold demand for different periods

Creating `doubled` gives you a handle. On the JVM, `@doubled` adds a one-shot host wait edge for the result. That read's demand ends at delivery or withdrawal. `value-async` holds the same kind of demand while a callback waits for delivery.

`observe!` creates a continuing edge from the host to `doubled`, which keeps the spin and its dependencies active across deliveries. In the tutorial its demand lasts through the write to `counter`, so the observer receives the recomputed value. Calling the returned function removes that edge.

A spin may also have demand from another computation or a waiting task. When its last demand goes away, it can go idle, its pending run can be cancelled, and unused graph state can be reclaimed. A subsequent observation can reuse the cached result if the inputs still have the versions the spin consumed. The edge from a spin to a signal and the saved version of that signal have different lifetimes. The specification follows those lifetimes through withdrawal and a second observation in [What happens when the observer comes back?](engine-spec.md#what-happens-when-the-observer-comes-back).

## A task advances through one run

A spin recomputes in response to changing inputs while demanded. A task starts eagerly and runs once, suspending and resuming as needed. For example, a task awaiting a deferred has a one-shot wait edge until delivery resumes it. A spin that awaits a computation whose result can change establishes a dependency. `track` in a task reads a snapshot without subscribing.

Use body effects such as `track`, `await` and `sleep` within `spin` or `task`. A suspending higher-order callback needs its own spin or task body. Host code uses `value-async` and `observe!`, or the blocking JVM `@handle` outside world processing.

A child task belongs to its creating run's scope unless detached. `with-scope` lets you tie children to a narrower scope, which cancels them when it closes. The result of a task can arrive while it is still cleaning up. Use `on-joined` to be notified when it has retired.

## A spin body may run any number of times

A re-run of `doubled` does not start from the top of the body. It resumes where the body read the input that changed, so work before that `track` is not repeated. How often a spin runs is not part of a program's meaning: the engine coalesces changes, and a spin nobody observes skips the inputs it was never asked about. Write `counter` from 1 to 2 to 3 and then read `doubled` once: an observed spin ran for each value, an unobserved one ran only for 3.

So a spin body must give the same final state however often it runs:

- **Reading and computing** is always safe.
- **Creating** spins, tasks, signals or streams is safe. The engine identifies each creation by its place in the body and adopts it when a later run creates it again. It releases the ones a later run no longer creates, and cancels their tasks.
- **Overwriting** a value, with `reset!` on a signal or `assoc-in-world!`, gives the same final state. Observers of that signal may see intermediate values. A spin that writes a signal it tracks runs again until the value stops changing.
- **Accumulating or one-time commands** depend on the number of runs: `append!` adds one element per run, `deliver!` keeps the first run's value, and `update-in-world!` or `swap!` on a counter counts runs. The same holds for host side effects such as logging, I/O or a Clojure atom, which the engine cannot see.

Put work that must happen once in a task, and reactions to each new result in an `observe!` callback.

## A fork has its own demand and results

The tutorial forks after `counter` reaches `4`. The child's first read of `doubled` returns `8`, even after the parent writes `5`. `in-world` changes which world the host handle addresses, so the two reads and any later writes operate independently. A host subscription belongs to the world where it was registered. Observe the child handle if you want updates from the child.

Keep application values immutable or store changing state in world-aware primitives when branches should diverge. A shared mutable host object can still be changed from both worlds. Unsubscribe when you are done observing and release each world when you no longer need it. See [Forking](forking.md) for the ownership and shutdown rules.
