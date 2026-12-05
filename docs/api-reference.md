# API reference

The namespaces below are relative to `org.replikativ.spindel`. Start with `core` for worlds, reactive computation and suspension. The linked source files provide docstrings and complete arities.

## Worlds and host access

| API in `core` | Use |
|---|---|
| `world`, `with-world`, `current-world` | Create a world, select it for host-side creation, or get the effective current world. |
| `fork!`, `in-world` | Fork a world at a committed cut and obtain aliases for inherited handles. |
| `world-ref`, `resolve-ref` | Store a world-neutral reference and resolve it in a world that can see the referenced object. |
| `seal!`, `unseal!`, `diff`, `merge!` | Seal a branch, inspect changes and adopt inherited signal writes from a mergeable child. |
| `release-world!`, `discard!`, `on-complete` | Request release of a world or fork, or observe completion after its cleanup and dependent world shutdown. |
| `host-call!`, `send-world!` | Run a host item and get its result, or enqueue one without waiting. Use `send-world!` to enqueue into another world from a body or callback. |
| `world-state`, `swap-world!`, `get-in-world`, `assoc-in-world!`, `update-in-world!` | Read or update an application's forked world metadata outside the reactive graph. |

See [engine source](../src/org/replikativ/spindel/impl/engine.cljc) and [Forking](forking.md).

## Computation and synchronization

| API in `core` | Use |
|---|---|
| `spin`, `rerun!` | Declare a cached reactive computation or invalidate it explicitly. |
| `task`, `task-with`, `with-scope` | Start an eager one-shot task, optionally with options, or give child tasks a lexical lifetime. |
| `cancel-task!`, `on-joined`, `await-joined` | Request task cancellation or wait for retirement. `await-joined` is JVM host-only. |
| `signal`, `write!`, `swap-deltas!` | Create a source, replace its value, or update it with explicit deltas. |
| `value`, `value-async`, `observe!` | Demand a result at the host boundary. `value` blocks on the JVM. `value-async` calls `(cb value err?)` once. `observe!` subscribes for updates with the same callback shape. Both callback APIs return withdrawal functions. |
| `pin!`, `unpin!`, `release!` | Add or remove explicit retention for a row, or release a handle. |
| `deferred`, `deliver!` | Settle a one-shot result that a body can await. |
| `mailbox`, `post!`, `take!` | Post and consume messages. `take!` is a body effect. |
| `semaphore`, `sem-release!`, `acquire!` | Manage permits. `acquire!` is a body effect. |
| `atom` | Use Clojure atom operations on per-world application state. |

See [engine source](../src/org/replikativ/spindel/impl/engine.cljc), [Effects](effects.md) and [Atoms](atoms.md).

## Effects within bodies

Use these `core` operations at suspension or dependency sites inside a compiled body. `fork` is specific to task bodies.

| Effect | Use |
|---|---|
| `track` | Read a signal as an interval. Get its current value with `incremental.interval/get-new`. |
| `await`, `await-all`, `await-any` | Await a result, all results in input order, or the first completion. |
| `sleep`, `offload` | Suspend for a delay or run work off the world. |
| `external`, `await-op` | Integrate host operations with a body. See the lifecycle and cancellation contracts in the effects guide. |
| `fork`, `savepoint` | Branch a task at a suspension site or publish a continuation to a handler. |
| `await-finalization` | Await an owned cleanup operation such as a child-world close. |

See [Effects](effects.md), [Custom effects](custom-effects.md) for `defeffect` and `register-effect!`, and [Savepoints](savepoints.md).

## Library namespaces

| Namespace | Entry points |
|---|---|
| [`combinators`](../src/org/replikativ/spindel/combinators.cljc) | `parallel`, `race`, `timer`, `timeout`, `demand!`, `blocking` |
| [`seq`](../src/org/replikativ/spindel/seq.cljc) | `from-coll`, `amap`, `afilter`, `merge`, `reduce`, `into` for pull sequences. `core/aseq` makes a pull sequence and `core/stream` makes one driven by appends. |
| [`pubsub`](../src/org/replikativ/spindel/pubsub.cljc) | `pub` and `sub` for topic-based readers |
| [`incremental`](../src/org/replikativ/spindel/incremental.cljc) | `swap-recording-deltas!`, `imap`, `ifilter`, `ireduce`, `islice` |
| [`incremental.interval`](../src/org/replikativ/spindel/incremental/interval.cljc) | `get-new`, `get-old`, `baseline?`, `get-deltas` |
| [`dom.elements`](../src/org/replikativ/spindel/dom/elements.cljc), [`dom.foreach`](../src/org/replikativ/spindel/dom/foreach.cljc) | Element macros and `ifor-each` for keyed reactive lists |
| [`dom.render`](../src/org/replikativ/spindel/dom/render.cljc), [`dom.ssr`](../src/org/replikativ/spindel/dom/ssr.cljc) | `render!` and server-side `render-to-string` |
| [`savepoint`](../src/org/replikativ/spindel/savepoint.cljc) | `open!`, `start!`, `fork`, `resume`, `dispose`, `close!` for managed savepoint sessions |
| [`diagnostics`](../src/org/replikativ/spindel/diagnostics.cljc) | `census` for lifetime diagnostics |
