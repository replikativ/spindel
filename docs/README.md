# Spindel documentation

Looking up an operation? See the [API reference](api-reference.md).
Upgrading an application? Start with [Porting from 0.1](porting-from-0.1.md).

## First steps

1. [Getting started](getting-started.md) builds a counter you can observe at the REPL.
2. [Writing portable spins](portable-spins.md) composes a cart from two spins and a task in one JVM and ClojureScript namespace.
3. [Concepts](concepts.md) follows a change through the dependency graph.
4. [Backpressure](backpressure.md) compares bounded mailboxes, rendezvous and shared streams.
5. [Forking](forking.md) asks what the same computation reads in two worlds.
6. [Savepoints](savepoints.md) branches a running task at a choice.

## Using the engine

| If you want to… | Read |
|---|---|
| Read signals, await work, and combine computations | [Effects](effects.md) and [Combinators](combinators.md) |
| Apply signal updates incrementally | [Intervals and deltas](incremental.md) |
| Keep mutable state in a world | [Atoms and signals](atoms.md) |
| Run speculative work and release it | [Forking](forking.md) |
| Resume a computation from a published site | [Savepoints](savepoints.md) |
| Supply application-specific effect handlers | [Custom effects](custom-effects.md) |
| Bound producers or choose a mailbox operation | [Backpressure and selection](backpressure.md) |
| Distribute values to subscribers | [Pub/sub](pubsub.md) |
| Run the engine on Chez Scheme | [Try the fork on Jolt](getting-started.md#try-the-fork-on-jolt) (experimental) |
| Embed Spindel in a forkable interpreter | [SCI integration](sci-integration.md) |
| Limit the lifetime of child tasks and worlds | [World scopes](world-scopes.md) |
| Branch a registered store at a snapshot or checkpoint | [Historical workspaces](historical-workspaces.md) |
| Mount a computation in a browser | [Browser examples](../examples/README.md) |

## Design and verification

[What Spindel guarantees](guarantees.md) explains what you can rely on and links each guarantee to its rule in the specification. The [engine overview](engine.md) connects the public operations to the machinery that implements them. The [specification](engine-spec.md) defines the contract, including what a caller can observe when operations overlap. The [memory guide](engine-memory.md) explains row versions, epochs, and reclamation in the runtime.

The [formal model](../formal/README.md) describes the abstract transitions and the kernel-checked theorems. The generated [proof status](../formal/STATUS.md) tracks their exact scope. The [readings](../formal/docs/readings.md) record where replay of the implementation still differs from the model.

For measured JVM and Node comparisons with Missionary and commands to reproduce them, see [Performance](performance.md).

The [0.1 engine formalism](history/engine-formalism.md) states the algebraic laws of `track`, `await` and deltas; the specification adopts its Parts 1–3 where it gives no rule of its own. The [design history](history/engine-design-history.md) and the [structural savepoint benchmark](history/perf-savepoints.md) record how the engine came about.
