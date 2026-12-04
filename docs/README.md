# Spindel Documentation

For engine v2, start with the [runnable fork example](../README.md#engine-v2) and the [engine overview](engine.md). The [specification](engine-spec.md), [memory representation](engine-memory.md), and [formal model](../formal/README.md) describe the current implementation and its verification.

## Previous runtime guides

The context-based tutorials below use the earlier runtime API.

### Getting Started

- **[Main README](../README.md)** — project overview, install, quick start
- **[Getting Started](getting-started.md)** — first-spin tutorial: setup, signals, effects, running tests

## Core Concepts

- **[Concepts](concepts.md)** — the mental model: spins, signals, checkpoints, effects, the drain queue, caching, glitch-free propagation. Read this before the guides.
- **[Effects](effects.md)** — `await`, `track`, `yield`, deferred and mailbox synchronization
- **[Incremental](incremental.md)** — deltaable collections, typed delta algebra, the `Interval` three-state contract

## Guides

- **[Combinators](combinators.md)** — `parallel`, `race`, `sleep`, `timeout`, `debounce`, `throttle`, `accumulate`
- **[Custom Effects](custom-effects.md)** — register your own effects so they participate in spin macro expansion
- **[Atoms](atoms.md)** — fork-safe, runtime-backed atoms
- **[Forking](forking.md)** — O(1) copy-on-write contexts: `fork-context`, `snapshot-context`, `restore-snapshot`, serialization
- **[Savepoints](savepoints.md)** — *design proposal*: one effect that publishes a checkpoint to a handler, in-process (fork, multi-shot) and portable (named resume); what `choose`, `factor`, SMC barriers and durable snapshots become
- **[Pub/Sub](pubsub.md)** — `mult`, `pub`, buffers, async-sequence fan-out
- **[SCI Integration](sci-integration.md)** — sandboxed spin execution via the Small Clojure Interpreter
- **[World Scopes and Search](world-scopes.md)** — finite families of canonical, isolated, affine worlds; MCTS. Inference over worlds is [foerster](https://github.com/replikativ/foerster).

## Internals & Reference

- **[Engine](engine.md)** — the map of the engine: its state and one step in pictures, the properties with their spec sections and theorems, what is not proved
- **[Engine Specification](engine-spec.md)** — the normative contract of the engine: vocabulary, state, transitions T*, invariants I*, forks and savepoints, verification plan
- **[Engine Memory](engine-memory.md)** — the implemented storage and ownership representation, audited against the code; the specification is authoritative
- **[Formal Model](../formal/README.md)** — the machine-checked model of the engine (ansatz): what is proved, the reading list, the invariant table, the trust boundary
- **[API Reference](api-reference.md)** — namespace-by-namespace listing of every public function and macro
