# Spindel

[![Clojars Project](https://img.shields.io/clojars/v/org.replikativ/spindel.svg)](https://clojars.org/org.replikativ/spindel)
[![CircleCI](https://circleci.com/gh/replikativ/spindel.svg?style=shield)](https://circleci.com/gh/replikativ/spindel)
[![Slack](https://img.shields.io/badge/slack-join_chat-brightgreen.svg)](https://clojurians.slack.com/archives/CB7GJAN0L)

**Reactive computations you can fork**, for Clojure and ClojureScript.

## Why Spindel?

Suppose an editor shows a document and its word count. You want to preview a change, keep editing the original, and compare the two. Copying the document is easy. What should happen to the computation that derives the word count? Which edits should invalidate its cached result? Who owns the work if you close the preview?

Spindel puts the inputs, computations, and their dependencies in a *world*. Fork the world and the preview starts from a committed snapshot. Each branch can then change its inputs, recompute what it needs, and release the work it owns.

[![Recorded JVM benchmark showing completed candidates per second, live children, used heap, and GC activity](bench/multiverse/sample/showcase.gif)](bench/multiverse/README.md#adopt-one-candidate)

In this run each round forked 256 five-signal worlds, evaluated a gate schedule in each, adopted one schedule, and waited for all children to close. The JVM settled 768,000 candidates in 57.6 seconds. [Workload, recording, and reproduction](bench/multiverse/README.md#adopt-one-candidate).

## Engine v2

Try a smaller version in a JVM REPL. From an `engine-v2` checkout, run `clojure -M`. Here the input is a counter and the derived value is twice its value. Predict the last two numbers before evaluating the expression.

```clojure
(require '[org.replikativ.spindel.core :as sp :refer [spin track]]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [parent (sp/world)]
  (try
    (sp/with-world parent
      (let [counter (sp/signal 3)
            doubled (spin (* 2 (iv/get-new (track counter))))
            child (sp/fork! parent)]
        (try
          (sp/write! counter 4)
          [(sp/value doubled) (sp/value (sp/in-world child doubled))]
          (finally (sp/discard! child)))))
    (finally (sp/release-world! parent))))
```

The result is `[8 6]`. The parent has moved on to four. The child still sees three, even though its first read comes *after* the parent write.

## A 60-second mental model

- A **signal** holds an input. Change it with `reset!` or `swap!`.
- A **spin** describes how to compute a value. Here `track` reads the signal, records a dependency, and returns an interval. `iv/get-new` reads its current endpoint. A JVM host can ask for the result with `value`; both hosts can receive it with `value-async`.
- A **task** starts eagerly and runs once. Use `await` inside its body when it needs another result before it can continue.
- A **world** holds the state of those operations. `in-world` selects the child's copy of a handle. Discard a fork when the preview ends.

Build the counter a line at a time, observe its changes, and try the same idea in a callback in [Getting started](docs/getting-started.md). Write a cart with two spins and a one-shot task in [one portable Clojure namespace](docs/portable-spins.md). Follow a dependency from its first read to its removal in [Concepts](docs/concepts.md).

## Use this revision

From a sibling project, use a local checkout with `org.replikativ/spindel {:local/root "../spindel"}`. To reproduce the first qualified beta candidate with the Clojure CLI, pin the commit in `deps.edn`.

```clojure
{:deps {org.replikativ/spindel
        {:git/url "https://github.com/replikativ/spindel.git"
         :git/sha "2339ef307eb0a7ebd833fa52870c9cd105369644"}}}
```

## Built with Spindel

- The [browser examples](examples/README.md) use keyed reactive lists to keep existing DOM nodes as a document or a visible window changes.
- [Foerster](https://github.com/replikativ/foerster/tree/engine-v2) branches an inference particle at a choice and resumes each copy with its own value. Try the [savepoint walkthrough](docs/savepoints.md).
- [Dvergr](https://github.com/replikativ/dvergr/tree/engine-v2) runs agent work in rooms and uses speculative workspaces for evaluation. The [historical workspace guide](docs/historical-workspaces.md) explains how a registered store follows a fork and how its owner observes settlement.

## How do we know the fork saw three?

The [specification](docs/engine-spec.md#what-a-caller-can-observe) defines the cut a fork may see. The [formal model](formal/README.md#runtime-linearizability) proves the two possible orders of a fork racing a write to one signal. The runtime uses shared versioned rows to implement that contract. Its history tests and replay checks compare observations with the model. A proof covering arbitrary concurrent runtime histories remains open. The [fork guide](docs/forking.md) follows the example down to the test and theorem.

[Multiverse Bench](bench/multiverse/README.md) measures fork, evaluation, publication, and cleanup on the JVM. For measurements of reactive updates and task waits on the JVM and Node, see [Performance](docs/performance.md). It gives the workloads, engine revision, comparison with Missionary, and commands to repeat the measurements.

## Documentation

Use the [guide index](docs/README.md) to find a recipe, the [API reference](docs/api-reference.md) to look up an operation, and the [engine overview](docs/engine.md) to trace its implementation. Test and REPL commands are in [Contributing](CLAUDE.md).

Using the earlier context-based API? The [previous runtime guides](https://github.com/replikativ/spindel/blob/2339ef307eb0a7ebd833fa52870c9cd105369644/docs/README.md#previous-runtime-guides) are available at a fixed revision.

## License

Copyright © 2026 Christian Weilbach. Licensed under the [Apache License 2.0](LICENSE).
