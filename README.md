# Spindel

[![Clojars Project](https://img.shields.io/clojars/v/org.replikativ/spindel.svg)](https://clojars.org/org.replikativ/spindel)
[![CircleCI](https://circleci.com/gh/replikativ/spindel.svg?style=shield)](https://circleci.com/gh/replikativ/spindel)
[![Slack](https://img.shields.io/badge/slack-join_chat-brightgreen.svg)](https://clojurians.slack.com/archives/CB7GJAN0L)

**Reactive computations you can fork**, for Clojure and ClojureScript.

Clojure gives you values for your data. Spindel gives you values for asynchronous and reactive computation as well:
- A cached computation's result changes only when its inputs change.
- A position in a stream reads the same element every time, and any number of readers can share it.
- The state of the whole system is a snapshot you can keep, inspect or fork.

Because nothing hides in mutable state, a fork is just "take this value and continue differently". Spindel gives you that even if you never fork.

**What you get:**
- 🔁 **[Reactive computations](docs/concepts.md)**: signals hold inputs, and spins derive values from them. A spin re-runs only when what it read has changed.
- ⏱️ **[Structured async](docs/combinators.md)**: tasks, `await`, `parallel`, `race`, `timeout`, `debounce`, `throttle` and scopes. A task's children are cancelled with it.
- 🌊 **[Streams as values](docs/pubsub.md)**: push streams and lazy pull sequences share one reader model. They come with sequence combinators and pub/sub; you don't need channels or `mult`.
- 🌿 **[Forks and savepoints](docs/forking.md)**: branch a running world, compare branches, merge one back. Savepoints let you resume a run with different values, which [Foerster](https://github.com/replikativ/foerster/tree/engine-v2) uses for probabilistic inference.
- 📈 **[Incremental collections](docs/incremental.md) and [DOM rendering](examples/README.md)**: delta-tracking vectors, maps and sets, and keyed lists that keep existing DOM nodes.
- 🌍 **[One codebase, two hosts](docs/portable-spins.md)**: the same `.cljc` runs on the JVM and in JavaScript.
- 📐 **[Specified and checked](docs/engine-spec.md)**: a written contract, a kernel-checked [formal model](formal/README.md), and replay tests that compare the runtime with the model.

## Try it

From an `engine-v2` checkout, run `clojure -M`. The input is a counter, and the derived value is twice the counter. Predict the two numbers before you evaluate it:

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

- A **signal** holds an input. Change it with `write!`, `reset!` or `swap!`.
- A **spin** describes how to compute a value. `track` reads a signal, records the dependency, and returns an interval; `iv/get-new` reads its current end. On the JVM, read the result with `value`. On either host, receive it with `value-async`, or follow it with `observe!`.
- A **task** starts at once and runs once. Inside its body, `await` waits for another result without blocking a thread.
- A **position** is a point in a stream. `(await p)` gives `[value next-position]`, or `nil` at the end. Reading consumes nothing.
- A **world** holds all of this. `fork!` branches it, `in-world` selects a branch's copy of a handle, and `discard!` or `merge!` ends the branch.

## What's in the box

**Tasks wait without blocking, and their children are cancelled with them.**

```clojure
(require '[org.replikativ.spindel.core :as s :refer [task await sleep]]
         '[org.replikativ.spindel.combinators :as c])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [slow (task (sleep 200) :slow)
            fast (task (sleep 10) :fast)]
        (s/value (task [(await (c/race slow fast))
                        (await (c/timeout slow 50 :timed-out))]))))
    (finally (s/release-world! w))))
;; => [:fast :timed-out]
```

**A stream position is a value.** Read it twice and you get the same elements. No reader takes anything away from another.

```clojure
(require '[org.replikativ.spindel.seq :as sq])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [events (s/stream)
            head   (s/position events)]
        (doseq [i (range 10)] (s/append! events i))
        (s/close! events)
        [(s/value (sq/into [] (sq/take 3 (sq/afilter even? head))))
         (s/value (sq/reduce + 0 head))
         (s/value (sq/into [] (sq/take 3 head)))]))
    (finally (s/release-world! w))))
;; => [[0 2 4] 45 [0 1 2]]
```

The full toolbox:

| Area | Operations |
|---|---|
| State and derivation | `signal`, `spin`, `track`, `atom`, `observe!`, `value`, `value-async` |
| Tasks | `task`, `await`, `await-all`, `await-any`, `sleep`, `with-scope`, `deferred`/`deliver!`, `mailbox`/`post!`/`take!`, `semaphore`/`acquire!` |
| Concurrency ([guide](docs/combinators.md)) | `parallel`, `race`, `timeout`, `timer`, `attempt`/`absolve`, `blocking` |
| Time | `debounce`, `throttle`, `sample`, `relieve`, `accumulate` |
| Sequences (`spindel.seq`) | `aseq`, `stream`/`append!`/`close!`/`position`, `from-coll`, `amap`, `afilter`, `akeep`, `amapcat`, `take`, `drop`, `take-while`, `partition-all`, `dedupe`, `scan`, `concat`, `merge`, `latest`, `take-latest`, `reduce`, `into` |
| Pub/sub ([guide](docs/pubsub.md)) | `pub`, `sub` |
| Incremental ([guide](docs/incremental.md)) | `imap`, `ifilter`, `ireduce`, `islice`, deltaable vector, map and set |
| Worlds ([guide](docs/forking.md)) | `world`, `fork!`, `in-world`, `merge!`, `discard!`, `release-world!`, savepoints ([guide](docs/savepoints.md)) |

## Why values?

Clojure's async libraries each pick a different model:
- **core.async** gives you *places*. A channel is a queue: taking from it consumes, and readers compete for elements. Fan-out takes a `mult` and its buffers.
- **Missionary** gives you *descriptions*. A task or a flow is an immutable recipe for a process. Running it starts a process, and sharing one run between consumers is something you set up explicitly.
- **Spindel** gives you *values of the computation itself*:
  - a spin's result is cached and tracked;
  - a stream position can be shared and re-read;
  - the world's state is a snapshot.

This is Rich Hickey's model of identity, state and value, applied to asynchrony. A world is the identity, its committed states are values, and time is the succession of those values. Forking follows from it: take a value and continue differently.

[Performance](docs/performance.md) compares reactive updates and task waits with Missionary on the JVM and Node.

## Forks in practice

Suppose an editor shows a document and its word count. You want to preview a change, keep editing the original, and compare the two. Copying the document is easy. But what happens to the computation that derives the word count? Which edits should invalidate its cached result? And who owns the work if you close the preview?

Spindel puts the inputs, computations and their dependencies in a world. Fork the world, and the preview starts from a committed snapshot. Each branch can then change its inputs, recompute what it needs, and release the work it owns.

[![Recorded JVM benchmark showing completed candidates per second, live children, used heap, and GC activity](bench/multiverse/sample/showcase.gif)](bench/multiverse/README.md#adopt-one-candidate)

In this run, each round forked 256 five-signal worlds, evaluated a gate schedule in each, adopted one schedule, and waited for all children to close. The JVM settled 768,000 candidates in 57.6 seconds. See [Multiverse Bench](bench/multiverse/README.md#adopt-one-candidate) for the workload, the recording and how to reproduce it.

## How do we know the fork saw three?

- **The contract.** The [specification](docs/engine-spec.md#what-a-caller-can-observe) defines the cut a fork may see.
- **The proof.** The [formal model](formal/README.md#runtime-linearizability) proves the two possible orders of a fork racing a write to one signal.
- **The runtime.** It implements that contract with shared versioned rows, and its history tests and replay checks compare observations with the model.
- **What's open.** A proof covering arbitrary concurrent runtime histories is still open.

The [fork guide](docs/forking.md) follows the example down to the test and the theorem.

## Use this revision

From a sibling project, use a local checkout with `org.replikativ/spindel {:local/root "../spindel"}`. To reproduce the first qualified beta candidate with the Clojure CLI, pin the commit in `deps.edn`:

```clojure
{:deps {org.replikativ/spindel
        {:git/url "https://github.com/replikativ/spindel.git"
         :git/sha "2339ef307eb0a7ebd833fa52870c9cd105369644"}}}
```

## Built with Spindel

- The [browser examples](examples/README.md) use keyed reactive lists to keep existing DOM nodes as a document or a visible window changes.
- [Foerster](https://github.com/replikativ/foerster/tree/engine-v2) branches an inference particle at a choice and resumes each copy with its own value. Try the [savepoint walkthrough](docs/savepoints.md).
- [Dvergr](https://github.com/replikativ/dvergr/tree/engine-v2) runs agent work in rooms and uses speculative workspaces for evaluation. The [historical workspace guide](docs/historical-workspaces.md) explains how a registered store follows a fork, and how its owner observes settlement.

## Documentation

- **Find a recipe:** the [guide index](docs/README.md). Start with [Getting started](docs/getting-started.md), then [Concepts](docs/concepts.md).
- **Look up an operation:** the [API reference](docs/api-reference.md).
- **Trace the implementation:** the [engine overview](docs/engine.md).
- **Run tests and a REPL:** [Contributing](CLAUDE.md).

Using the earlier context-based API? The [previous runtime guides](https://github.com/replikativ/spindel/blob/2339ef307eb0a7ebd833fa52870c9cd105369644/docs/README.md#previous-runtime-guides) are available at a fixed revision.

## License

Copyright © 2026 Christian Weilbach. Licensed under the [Apache License 2.0](LICENSE).
