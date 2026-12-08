<picture>
  <source media="(prefers-color-scheme: dark)" srcset="doc/logo/spindel-wordmark-dark.svg">
  <img src="doc/logo/spindel-wordmark-light.svg" alt="Spindel" width="360">
</picture>

[![Clojars Project](https://img.shields.io/clojars/v/org.replikativ/spindel.svg)](https://clojars.org/org.replikativ/spindel)
[![CircleCI](https://circleci.com/gh/replikativ/spindel.svg?style=shield)](https://circleci.com/gh/replikativ/spindel)
[![Slack](https://img.shields.io/badge/slack-join_chat-brightgreen.svg)](https://clojurians.slack.com/archives/CB7GJAN0L)

**Reactive computations you can fork**, for Clojure and ClojureScript.

Clojure gives you values for your data. Spindel gives you values for asynchronous and reactive computation as well:
- A task's result is a value you can await from anywhere, any number of times.
- A cached computation's result changes only when its inputs change.
- A position in a stream reads the same element every time, and any number of readers can share it.
- The state of the whole system is a snapshot you can keep, inspect or fork.

Because nothing hides in mutable state, a fork is just "take this value and continue differently". Spindel gives you that even if you never fork.

**What you get:**
- ⏱️ **[Structured async](docs/combinators.md)**: tasks, `await`, `parallel`, `race`, `timeout` and scopes. A task's children are cancelled with it.
- 🔁 **[Reactive and incremental computations](docs/concepts.md)**: signals hold inputs, and spins derive values from them. A spin re-runs only when what it read has changed, and [incremental collections](docs/incremental.md) pass on just the edits, down to [DOM rendering](examples/README.md) that keeps existing nodes.
- 🌊 **[Streams as values](docs/pubsub.md)**: push streams and lazy pull sequences share one reader model, with Clojure-named sequence functions, transducers and pub/sub. You don't need channels or `mult`.
- 🌿 **[Forks and savepoints](docs/forking.md)**: branch a running world, compare branches, merge one back. Savepoints let you resume a run with different values, which [Foerster](https://github.com/replikativ/foerster) uses for probabilistic inference.
- 🌍 **[One codebase, two hosts](docs/portable-spins.md)**: the same `.cljc` runs on the JVM and in JavaScript.
- 📐 **[Specified and checked](docs/engine-spec.md)**: a written contract, a kernel-checked [formal model](formal/README.md), and replay tests that compare the runtime with the model.

## A 60-second mental model

Everything is under one namespace, `org.replikativ.spindel.core`. The examples refer its core vocabulary directly and alias the namespace as `sp` for the sequence functions that share names with `clojure.core`.

- A **task** starts at once and runs once. Inside its body, `await` waits for another result without blocking a thread.
- A **signal** holds an input; change it with `write!`. A **spin** describes how to compute a value from signals: `track` reads a signal and records the dependency. On the JVM, read a result with `value`. On either host, receive it with `value-async`, or follow it with `observe!`.
- A **position** is a point in a stream. `(await p)` gives `[value next-position]`, or `nil` at the end. Reading consumes nothing.
- A **world** holds all of this. A program with one world sets it once with `set-default-world!`. `fork!` branches a world, `in-world` selects a branch's copy of a handle, and `release-world!` or `merge!` ends the branch. With several worlds, `with-world` selects one for the code inside it.

## Tasks

Start a REPL with `clojure -M` in a checkout and evaluate the examples in order. They share one world, the default, released at the end:

```clojure
(ns example
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! fork! in-world
                     task await sleep race timeout value
                     signal write! spin track observe!
                     stream position append! close!]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def w (world))
(set-default-world! w)
```

`await` is Spindel's, so the namespace excludes `clojure.core/await` (for agents). Everything created at top level now lands in `w`.

Tasks wait without blocking a thread, and their children are cancelled with them:

```clojure
(let [slow (task (sleep 200) :slow)
      fast (task (sleep 10) :fast)]
  (value (task [(await (race slow fast))
                (await (timeout slow 50 :timed-out))])))
;; => [:fast :timed-out]
```

`race` settles with the first result, and `timeout` gives up on `slow` after 50 ms. A task's result is a value: await it from any number of tasks and each sees the same result.

## Spins

A spin is a cached computation, Spindel's core abstraction and the reason for its name. It re-runs only when a signal it tracked has changed. Follow it with `observe!`, which calls you back with each new result, like an effect in Solid or a watch in Reagent:

```clojure
(def counter (signal 3))
(def doubled (spin (* 2 (iv/get-new (track counter)))))

(def seen (atom []))
(def stop (observe! doubled (fn [v _] (swap! seen conj v))))
(write! counter 4)
(write! counter 5)
@seen
;; => [6 8 10]
```

A spin nobody observes is lazy: a write only marks it stale, and it computes again when you next read it with `value`:

```clojure
(stop)
(write! counter 6)
(value doubled)
;; => 12
```

A re-run does not start the body from the top. It resumes the body where it read the changed signal, so the work before that `track` is done once.

`track` returns an interval: the old value, the new value and, when known, the edits between them. `iv/get-new` reads the new value. [Incremental collections](docs/incremental.md) such as `imap`, `ifilter` and `ireduce` use the edits to update their result instead of recomputing it, and the [browser examples](examples/README.md) render those edits as DOM updates.

## Streams and combinators

A stream position is a value. Read it twice and you get the same elements. No reader takes anything away from another:

```clojure
(let [events (stream)
      head   (position events)]
  (doseq [i (range 10)] (append! events i))
  (close! events)
  [(value (sp/into [] (sp/take 3 (sp/filter even? head))))
   (value (sp/reduce + 0 head))
   (value (sp/into [] (sp/take 3 head)))])
;; => [[0 2 4] 45 [0 1 2]]
```

The sequence functions have their Clojure names and also accept plain collections. Their one-argument forms are transducers, composed with `sp/comp`.

A stream is the producer: `append!` and `close!` change it. What it produces are positions. A position names one point of the stream, and once its element is there, every read of it gives the same element and the next position. Keep it in a map, pass it to other tasks, read it again:

```clojure
(let [events (stream)
      start  (position events)]
  (doseq [x [:a :b :c]] (append! events x))
  (close! events)
  (let [[x after-x] (value (task (await start)))
        saved {:start start :after-first after-x}]
    [x
     (value (sp/into [] (:after-first saved)))
     (value (sp/into [] (:start saved)))]))
;; => [:a [:b :c] [:a :b :c]]
```

Two handles of the same position in the same world are `=` and hash alike. A fork sees each stream as it was at the fork; from there each world's stream grows on its own, so a position that was still the tail at the fork can receive different elements in parent and child. Positions belong to their world: after `release-world!` they can no longer be read.

The full toolbox, all in `org.replikativ.spindel.core`:

| Area | Operations |
|---|---|
| Tasks | `task`, `await`, `await-all`, `await-any`, `sleep`, `with-scope`, `deferred`/`deliver!`, `mailbox`/`post!`/`take!`, `semaphore`/`acquire!` |
| Concurrency ([guide](docs/combinators.md)) | `parallel`, `race`, `timeout`, `timer`, `attempt`/`absolve`, `blocking` |
| State and derivation | `signal`, `write!`, `spin`, `track`, `accumulate`, `atom`, `observe!`, `value`, `value-async` |
| Sequences | `aseq`, `stream`/`append!`/`close!`/`position`, `from-coll`, `map`, `filter`, `keep`, `mapcat`, `take`, `drop`, `take-while`, `partition-all`, `dedupe`, `reductions`, `concat`, `merge`, `latest`, `take-latest`, `reduce`, `into`, `sequence`, `transduce`, `comp`, `cat` |
| Pub/sub ([guide](docs/pubsub.md)) | `pub`, `sub` |
| Incremental ([guide](docs/incremental.md), `spindel.incremental`) | `imap`, `ifilter`, `ireduce`, `islice`, deltaable vector, map and set |
| Worlds ([guide](docs/forking.md)) | `world`, `set-default-world!`, `with-world`, `fork!`, `in-world`, `merge!`, `release-world!`, savepoints ([guide](docs/savepoints.md)) |

## Forks

The input is a counter, and the derived value is twice the counter. Predict the two numbers before you evaluate it:

```clojure
(let [counter (signal 3)
      doubled (spin (* 2 (iv/get-new (track counter))))
      child   (fork! w)]
  (try
    (write! counter 4)
    [(value doubled) (value (in-world child doubled))]
    (finally (release-world! child))))
;; => [8 6]
```

The parent has moved on to four. The child still sees three, even though its first read comes *after* the parent write.

When you are done, `(release-world! w)` ends everything the world still runs. Code that uses several worlds at once selects one with `(with-world w …)`; the default only applies where nothing else selects a world, so a callback of a fork still creates in that fork.

### Forks in practice

Suppose an editor shows a document and its word count. You want to preview a change, keep editing the original, and compare the two. Copying the document is easy. But what happens to the computation that derives the word count? Which edits should invalidate its cached result? And who owns the work if you close the preview?

Spindel puts the inputs, computations and their dependencies in a world. Fork the world, and the preview starts from a committed snapshot. Each branch can then change its inputs, recompute what it needs, and release the work it owns.

[![Recorded JVM benchmark showing completed candidates per second, live children, used heap, and GC activity](bench/multiverse/sample/showcase.gif)](bench/multiverse/README.md#adopt-one-candidate)

In this run, each round forked 256 five-signal worlds, evaluated a gate schedule in each, adopted one schedule, and waited for all children to close. The JVM settled 768,000 candidates in 57.6 seconds. See [Multiverse Bench](bench/multiverse/README.md#adopt-one-candidate) for the workload, the recording and how to reproduce it.

### How do we know the fork saw three?

- **The contract.** The [specification](docs/engine-spec.md#what-a-caller-can-observe) defines the cut a fork may see.
- **The proof.** The [formal model](formal/README.md#runtime-linearizability) proves the two possible orders of a fork racing a write to one signal.
- **The runtime.** It implements that contract with shared versioned rows, and its history tests and replay checks compare observations with the model.
- **What's open.** A proof covering arbitrary concurrent runtime histories is still open.

The [fork guide](docs/forking.md) follows the example down to the test and the theorem.

## Why values?

Clojure's async libraries each pick a different model:
- **core.async** gives you *places*. A channel is a queue: taking from it consumes, and readers compete for elements. Fan-out takes a `mult` and its buffers.
- **Missionary** gives you *descriptions*. A task or a flow is an immutable recipe for a process. Running it starts a process, and sharing one run between consumers is something you set up explicitly.
- **Spindel** gives you *values of the computation itself*:
  - a task's result can be awaited by anyone;
  - a spin's result is cached and tracked;
  - a stream position can be shared and re-read;
  - the world's state is a snapshot.

This is Rich Hickey's model of identity, state and value, applied to asynchrony. A world is the identity, its committed states are values, and time is the succession of those values. Forking follows from it: take a value and continue differently.

[Performance](docs/performance.md) compares reactive updates and task waits with Missionary on the JVM and Node.

## Use it

Add the latest version from [Clojars](https://clojars.org/org.replikativ/spindel) (see the badge above) to your `deps.edn`. To work against a local checkout, use `org.replikativ/spindel {:local/root "../spindel"}`.

## Built with Spindel

- The [browser examples](examples/README.md) use keyed reactive lists to keep existing DOM nodes as a document or a visible window changes.
- [Foerster](https://github.com/replikativ/foerster) branches an inference particle at a choice and resumes each copy with its own value. Try the [savepoint walkthrough](docs/savepoints.md).
- **[SaltRim](https://saltrim.michelada.uno)** ([source](https://github.com/michelada-uno/saltrim)), a collaborative spreadsheet: formulas recompute reactively through Spindel's dependency graph, and a sheet can be branched and merged like a git repository. Built on Spindel 0.1.
- **[CIID, the Cuba–Ireland Immigration Database](https://gisellegonzalezgarcia.github.io/ciid/)**, an interactive web application over immigration records, with Datahike running in the browser. Built on Spindel 0.1.
- [Dvergr](https://github.com/replikativ/dvergr) runs agent work in rooms and uses speculative workspaces for evaluation. The [historical workspace guide](docs/historical-workspaces.md) explains how a registered store follows a fork, and how its owner observes settlement.

## Documentation

- **Find a recipe:** the [guide index](docs/README.md). Start with [Getting started](docs/getting-started.md), then [Concepts](docs/concepts.md).
- **Look up an operation:** the [API reference](docs/api-reference.md).
- **Trace the implementation:** the [engine overview](docs/engine.md).
- **Run tests and a REPL:** [Contributing](CLAUDE.md).

Porting from 0.1? The [porting guide](docs/porting-from-0.1.md) walks through the changes with examples. The [previous runtime guides](https://github.com/replikativ/spindel/blob/2339ef307eb0a7ebd833fa52870c9cd105369644/docs/README.md#previous-runtime-guides) are available at a fixed revision.

## License

Copyright © 2026 Christian Weilbach. Licensed under the [Apache License 2.0](LICENSE).
