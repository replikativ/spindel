<picture>
  <source media="(prefers-color-scheme: dark)" srcset="doc/logo/spindel-wordmark-dark.svg">
  <img src="doc/logo/spindel-wordmark-light.svg" alt="Spindel" width="360">
</picture>

[![Clojars Project](https://img.shields.io/clojars/v/org.replikativ/spindel.svg)](https://clojars.org/org.replikativ/spindel)
[![CircleCI](https://circleci.com/gh/replikativ/spindel.svg?style=shield)](https://circleci.com/gh/replikativ/spindel)
[![Slack](https://img.shields.io/badge/slack-join_chat-brightgreen.svg)](https://clojurians.slack.com/archives/CB7GJAN0L)

**Reactive computations you can fork**, for Clojure, ClojureScript, Jolt and SCI.

What happens if you fork a program while a task is waiting for input?
In Spindel you can give it two different answers and keep both results.
Try this after the [REPL setup](#-getting-started).

```clojure
(let [input  (deferred)
      result (task (* 2 (await input)))
      child  (fork! w)]
  (try
    (deliver! input 21)
    (deliver! (in-world child input) 10)
    [@result @(in-world child result)]
    (finally (release-world! child))))
;; => [42 20]
```

```mermaid
flowchart LR
    W["Task waiting for input"] --> F{"fork!"}
    F --> P["Parent receives 21"] --> A["Result 42"]
    F --> C["Child receives 10"] --> B["Result 20"]
```

A **world** holds the inputs, computations and suspended work of your program.
`fork!` takes a snapshot. Each world continues independently from that point.
`in-world` gives you the child's copy of a handle.

## 🚀 Getting started

Add [Spindel from Clojars](https://clojars.org/org.replikativ/spindel) to
`deps.edn`, or use `org.replikativ/spindel {:local/root "../spindel"}` for a
local checkout. To try the examples on the JVM, start `clojure -M` in this
repository and evaluate this setup first.

```clojure
(ns example
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! fork! in-world
                     deferred deliver! task await sleep
                     signal spin track stream position append! close!
                     mailbox put! take!]]))

(def w (world))
(set-default-world! w)
```

The default world owns what you create at the REPL. Spindel's `await`
shares a name with Clojure's operation on agents, hence the exclusion.

Spindel supports:

- **Clojure** on the JVM.
- **ClojureScript**, compiled with the standard compiler or shadow-cljs, or
  with [Clojurific](docs/getting-started.md#compile-with-clojurific) to
  native ES modules. See [Writing spins in Clojure and ClojureScript](docs/portable-spins.md).
- **[Jolt](docs/getting-started.md#try-the-fork-on-jolt)**, Clojure on
  Chez Scheme, without a JVM.
- **SCI**: scripts can create tasks and spins in a world your application
  manages. See [Embedding Spindel in SCI](docs/sci-integration.md).

## ⏱️ Structured concurrency

A **task** starts immediately and runs once. Inside a task, `await` suspends
the computation until its input arrives. The thread stays free.

```clojure
(let [a (task (sleep 10) 20)
      b (task (sleep 20) 22)]
  @(task (+ (await a) (await b))))
;; => 42
```

At the JVM REPL, `@result` waits on the calling thread, like dereferencing a
future. Inside a task or spin, use `(await result)`. In ClojureScript,
use `(sp/value-async result (fn [v error?] ...))` at the host boundary.
See [Writing portable spins](docs/portable-spins.md) for a complete example.

A task owns its children. Cancelling it also cancels them. The
[combinators](docs/combinators.md) let you wait for several results,
race alternatives or set a timeout.

## 🔄 Reactive computation

A **signal** holds an input. A **spin** caches a computation.
`track` reads the input and records the dependency, so a later read of
`doubled` knows when to recompute.

```clojure
(def counter (signal 3))
(def doubled (spin (* 2 (:new (track counter)))))

@doubled
;; => 6
(reset! counter 4)
@doubled
;; => 8
```

Why `:new`? A tracked read gives you an **interval**. When you need the
previous value and the edits too, destructure the same read.

```clojure
(def changes
  (spin
    (let [{:keys [old new deltas]} (track counter)]
      {:from old :to new :edits deltas})))
```

Use [`observe!`](docs/getting-started.md#keep-the-result-under-observation)
to follow a spin over time. [Incremental collections](docs/incremental.md)
can use the edits to update just the affected results.

## 🌊 Streams as values

Take a position at the current tail of a stream. Like the head of a lazy
sequence, that position can be passed around and read again.

```clojure
(let [events (stream)
      head   (position events)]
  (doseq [i (range 10)] (append! events i))
  (close! events)
  [@(sp/into [] (sp/take 3 (sp/filter even? head)))
   @(sp/reduce + 0 head)
   @(sp/into [] (sp/take 3 head))])
;; => [[0 2 4] 45 [0 1 2]]
```

Inside a task, `(await head)` waits for an element and gives you
`[element next-position]`, or `nil` at the end. Every reader can follow
the same chain. [Pub/sub](docs/pubsub.md) shows how to share it by topic.

## 📬 Communication and backpressure

Use a **mailbox** to give each job to one worker. By default a send
and a receive meet directly. A task calling `put!` waits until a receiver
is ready. Use `(mailbox {:capacity 1})` to let one job wait in a buffer.

```clojure
(let [jobs   (mailbox)
      sender (task (put! jobs :build))
      worker (task (take! jobs))]
  [@sender @worker])
;; => [true :build]
```

Use a **stream** when several readers need the same values. By default a
producer can run 32 elements ahead of the furthest reader. A task calling
`append!` then waits for a read to make room. Earlier positions still work.
Use `(stream {:capacity 1})` for tighter pacing. To let the slowest
subscriber set the pace, use `(stream {:backpressure :subscribers})`.
Start each participating reader with `(subscribe s)`. A passive reader
can still use `(position s)` for a preview or replay.

See [Backpressure](docs/backpressure.md) for atomic mailbox selection,
host-side writes with `offer!` and `submit!`, and what limits memory use.

## 🌿 Forking running computations

Suppose you want to preview a change to the counter without disturbing
the live result. Fork the world and change only the child's input.

```clojure
(let [child (fork! w)]
  (try
    (reset! (in-world child counter) 9)
    [@doubled @(in-world child doubled)]
    (finally (release-world! child))))
;; => [8 18]
```

The child inherits the inputs and dependencies at the fork. You can
[merge selected changes](docs/forking.md) or release the child.
[Savepoints](docs/savepoints.md) let you resume a running task at a
particular choice.

When you're done with the examples, release the parent too.

```clojure
(release-world! w)
(set-default-world! nil)
```

[![Recorded JVM benchmark showing completed candidates per second, live children, used heap, and GC activity](bench/multiverse/sample/showcase.gif)](bench/multiverse/README.md#adopt-one-candidate)

In this run, each round forked 256 five-signal worlds, evaluated a gate schedule in each, adopted one schedule, and waited for all children to close. The JVM settled 768,000 candidates in 57.6 seconds. See [Multiverse Bench](bench/multiverse/README.md#adopt-one-candidate) for the workload, the recording and how to reproduce it.

## 📐 How it works

A world has an identity. Its state changes through a sequence of commits.
A fork starts a new sequence at one of those committed states. If a write
races a fork, the child inherits whichever value was current at the cut,
even if it reads much later.

The [guarantees](docs/guarantees.md) explain what callers can observe.
The [specification](docs/engine-spec.md) defines the rules.
The [formal model](formal/README.md) proves properties such as the two
possible orders of a fork racing a single signal write. Replay tests check
recorded runtime transitions against the model. A general proof for
arbitrary concurrent runtime histories remains open.

## Built with Spindel

- The [browser examples](examples/README.md) use keyed reactive lists to keep existing DOM nodes as a document or a visible window changes.
- [Foerster](https://github.com/replikativ/foerster) branches an inference particle at a choice and resumes each copy with its own value. Try the [savepoint walkthrough](docs/savepoints.md).
- **[SaltRim](https://saltrim.michelada.uno)** ([source](https://github.com/michelada-uno/saltrim)), a collaborative spreadsheet: formulas recompute reactively through Spindel's dependency graph, and a sheet can be branched and merged like a git repository. Built on Spindel 0.1.
- **[CIID, the Cuba–Ireland Immigration Database](https://gisellegonzalezgarcia.github.io/ciid/)**, an interactive web application over immigration records, with Datahike running in the browser. Built on Spindel 0.1.
- [Dvergr](https://github.com/replikativ/dvergr) runs agent work in rooms and uses speculative workspaces for evaluation. The [historical workspace guide](docs/historical-workspaces.md) explains how a registered store follows a fork, and how its owner observes settlement.

## Documentation

- [Getting started](docs/getting-started.md) · [Concepts](docs/concepts.md) · [Guide index](docs/README.md)
- [API reference](docs/api-reference.md) · [Porting from 0.1](docs/porting-from-0.1.md)
- [Engine overview](docs/engine.md) · [Performance](docs/performance.md) · [Contributing](CLAUDE.md)

## License

Copyright © 2026 Christian Weilbach. Licensed under the [Apache License 2.0](LICENSE).
