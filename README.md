# Spindel

[![Clojars Project](https://img.shields.io/clojars/v/org.replikativ/spindel.svg)](https://clojars.org/org.replikativ/spindel)
[![CircleCI](https://circleci.com/gh/replikativ/spindel.svg?style=shield)](https://circleci.com/gh/replikativ/spindel)
[![Slack](https://img.shields.io/badge/slack-join_chat-brightgreen.svg)](https://clojurians.slack.com/archives/CB7GJAN0L)

## Engine v2

Spindel runs reactive computations in worlds. A fork sees the parent at one committed instant and can continue independently. From a checkout of the `engine-v2` branch, start a JVM REPL with `clojure -M` and evaluate the following expression.

```clojure
(require '[org.replikativ.spindel.core :as s :refer [spin track]]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [parent (s/world)]
  (try
    (binding [s/*world* parent]
      (let [counter (s/signal 3)
            doubled (spin (* 2 (iv/get-new (track counter))))
            child (s/fork! parent)]
        (try
          (s/write! counter 4)
          [(s/value doubled) (s/value (s/in-world child doubled))]
          (finally (s/discard! child)))))
    (finally (s/release-world! parent))))
```

The result is `[8 6]`. The parent reads the updated counter. The child reads the counter as it stood when the fork was created, even though its first read happens after the write. Within a spin, `track` records a dependency on the signal and returns the interval at that effect site. From host code, `value` demands the result and `in-world` selects which world's copy to read.

- [Engine overview](docs/engine.md) explains worlds, edges, scheduling, and reclamation.
- [Engine specification](docs/engine-spec.md) defines observable ordering, fork, and savepoint behavior.
- [Memory representation](docs/engine-memory.md) describes how the runtime stores versions.
- [Formal model](formal/README.md) and [proof status](formal/STATUS.md) describe the theorems, their assumptions, and the scope of engine replay.

## Use this revision

From a sibling project, use a local checkout with `org.replikativ/spindel {:local/root "../spindel"}`. To reproduce the first qualified beta candidate with the Clojure CLI, pin the commit in `deps.edn`.

```clojure
{:deps {org.replikativ/spindel
        {:git/url "https://github.com/replikativ/spindel.git"
         :git/sha "2339ef307eb0a7ebd833fa52870c9cd105369644"}}}
```

## Where to go next

- Build a computation and observe its updates in [Getting started](docs/getting-started.md). Use the [documentation index](docs/README.md) for the feature guides.
- Try the [browser examples](examples/README.md) for keyed rendering, a virtual list, and editor state.
- [Foerster](https://github.com/replikativ/foerster/tree/engine-v2) uses savepoints and forked worlds for probabilistic inference. [Dvergr](https://github.com/replikativ/dvergr/tree/engine-v2) uses worlds for room lifetimes and speculative runs.
- Run the JVM suite with `clojure -M:test`. Contributor commands and implementation entry points are in [CLAUDE.md](CLAUDE.md).

Applications using `create-execution-context` or `fork-context` can consult the [previous runtime manual](https://github.com/replikativ/spindel/blob/2339ef307eb0a7ebd833fa52870c9cd105369644/README.md#why-spindel).

## License

Copyright © 2026 Christian Weilbach. Licensed under the [Apache License 2.0](LICENSE).
