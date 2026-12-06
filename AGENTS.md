# Contributing to Spindel engine v2

Start with the [runnable fork example](README.md#engine-v2) and the [engine overview](docs/engine.md). The [specification](docs/engine-spec.md) defines observable behavior. The [memory guide](docs/engine-memory.md) maps it to the runtime representation. The [formal status table](formal/STATUS.md) records each theorem's assumptions and remaining gaps.

## Working with worlds and effects

- Create a world with `core/world` and select it with `core/with-world` while constructing a spin or task. Inside a body, use `await` for a handle and `track` for a signal interval. From a JVM host thread use `core/value`; use `core/value-async` for callback delivery. Blocking reads under a world gate can deadlock.
- The CPS transform follows lexical effect sites. Use `loop` or native `doseq` for sequential suspension. Give a callback that needs to suspend its own transformed body. Ordinary callbacks passed to `map` and `reduce` run as Clojure functions.
- A world serializes its turns. A world executor must run a submitted drainer asynchronously (H2). A synchronous call on a busy world can wait for a future turn. When using a manually driven executor, keep the thread that drives the queue available.
- Use `in-world` to address a fork's copy of an inherited handle. Releasing a world starts cancellation. Use `on-complete` or, on the JVM, `await-complete` when a test or owner needs physical completion. For a task use `on-joined` or `await-joined`.
- Host adapters delivering a partial-CPS continuation must account for its return value. A synchronous delivery can return a thunk to an enclosing trampoline. If the callback site discards return values, drive the continuation there. See `complete-now` in [savepoint.cljc](src/org/replikativ/spindel/savepoint.cljc).
- Treat rows, slots, and epochs as engine internals. Use `world-state` for application state and `diagnostics/census` for retention diagnostics. For a test that inspects several mutable rows, read them under the owning world's gate. Use an observation from that world's commit hook if the witness needs to be read concurrently from another world.

## Implementation entry points

| Area | Start here |
|---|---|
| Public API facade (`sp`) and its name table | [core.cljc](src/org/replikativ/spindel/core.cljc), [impl/cps.clj](src/org/replikativ/spindel/impl/cps.clj) `exports` |
| World operations, gate, scheduler, row transitions, and body macros | [impl/engine.cljc](src/org/replikativ/spindel/impl/engine.cljc) |
| Row layout and family ownership | [impl/rows.cljc](src/org/replikativ/spindel/impl/rows.cljc), [impl/lifetime.cljc](src/org/replikativ/spindel/impl/lifetime.cljc) |
| JVM and JavaScript host facilities | [impl/host.cljc](src/org/replikativ/spindel/impl/host.cljc) |
| Body transformation | [impl/cps.clj](src/org/replikativ/spindel/impl/cps.clj) |
| Sessions, publications, and traces | [savepoint.cljc](src/org/replikativ/spindel/savepoint.cljc), [trace.cljc](src/org/replikativ/spindel/trace.cljc) |
| Queues, streams, fan-out, and combinators | [seq.cljc](src/org/replikativ/spindel/seq.cljc), [pubsub.cljc](src/org/replikativ/spindel/pubsub.cljc), [combinators.cljc](src/org/replikativ/spindel/combinators.cljc) |
| Incremental values and rendering | [incremental.cljc](src/org/replikativ/spindel/incremental.cljc), [dom/render.cljc](src/org/replikativ/spindel/dom/render.cljc) |
| Model transition and runtime projection | [formal/src/spindel/engine.clj](formal/src/spindel/engine.clj), [testing/verify.cljc](test/org/replikativ/spindel/testing/verify.cljc) |

Use `replikativ.logging` for structured logs. Follow existing event keywords and data maps in the relevant namespace.

## REPL and tests

Start a local REPL with `clojure -M`. For nREPL use `clojure -M:repl -m nrepl.cmdline`. Evaluate changes in a fresh world and release it after the probe. Restart the REPL after changing a macro before retesting its callers. Use separate processes when a test depends on a new compiler setting or a clean runtime.

From the repository root:

```sh
clojure -M:test -n org.replikativ.spindel.tests.core-test
clojure -M:test
clojure -J-Dspindel.verify.rule-r=true -M:test
npm ci && bin/run-cljstests
(cd formal && clojure -M:test)
```

The Rule R job checks engine reclamation against the reference live set. Generated replay and the procedures for changing kernel-checked definitions are described in the [formal README](formal/README.md). Performance workloads run on the weekly schedule. For a change to a hot path, run the same harness on the base and candidate with `bin/engine-baseline engine PATH` or `bin/engine-baseline inference PATH`. Compare allocations and repeated samples under comparable load.

For portable tests, use `clojure.test` on the JVM and `cljs.test` on Node. For asynchronous JS work, finish the test in its terminal callback. The [timer tests](test/org/replikativ/spindel/tests/timer_cljc_test.cljc) exercise both immediate and deferred completion. A deterministic regression should force the target interleaving and bound its waits.

## AOT compilation

CPS-transformed nested functions can produce JVM class filenames longer than the filesystem permits. If REPL evaluation succeeds but AOT fails with “File name too long”, split the computation into separately transformed helpers with shorter nesting. The [upstream Clojure issue](https://ask.clojure.org/index.php/3824/clojure-generated-class-names-length-exceed-file-system-limit) describes the limitation.

## Development Approach

### Keep it lean
- Don't create compatibility layers or "make it work somehow".
  When refactoring is needed: analyze, propose options, decide, then
  implement cleanly.
- Don't add error handling, fallbacks, or validation for scenarios
  that can't happen.
- Don't write docs unless explicitly asked. The `docs/` tree is the
  user-facing source; this file is for contributors.
- Three similar lines of code are better than a premature
  abstraction.

### Ask vs proceed

**Ask** when: multiple refactoring approaches exist; a design
decision affects architecture; requirements unclear; trade-offs
between approaches.

**Proceed** when: obvious bug fix; clear implementation following
established patterns; writing tests for existing functionality.

### Commits
Prefer one commit per logical change. Conventional-commits style
(`feat:` / `fix:` / `chore:` / `docs:` / `refactor:`). Don't `--amend`
existing commits unless explicitly asked; create a NEW commit.
