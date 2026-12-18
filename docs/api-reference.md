# API reference

The public API is one namespace, `org.replikativ.spindel.core`. The guides refer the names they use and keep the alias `sp` for the rest:

```clojure
;; no-check
(ns my.app
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! signal spin task await track]]))
```

It covers worlds, reactive computation and suspension, sequences, combinators and pub/sub. Several of its names (`map`, `filter`, `take`, `reduce`, `into`, `merge`, `comp`, `atom`, …) shadow `clojure.core`, so call those through the alias rather than `:refer :all`; `await` is used often enough that the guides exclude `clojure.core/await` and refer it. Its functions are the implementation's own and its macros forward to the implementation's, so `sp/spin` compiles exactly as the engine's `spin` does. The docstrings give complete arities. Other namespaces below are relative to `org.replikativ.spindel`.

Values returned by `sp` and library functions are opaque unless this reference lists their keys. Do not store engine internals reached by reflection or interop; their identity can keep storage alive.

## Worlds and host access

| API in `sp` | Use |
|---|---|
| `world`, `with-world`, `current-world` | Create a world, select it for host-side creation (`(with-world w body…)`), or get the effective current world. The world var itself is not part of the API. |
| `set-default-world!` | For programs with one world: `(set-default-world! (world))` once at startup, then create at top level without `with-world`. It is the last choice of `current-world`, after a running body's world, `with-world` and the world whose callback is running. `nil` clears it; releasing it is yours. |
| `fork!`, `in-world` | Fork a world at a committed cut and obtain aliases for inherited handles. |
| `world-ref`, `resolve-ref` | Store a world-neutral reference and resolve it in a world that can see the referenced object. A ref taken while its object exists compares `=` to every such ref of it, also through a fork's alias; one taken before the object's creation committed equals only itself and resolves only in the creating world. A failed resolution (`resolve-ref`, `in-world`) reports, in this order, another family or lineage (`:lineage`), then a released world or a refused creation (`::released`). |
| `seal!`, `unseal!`, `diff`, `merge!` | Seal a branch, inspect changes and adopt inherited signal writes from a mergeable child. |
| `release-world!`, `on-complete` | Request release of a world or fork (returns nil), or observe completion after its cleanup and dependent world shutdown. Rows left are reported by `diagnostics/census`. An `on-complete` callback runs after the gate on the unlocking thread; it must not wait for a host thread to make progress, but may wait for engine progress (engine spec §5.0, callback threads). |
| `host-call!`, `send-world!` | Run a host item and get its result, or enqueue one without waiting. Use `send-world!` to enqueue into another world from a body or callback. |
| `world-state`, `swap-world!`, `get-in-world`, `assoc-in-world!`, `update-in-world!` | Read or update an application's forked world metadata outside the reactive graph. |

See [engine source](../src/org/replikativ/spindel/impl/engine.cljc) and [Forking](forking.md).

## Computation and synchronization

| API in `sp` | Use |
|---|---|
| `spin`, `rerun!` | Declare a cached reactive computation or invalidate it explicitly. |
| `task`, `task-with`, `with-scope` | Start an eager one-shot task, optionally with options, or give child tasks a lexical lifetime. |
| `cancel-task!`, `on-joined`, `await-joined` | Request task cancellation or wait for retirement. `await-joined` is JVM host-only. |
| `signal` | Create a reactive source. Use Clojure's `reset!` to replace its value or `swap!` to update it. |
| `write!`, `swap-deltas!` | Replace a signal's value and report the command status, or update its value with explicit deltas. |
| `value`, `value-async`, `observe!` | Demand a result at the host boundary. On the JVM `@h` is `(value h)`. Both block. Use `(value h timeout-ms fallback)` for a timeout. `value-async` calls `(cb value err?)` once. `observe!` subscribes for updates with the same callback shape. Both callback APIs return withdrawal functions. Their callbacks run under the world's gate and must not block (engine spec §5.0, callback threads). |
| `pin!`, `unpin!`, `release!` | Add or remove explicit retention for a row, or release a handle. |
| `deferred`, `deliver!` | Settle a one-shot result that a body can await. |
| `mailbox`, `post!`, `take!` | FIFO delivery to one receiver. `(mailbox {:capacity n})` bounds the buffer. Zero (the default) requires rendezvous. `post!` attempts once. `take!` is a body effect. |
| `offer!`, `submit!`, `on-receipt` | Host writes to mailboxes or streams. `offer!` decides immediately or returns `:busy`. `submit!` returns a receipt for one attempt. Poll with `@receipt` or register `(on-receipt receipt (fn [outcome failed?] ...))`. See [Backpressure](backpressure.md). |
| `semaphore`, `release-permit!`, `acquire!` | Manage permits. `acquire!` is a body effect. |
| `atom` | Use Clojure atom operations on per-world application state. |

On both Clojure and ClojureScript, `reset!` on a signal or cell returns the supplied value, even if the write is queued. A refusal decided during the call throws its condition (`::sp/released`, `::sp/sealed`, `::sp/closed`, or `::sp/invalid` with `:reason` `:lineage`, `:unbound`, `:removed` or `:kind`, the operation as `:op`, the row as `:row` and, with verification on, the probe's `:evidence`). A later refusal of a queued write appears in the journal.

Use `sp/write!` to get the command status. It follows the same contract as `post!`, `deliver!`, host `append!`, `close!`, `rerun!`, `release-permit!`, `detach!` and `activate!`. Admission errors (a released handle or world, a sealed world, the wrong kind on a bound handle, or `::sp/invalid` with reason `:lineage` for a handle of another family) throw before submission. Otherwise `true` means the item committed during the call, `false` means it was refused during the call without a state change, and `nil` means it was submitted and the call observed no decision. A second `deliver!`, a release at the maximum, or an append to a closed stream can return `false`. A command can also return `false` if the handle was released or failed the lineage check by the time the item ran. Never resubmit on `nil`. To learn the outcome, issue the command from an item of the target world (`send-world!` or, on the JVM, `host-call!`), where it decides inline once its handle is bound. Invoking a deferred or mailbox returns `deliver!`'s or `post!`'s status.

On the JVM `swap!` returns the new value. It waits for its decision and throws any refusal, whether decided during the call or by another thread while it waits (journaled once). The updater runs only after the probe accepts and the source is open. The write is then decided against the world as the updater left it, so an updater that seals the world gets `::sp/sealed`. `compare-and-set!` (JVM) returns true only when it commits. A miss writes nothing (no version, observer or watch) and any refusal gives false. `swap-await!` reruns its updater only when the source changed in its own world and fails with the refusal's condition otherwise. A bare `swap!` on CLJS needs a synchronous answer. On a world that is not inline it throws `::sp/invalid :not-synchronous` before applying the update. See [engine spec §4.3](engine-spec.md#43-source-kinds-and-host-operations).

A handle can be used before its creating item ran (a creation from another thread while the world is busy, or from inside a callback of the world). Nothing on such a pending handle runs inline: commands and callback registrations (`value-async`, `observe!`, `pin!`, `on-joined`, `render!`) are queued behind the creation. Synchronous values (`value`, `deref`, `swap!`, `position`, `ready?`, `permits`, `fork-local?`, ...) and the composites that build on an operand (the sequence functions, `parallel`, `race`, `timeout`, `attempt`, `absolve`, `accumulate`, `swap-await!`, `pub`, `sub`) need it now: in a body they throw `::sp/invalid :unbound`, under any world's gate `::sp/invalid :host-call`, and a free JVM thread waits for the creation; on CLJS they throw `:not-synchronous` unless an inline turn runs it. Nothing is allocated before these checks. A creation refused because its world was released makes its handle `::sp/released`. See [engine spec §5.0](engine-spec.md), unbound handles.

See [engine source](../src/org/replikativ/spindel/impl/engine.cljc), [Effects](effects.md) and [Atoms](atoms.md).

## Effects within bodies

Use these `sp` operations at suspension or dependency sites inside a compiled body. `fork`, `put!` and `select!` require a task. Write a suspending `append!` directly in the task body.

| Effect | Use |
|---|---|
| `track` | Read a signal as an interval. Use `(:new (track s))` or destructure `{:keys [old new deltas]}`. |
| `put!`, `append!` | In a task, wait for mailbox or stream capacity. Return `true` on acceptance or `false` on close. |
| `select!` | In a task, choose one mailbox arm from a nonempty vector of `[:take m]` and `[:put m v]`. Return `[index result]`. The first ready arm wins ties. |
| `await`, `await-all`, `await-any` | Await a result, all results in input order, or the first completion. |
| `sleep`, `offload` | Suspend for a delay or run work off the world. |
| `external`, `await-op` | Integrate host operations with a body. See the lifecycle and cancellation contracts in the effects guide. |
| `fork`, `savepoint` | Branch a task at a suspension site or publish a continuation to a handler. |
| `await-finalization` | Await an owned cleanup operation such as a child-world close. |

See [Effects](effects.md), [Custom effects](custom-effects.md) for `defeffect` and `register-effect!`, and [Savepoints](savepoints.md).

## Sequences

A position is a value: `(await p)` in a body returns `[v next-position]`, or nil at the end, and every reader of a position sees the same elements. `aseq` makes a pull sequence realized on demand, `stream` one driven by `append!` (`position` gives a reader its start). `(stream {:capacity n})` by default bounds the unread suffix beyond the furthest reader, with positive `n`. Streams default to 32. Use `{:capacity :unbounded}` on either constructor for unlimited buffering.

| API in `sp` | Use |
|---|---|
| `position` | Get the current tail without registering a subscriber. |
| `subscribe` | Join a bounded stream with `:backpressure :subscribers` at the tail. The slowest subscriber limits writes. With no subscribers, the default `:any` rule applies. |
| `unsubscribe!` | Retire a subscription via any of its positions in this world. Task scope exit does this automatically. See [subscriber lifetimes](backpressure.md#let-the-slowest-subscriber-set-the-pace). |
| `map`, `filter`, `remove`, `keep`, `mapcat`, `map-indexed`, `keep-indexed`, `replace`, `interpose` | Transform elements, as in Clojure. A multi-source `map` (and `mapcat`) reads its sources in lockstep, in argument order: the first end or error in that order ends or fails the result. |
| `take`, `drop`, `take-while`, `drop-while`, `take-nth`, `take-last`, `drop-last`, `dedupe`, `distinct` | Select elements, as in Clojure. `take-last` gives its elements once the source has ended; `drop-last` reads `n` elements ahead; `distinct` keeps the elements it has seen in its state. |
| `partition-all`, `partition`, `partition-by` | Group consecutive elements into vectors, as in Clojure, with `step` and `pad`. |
| `concat`, `interleave`, `merge`, `cycle`, `reductions` | Read sources in turn, in lockstep rounds (`interleave`, ending with the shortest source) or by readiness (`merge`); repeat a source (`cycle`, reading its positions again, so it keeps them); or emit the intermediate values of a reduction (`init` first, as in Clojure). |
| `latest`, `take-latest` | Read the newest realized element, or a sliding window of them. |
| `reduce`, `into`, `transduce` | A computation of the fold, also over a collection: read it with `await` in a body, `@` at the JVM REPL or `value-async` on either host. `reduce` stops at `reduced`. |
| `first`, `last`, `count`, `some`, `every?`, `group-by` | A computation of the result, as in Clojure. `first`, `some` and `every?` stop reading once it is known. |
| `from-coll`, `sequence` | A position over a collection, or of a source transformed by a transducer. |
| `blocking-seq` (JVM) | Read a position as a lazy Clojure seq on a host thread. |
| `comp`, `cat` | Compose transducers; concatenate collections. |

Each source argument is coerced once, when the sequence is made: a position is used as is; `nil` is a fresh position of the current world already at the end (ready at once, starting nothing; each coercion makes its own); any other plain Clojure value (a collection, a lazy seq, an eduction, a string) is read lazily as by `from-coll`, and its elements must be replayable values. An empty collection is such a lazy position: it is ready only once a read realized it. A signal, task, computation, deferred, stream, mailbox or semaphore is refused with a hint, and so is any other value, such as a foreign asynchronous sequence. Transformers always return a position of their own, folds a computation. `partition-all`, `partition` and `take-latest` take a positive integer size, refused at construction otherwise (`:reason :partition-size` and `:window`, with `:op` and `:value`), and so do the steps of `partition`, `partition-all` and `take-nth` (`:reason :step`). On CLJS a whole float such as `2.0` counts as an integer (JavaScript has one number type), so it is accepted there and refused on the JVM; the same holds for `semaphore`'s permit count. A permit count must also be one the host counts exactly: at most `Long/MAX_VALUE` on the JVM, `Number.MAX_SAFE_INTEGER` on CLJS (`{:type ::sp/invalid :reason :semaphore :value n}` otherwise). `(sp/sequence p)` is `p` itself, so a host read of it uses the world it was made in. Read another world's image through `in-world`. This holds even while the creation of `p` is still queued. A handle is checked when the sequence is made, by its kind and its lineage. A handle resolved from a reference whose row does not exist yet has no known kind. It is checked at its first read, through a new position. Whether a row is still live is checked when it is read. Functions given to them run synchronously in the step that realizes an element: they must be pure and must not await. For effectful work per element, write an `aseq` or a task over the positions.

Transducer state must be a value. A fork, a re-run, or the retry after `::forked` can continue the same unread tail, and each must start from the state that tail was reached with. A `clojure.core` transducer keeps hidden mutable state that they would share. With one argument fewer, `map`, `filter`, `remove`, `keep`, `mapcat`, `map-indexed`, `keep-indexed`, `replace`, `interpose`, `take`, `drop`, `take-while`, `drop-while`, `take-nth`, `partition-all`, `partition-by`, `dedupe` and `distinct` (and `cat`) return transducers that satisfy this rule. Each is a Stage, an opaque value: `(xf rf)` is an ordinary `clojure.core` transducer, and `sp/comp`, `sequence`, `transduce` and `into` accept it. Compose them with `sp/comp` and run them with `sequence`, `transduce` or `into`:

```clojure
(require '[org.replikativ.spindel.core :as sp :refer [world release-world! with-world]])

(let [w (world)]
  (try
    (with-world w
      @(sp/into [] (sp/comp (sp/filter odd?) (sp/map inc) (sp/take 2)) (range)))
    (finally (release-world! w))))
;; => [2 4]
```

`sp/comp`, `sequence`, `transduce` and `into` accept only these transducers. A `clojure.core` transducer, `clojure.core/comp` of them, or a function is refused before it runs. The check guards against mistakes. It is not a security boundary: an edited operation is either one the constructors make or is refused. They are still ordinary transducers for `clojure.core` consumers, as in `(into [] (sp/take 2) xs)`. Expansions (`mapcat`, `cat`) are consumed one item at a time, and completion and early termination follow `clojure.core/transduce` call for call.

### Sharing work with Clojure and ClojureScript

A Spindel transducer works in an ordinary `eduction`. You can also give
a host eduction directly to Spindel as a source.

```clojure
(def pairs (eduction (sp/map inc) (partition-all 2) [1 2 3]))
(into [] pairs)              ;; => [[2 3] [4]]
(def shared (sp/sequence pairs))
(def sizes (sp/map count shared))
(def heads (sp/map first shared))
```

Each fresh traversal of `pairs` applies the transformations again. Both
readers of `shared` reuse the same realized pairs in their world. Holding
the head keeps the realized prefix reachable. For a single pass, use
`(sp/into [] (sp/comp (sp/map inc) (sp/partition-all 2)) [1 2 3])`
to fold without building a shared sequence of pairs.

Host eductions follow the same rules as lazy seqs. Use pure synchronous
transformations and replayable inputs. The host may realize a chunk ahead
and share it across worlds. To suspend while producing elements, use
`sp/for` or `sp/aseq`.

On the JVM, `blocking-seq` lets a synchronous library consume an async
position. For example, to collect the first ten odd values from `p`:

```clojure
(into [] (eduction (filter odd?) (take 10) (sp/blocking-seq p)))
```

Each unrealized step can block the consuming thread, including when
printing the seq. Realize it only on a host thread outside Spindel bodies
and callbacks. Keep the world alive while reading. For a child world,
make a separate view with `(sp/blocking-seq (sp/in-world child p))`.
Inside a body on either platform, use
`(sp/await (sp/into [] (sp/comp (sp/filter odd?) (sp/take 10)) p))`.

## Combinators and pub/sub

| API in `sp` | Use |
|---|---|
| `parallel`, `race`, `timer`, `timeout`, `never` | Await all results, the first completion, a delay or a fallback. |
| `demand!`, `blocking` | Hold host demand with callbacks, or run blocking work off the world as a computation. |
| `accumulate`, `attempt`, `absolve`, `swap-await!` | Interval accumulation, errors as values and asynchronous signal updates. |
| `pub`, `sub` | Route a source into one stream per topic and subscribe to a topic. `pub` takes `nil` (an empty source) or a position and returns an opaque router; `sub` returns a reply, a deferred of a position at the topic's tail that only the router settles (`deliver!` on it is refused with `::sp/invalid :reply`). |

See [Combinators](combinators.md) and [Pub/sub](pubsub.md).

## Options

An entry point that takes options takes one map, and each documents its keys. Two take keyword arguments instead and follow the same rules: `atom` (`:meta`), and the binding vector of `incremental/for-keyed`, whose `:key` is required and checked when the form is expanded. A key it does not know is refused before anything is submitted, with `{:type ::sp/invalid :reason :unknown-option :op op :key k}`; a value that is not a map is refused with `{:type ::sp/invalid :reason op :expected :map}`. A key given as `nil` means the key is omitted. `:executor` and `:pool` are JVM-only: on CLJS a non-nil one is refused with `:reason :executor` or `:reason :pool`.

| Entry point | Keys |
|---|---|
| `world` | `:budget`, `:slice-ms` (`0`: no time slice), `:inline?`, `:executor` (JVM); diagnostics `:verify-rows?` |
| `fork!` | `:mergeable?`, `:owner`, `:init-state` |
| `merge!` | `:resolve` |
| `stream` | `:id` |
| `atom` | `:meta` (keyword arguments) |
| `task-with` | `:fork-local?`; `:limits` is reserved and must be omitted or nil |
| `offload`, `blocking` | `:pool` (JVM) |
| `await-op` | `:detach?` |
| `instantiate` | `:owner`, `:init-state` |
| `consume!` | `:owner`, `:init-of` |
| `demand!` | `:on-success`, `:on-error` |
| `pub` | `:multi?` |
| `savepoint/open!`, `savepoint/fork!` | `:handlers`, `:seed` |
| `savepoint/savepoint` (effect) | `:id` |
| `trace/run` | `:anchor?`, `:until`; `trace/replay` also `:seed` |
| `dom.render/render!` | `:world` |

## Errors

Every error spindel makes is an `ex-info` whose `ex-data` has a `:type`; the message text is not part of the contract. Spindel recognizes its own errors by where they were made, never by their data: a user exception carrying these keys passes through as a user error. User exceptions (body, effect, callback, reducer, `offload` and `host-call!` errors) pass through unchanged; on CLJS that includes a thrown `nil` or `false`.

| `:type` | Meaning | Required keys |
|---|---|---|
| `::sp/cancelled` | A run, task or demand was cancelled. `cancelled?` is true for every reason. | `:reason`: `::sp/cancelled`, `::sp/abandoned` (savepoint `abandon!`/`dispose!`), or an application's own |
| `::sp/closed` | The source is closed. | — |
| `::sp/released` | The world, or the handle, is released. A handle is checked for release only after its family: every operation on a handle of another family than the world it acts on fails `::sp/invalid :lineage`, released or not. | — (`fork!`'s unpublished child adds `:child`) |
| `::sp/sealed` | A host change or admission to a sealed world. | — |
| `::sp/forked` | The resource or wait has no counterpart in this fork. | `:fork-local?`: `true` only for a wait on a task retired as fork-local |
| `::sp/unborn` | A host operation on an instance before `activate!`. | — |
| `::sp/invalid` | Misuse. | `:reason` (below). Diagnostic keys vary by refusal and are not a closed set; those in use include `:op :expected :actual :row :rows :kind :input-type :value :child :site :limits :key :evidence :world :processing`. `:world` and `:processing` can appear when a world argument is not a world and on a `:host-call` refusal of `host-call!` or `census`: `:world` is the target world's id, else the bound `*world*`'s, and is absent when there is neither; `:processing` is the id of the world this thread is processing, present only when there is one and it is not the world `:world` names (also when `:world` is absent). |
| `::sp/unsafe-transducer` | A non-Stage where a Stage is required, or a non-seqable expansion. | — |
| `::sp/cleanup-failed` | A lexical cleanup failed after the body; the body's failure is the `ex-cause`. | `:failures`, the cleanup errors |

`savepoint` session refusals have `:type` `::savepoint/not-pending`, `::savepoint/session-closing`, `::savepoint/session-exists` or `::savepoint/already-started` and an `:operation`; `trace` has `::trace/duplicate-address` and `::trace/no-anchor` with an `:address`.

The `:reason` of `::sp/invalid` is one of `:lineage :busy :frozen :executor :pool :init-state :host-call :not-synchronous :world-state :validator :aseq :sequence :delta :effect :finalizer :on-cancel :owner :consume :disposed :task-with :fork-local :unknown-option :cycle :missing-state :outside-body :too-many-creations :unbound :removed :kind :invariant :stream-id :partition-size :window :step :seed-key :reentrant-watch :reply :reentrant-sub`, or the operation's keyword (`:pub`, `:sub`, `:consume`, …) when the operation refuses an argument or the state it finds: the wrong kind (`:expected`, `:actual`), an empty `(await-any [])` (`:expected :non-empty`), an `await-finalization` target that is not a declared cleanup operation or lies outside the owned subtree, or a `consume!` of a publication that is no longer pending. `:finalizer` with `:op :await-finalization` refuses a cleanup wait outside a running finally clause, or a second one in it. `:invariant` is an engine-internal check that failed.

## Library namespaces

| Namespace | Entry points |
|---|---|
| [`incremental`](../src/org/replikativ/spindel/incremental.cljc) | `swap-recording-deltas!`, `imap`, `ifilter`, `ireduce`, `islice`, `for-keyed` |
| [`incremental.interval`](../src/org/replikativ/spindel/incremental/interval.cljc) | `get-new`, `get-old`, `get-deltas`, `baseline?`, `interval`, `typed-interval`, `unchanged`, `interval?`, `typed-interval?`, `no-change?`, `changed?`, `merge-intervals` |
| [`incremental.algebra`](../src/org/replikativ/spindel/incremental/algebra.cljc), [`incremental.sequence-algebra`](../src/org/replikativ/spindel/incremental/sequence_algebra.cljc) | `scalar-algebra`, `sequence-algebra`, `apply-deltas`, `compose-deltas` (two or more deltas), `empty-deltas`, `empty-deltas?`, `state-diff` |
| [`incremental.deltaable`](../src/org/replikativ/spindel/incremental/deltaable.cljc) | `deltaable-map`, `deltaable-vector`, `deltaable-set`, `insert-at`, `remove-at`, `move-to`, `get-deltas`, `deltaable?`, `wrap-deltaable`, `unwrap-deltaable`, `apply-delta` (the shallow vocabulary, [incremental.md](incremental.md)) |
| [`dom.elements`](../src/org/replikativ/spindel/dom/elements.cljc), [`dom.foreach`](../src/org/replikativ/spindel/dom/foreach.cljc) | Element macros and `ifor-each` for keyed reactive lists |
| [`dom.render`](../src/org/replikativ/spindel/dom/render.cljc), [`dom.ssr`](../src/org/replikativ/spindel/dom/ssr.cljc) | `render!`, which returns an opaque mount, with `stop!`, `unmount!`, `phase`, `error`, `revision` and `on-revision` on the mount; `batch`, which runs its body as one host item of the current world (on a world that is not inline it returns nil at once and runs the body later); server-side `render-to-string`. `stop!` and `unmount!` run outside any gate. A caller that is not in engine dispatch, also one with only `with-world` bound, returns once its request has run: the JVM caller waits; on CLJS a world that cannot run it at once refuses with `:not-synchronous`. A caller in engine dispatch (inside a world, a callback, a cleanup, an op start) returns at once and the request runs later. A finalizer of another world's run is refused with `:finalizer`. |
| [`savepoint`](../src/org/replikativ/spindel/savepoint.cljc) | `open!`, `start!`, `fork!`, `copy!`, `resume!`, `abandon!`, `dispose!`, `close-op` for managed savepoint sessions; `next-seed!` for keyed seeds |
| [`diagnostics`](../src/org/replikativ/spindel/diagnostics.cljc) | `census` for lifetime diagnostics |
| [`work`](../src/org/replikativ/spindel/work.cljc) | `start!`, `offer!`, `writable-op`, `snapshot`, `close!`, `cancel!`, `completion` for bounded local work. |

The sequence, combinator and pub/sub implementations live in [`seq`](../src/org/replikativ/spindel/seq.cljc), [`combinators`](../src/org/replikativ/spindel/combinators.cljc) and [`pubsub`](../src/org/replikativ/spindel/pubsub.cljc); use them through `sp`.
