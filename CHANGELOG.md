# Changelog

## 0.2 (unreleased)

0.2 replaces the execution-context runtime of 0.1.x with a new engine built
around worlds and handles. Everything is used through one namespace,
`org.replikativ.spindel.core` (alias `sp`), plus a few library namespaces.
Execution contexts, `*execution-context*` and the runtime protocols are gone.

- **[Upgrading from 0.1.x](#upgrading-from-01x)** is for users of a released
  0.1.x version.
- **[Changes during the 0.2 pre-release](#changes-during-the-02-pre-release)**
  is for projects that tracked the pre-release branch.

The contract is in [docs/api-reference.md](docs/api-reference.md); the rules
behind it are in [docs/engine-spec.md](docs/engine-spec.md).

<!-- Entries for later units are added here when they land. -->

### Upgrading from 0.1.x

#### Concepts

| 0.1.x | 0.2 |
|---|---|
| An execution context holds signals, cached spin results and continuations; bind it with `with-context` / `*execution-context*`. | A **world** holds sources, computations, tasks and their dependencies. Select it with `(sp/with-world w …)`. Creating a source or computation returns a **handle**, which names its world, so later host calls on the handle need no binding. |
| Runtime protocols (`PState`, `PGraph`, …) and `engine.core` state access (`get-state`, `swap-state!`, `cas-state!`, `spin-mark-dirty!`, `continuation-*`, …) | No public equivalent: a world is opaque. Application metadata goes in `sp/world-state`, `swap-world!`, `reset-world!`, `get-in-world`, `assoc-in-world!` and `update-in-world!`; lifetime counts come from `diagnostics/census`. |
| A `spin` is a cached computation; `spawn!` runs one fire-and-forget. | `sp/spin` is still a cached computation. Eager one-shot work is a **task**, `sp/task`, with a structured lifetime: a task's children are cancelled with it unless detached (`sp/detach!`). |
| Signal changes drain on a background thread; `await-drain-complete!` makes reads deterministic. | A world runs one slice at a time, on the JVM as on JS. `sp/value` demands a result and waits for it; there is no drain barrier. |
| `fork-context`: an O(1) copy-on-write fork | `sp/fork!` forks a world at a committed cut; `sp/in-world` gives a handle's copy in the fork. `sp/seal!`, `sp/diff` and `sp/merge!` seal a branch, inspect its changes and adopt a mergeable child's signal writes. |

#### Calls

| 0.1.x | 0.2 |
|---|---|
| `create-execution-context` | `(sp/world)` or `(sp/world {:budget … :slice-ms … :inline? … :executor …})` |
| `with-context`, `current-execution-context`, `execution-context-bound?` | `sp/with-world`, `sp/current-world` |
| `fork-context` | `sp/fork!` (`{:mergeable? :owner :init-state}`), then `sp/in-world` for handles |
| `stop-context!`, `close-context!`, `release-context!` | `sp/release-world!` (returns nil); observe completion with `sp/on-complete`, `sp/complete?` or, on the JVM, `sp/await-complete`; `sp/seal!` stops host changes |
| `snapshot-context`, `restore-snapshot`, `serialize-context`, `deserialize-context`, rebuild mode, `create-simulation-context` and virtual time | No public equivalent in 0.2 |
| `@spin` on the JVM | `sp/value` (or `@h`), JVM only; `sp/value-async` and `sp/observe!` on both hosts |
| `(signal v)` / `(signal ctx v)` (macro) | `(sp/signal v)` / `(sp/signal w v)` (a function) |
| `swap!` / `reset!` on a signal | `sp/write!`, which returns a status; `swap!` and `reset!` still work on signal handles |
| `swap-signal-changed?` | `sp/swap-changed!` |
| `spin-mark-dirty!` | `sp/rerun!` |
| `batch` (signal batching) | `dom.render/batch` runs its body as one host item of the current world |
| `await`, `track` | `sp/await`, `sp/track`. `track` still returns an interval (read it with `incremental.interval/get-new`); in a task it is a snapshot read. |
| `sleep` (a spin) | `sp/sleep` is a body effect; `sp/timer` is a handle that completes after a delay |
| `parallel`, `race`, `timeout`, `never`, `accumulate` | Same names in `sp`. `race` and `timeout` are one-shot tasks: create them inside the task or scope whose cancellation should cancel them. |
| `debounce`, `throttle`, `sample`, `relieve` | Not in 0.2 |
| `spawn!` | `sp/task`; `sp/demand!` with `{:on-success :on-error}` holds demand with callbacks |
| `deferred`, `deliver!`, `mailbox`, `post!` | Same names in `sp`; commands return a status. `sp/take!` is the mailbox's body effect. |
| `semaphore`, `acquire`, `release`, `holding` | `sp/semaphore`, the body effect `sp/acquire!`, and `sp/release-permit!`; there is no `holding` |
| `atom`, `create-atom` | `sp/atom` (option `:meta`), an atom over per-world state |
| `supervisor`, `work-admission`, `submit-work!` and the other work functions | Not in 0.2 |
| `spindel.blocking` | The body effect `sp/offload`, or `sp/blocking` for a computation |
| `in-callers-world` | `sp/send-world!` enqueues into another world from a body or callback |
| `engine.addressing/with-scope`, `with-key`, `spin/keyed` | `sp/with-path`, `sp/with-key` |
| `register-effect-by-symbol!` | `sp/register-effect!`, `sp/defeffect` |

**Sequences.** 0.1.x had generator sequences (`gen-aseq`, `yield`, `anext`,
`for`) and `seq.combinators`. In 0.2 a **position** is a value: `(await p)` in
a body returns `[v next-position]`, or nil at the end, and every reader sees
the same elements. Make a pull sequence with `sp/aseq`, a push stream with
`sp/stream`, `sp/append!` and `sp/close!` (`sp/position` gives a reader its
start), or a position over a collection with `sp/from-coll`. The sequence
functions have their Clojure names in `sp` (`map`, `filter`, `take`, `reduce`,
`into`, `sequence`, `transduce`, `concat`, `merge`, `latest`, …); their
one-argument forms are transducers, composed with `sp/comp`.

**Pub/sub.** Positions are shared values, so fan-out needs no `mult`: any
number of readers can read one position. `mult`, `tap`, `untap`,
`start-mult!`, `unsub`, `start-pub!`, `partitioned`, `tap-partition`,
`tap-all` and the buffers (`fixed-buffer`, `dropping-buffer`,
`sliding-buffer`) are gone. `(sp/pub src topic-fn)` (option `:multi?`)
routes a source position, or `nil` for an empty source, into one stream per
topic and returns an opaque router. `(sp/sub router topic)` returns a reply,
a deferred that only the router settles: await it in a body to get a
position at the topic's tail. A subscription is that position plus the task
reading it, so cancelling the task replaces `unsub`. When the source ends,
the topic streams end; when the source fails, `topic-fn` throws, or the
router is cancelled (its owner closes, the world is released), they fail with
that error, and every pending `sub` is settled with the outcome. A fork
serves `sub` from its own copy of an inherited router.

**Incremental.** `deltaable-vector`, `deltaable-map` and `deltaable-set` move
from `sp` to `incremental.deltaable`. `imap`, `ifilter`, `ireduce` and
`islice` are in `incremental`, together with the new `for-keyed`; `ifor-each`
is in `dom.foreach`. `izip`, `iflat-map` and the map algebra are gone.

**DOM.** `render-spin!` becomes `dom.render/render!`, which returns an opaque
mount with `stop!`, `unmount!`, `phase`, `error`, `revision` and
`on-revision`. `render-once!` and `create-render-effect` are gone.
`render-to-string` moves to `dom.ssr`. The router (`router`, `link`,
`navigate!`, `replace-route!`, `route-href`) is no longer part of the public
API.

**Savepoints.** `effects.savepoint` becomes the `savepoint` namespace. The
effect is `sp/savepoint` (or `savepoint/savepoint` with an `:id`). Sessions
use `savepoint/open!`, `start!`, `fork!`, `copy!`, `resume!`, `abandon!`,
`dispose!` and `close-op`, and a publication can be turned into new worlds
with `sp/instantiate` and `sp/consume!`. `savepoint.portable` (`persist`,
`hydrate!`) is gone. See [docs/savepoints.md](docs/savepoints.md).

**Removed namespaces.** `distributed.*`, `search.mcts`, `select`,
`ygg-signal`, `world.scope`, `world.what-if`, `savepoint.portable`, `work`,
`spin.*`, `engine.*`, `effects.*`, `signal`, `semaphore`, `atom`, `blocking`,
`pubsub.*` (now `pubsub`, implementation only) and `seq.*` (now `seq`,
implementation only). `yggdrasil` and `sci` are provisional: they are outside
the 0.2 API promise.

#### Behaviour you can rely on

- **Serial worlds.** A world runs one slice at a time. Enqueueing never waits
  for the world; a synchronous host operation such as `fork!` can wait for
  its reply. Blocking work inside bodies goes through `offload` (engine spec
  §5.0).
- **Lazy invalidation.** Unobserved computations are invalidated lazily and
  recompute when next demanded. A host subscription belongs to the world
  where it was registered.
- **Forks** see a committed cut and are independent afterwards. A fork with
  no runs, pins, observations, open scopes or handles is released
  implicitly (engine spec §8.1); its owner is responsible for its shutdown
  ([docs/forking.md](docs/forking.md)).
- **Commands report what they observed**: `true` committed, `false` refused
  with no state change, `nil` submitted and decided later. Never resubmit on
  `nil`. Admission errors throw at the call (api-reference; engine spec
  §4.4).
- **Errors carry a stable `:type`**: `::sp/cancelled`, `::sp/closed`,
  `::sp/released`, `::sp/sealed`, `::sp/forked`, `::sp/unborn`,
  `::sp/invalid` (with a `:reason`), `::sp/unsafe-transducer`,
  `::sp/cleanup-failed`. User exceptions pass through unchanged, and the
  engine never treats a user exception as its own (api-reference, Errors).
- **Every operation on a handle** checks that it is a handle, then its family
  (`::sp/invalid :lineage`), then its own state (`::sp/released`).
- **Implicit creation** acts in `sp/current-world`: the body's world, else the
  bound `*world*`, else the world whose gate the thread holds (engine spec
  §5.0, effective world).
- **Release.** `release-world!` requests release and returns nil. Completion
  is announced only after the world's terminal close report is published, and
  an owner's completion only after its owned worlds'. `complete?`,
  `on-complete` and `await-complete` agree, and `observe-close!` then finds
  the report (engine spec §5.0 H2, §5.1).
- **Callback threads.** `observe!` and `value-async` callbacks run under the
  world's gate and must not block. After-gate callbacks (`on-complete`,
  `on-joined`, `observe-close!`) must not wait for a host thread, but may wait
  for engine progress (engine spec §5.0, callback threads).
- **Options** are one map per entry point with documented keys; an unknown
  key is refused before anything is submitted (api-reference, Options).
- **Values are opaque** unless the API reference lists their keys: worlds,
  handles, refs, publications, sessions, mounts and anchor ids.

### Changes during the 0.2 pre-release

For projects that tracked the pre-release branch: the API cut and the
concurrency fixes merged in #444–#466.

#### Breaking

- **Surface** (#445). `sp` drops `root-scope` (use `(sp/detach! h)`), `host!`
  (use `host-call!` or `send-world!`), `no-inline` (use
  `without-inline-turns`), `new-aseq` (use `aseq`), the condition
  constructors `cancelled-ex` … `forked-local-ex` (classify by `:type`),
  `cleanup-operation`, and `debounce`, `throttle`, `sample` and `relieve`
  (no replacement). `discard!` is deleted (use `release-world!`). `value` is
  JVM-only (use `value-async` on CLJS). `result` and `select` are deleted;
  Foerster takes over `select`. Implementation namespaces (`seq`,
  `combinators`, `pubsub`, `impl.*`, `incremental.deltaable.protocols`,
  `incremental.permutation`, `dom.discharge`, `dom.router`, `dom.foreign`,
  `testing.dom`) and some library vars are `^:no-doc`. The delta namespaces
  keep only their listed names (#452).
- **Renames, no aliases** (#447). `swap-changed?` → `swap-changed!`;
  `sem-release!` → `release-permit!`; `consume` → `consume! [pub k {:owner
  :init-of}]`; `instantiate [pub {:owner :init-state}]`; `detach! [h s]` →
  `detach! [h]`; `savepoint/fork`, `copy`, `resume`, `abandon`, `dispose` →
  `fork!`, `copy!`, `resume!`, `abandon!`, `dispose!`; `savepoint/close!` →
  `close-op`; options `:fork-local`, `:detach`, `:multi` → `:fork-local?`,
  `:detach?`, `:multi?`.
- **Options** (#447, #449). Unknown keys are refused before submission
  (`:reason :unknown-option`), and a non-map with
  `{:reason op :expected :map}`. `nil` means omitted, so `:slice-ms nil` is
  now the default: write `:slice-ms 0` for no time slice. `atom` refuses
  `:validator`. Extra effect arguments are compile errors.
- **Errors** (#449). `:type` on every engine condition replaces the
  `:spindel/*` marker keys. Migration:
  `(= ::sp/invalid (:type (ex-data e)))`, and `sp/cancelled?`. A user
  `ex-info` with these keys no longer steers the engine; a forged `::forked`
  no longer restarts a step (#450). A sequence source's type is reported as
  `:input-type`.
- **Commands** (#451). `write!`, `post!`, `deliver!`, `append!`, `close!`,
  `rerun!`, `release-permit!`, `detach!` and `activate!` return
  `true`/`false`/`nil` (before: `deliver!` the value, `detach!` the task).
  Keep your own reference to the value or handle, and never resubmit on
  `nil`. `(d v)` returns the delivery's status. Every operation on another
  family's handle throws `:lineage`, live or released. `reset!`/`swap!`
  throw a refusal decided during the call, and JVM `swap!` waits for its
  decision. On CLJS, `swap!`, `fork!` and `host-call!` on a world that is not
  inline throw `:not-synchronous` and never apply. Over-release is a refused
  command.
- **Opaque values** (#453). `release-world!` returns nil (use
  `diagnostics/census`). A publication answers only `:site`, `:payload`,
  `:address` and `:world`. `Session` has no lookup (use
  `savepoint/next-seed!`). `trace/anchor-id` is an opaque token. The `merge!`
  resolver gets a world ref instead of the row.
- **Savepoint ops** (#448). `publish-op` returns
  `[:savepoint site payload {:address a}]`, and `unwrap` is deleted. The
  custom-effect op vocabulary is frozen: other ops are refused with
  `:effect`. The context keys `:effect :site :frame :key :path :run` are the
  contract. Recompile code compiled against earlier snapshots.
- **Rendering** (#457). `render!` returns an opaque mount instead of
  `{:state :stop! :unmount!}`, and `on-revision` returns a withdrawal.
  Another family's handle and stream roots are refused.
- **Sequences and deltas.** `partition-all`, `take-latest` (no clamp) and
  `semaphore` take positive integers, and automatic stream ids are refused as
  `:id` (#450). `apply-delta` throws `:delta` for any op it cannot apply
  instead of ignoring it. `compose-deltas` needs two or more deltas.
  `merge-intervals` and `as-interval-with-old` keep known deltas only across
  an identical or authoritative junction (#452).
- **Unbound handles** (#464). In a body, operations on a handle whose
  creation is still queued throw `:unbound`. Composites check their operands'
  kinds at the call: `swap-await!` on a semaphore throws instead of returning
  a failing task. `owned-task?` of another family's task throws `:lineage`.

- **Pub/sub** (#466). `pub` returns an opaque `Router` instead of the map
  `{:ctl … :router …}`; pass it to `sub` as before. `pub` accepts only `nil`
  (an empty source) or a position, and a function as `topic-fn`
  (`::sp/invalid :pub` otherwise): wrap a collection with `sp/from-coll`. A
  `sub` reply is read-only: `deliver!` on it is refused with
  `::sp/invalid :reply`. `sub` in a lexical finally clause is refused
  (`:finalizer`).

#### New

- `(sp/detach! h)` (#445).
- `savepoint/next-seed!` (#453).
- Value equality for world refs (#453).
- The mount's `phase`, `error` and `revision`; a mount prints as
  `#mount[phase]` (#457).
- CLJS worlds print as `#world[id]` (#453).
- `(sp/sequence nil)` is a position already at its end (#450).
- Refusals carry `:world` and `:processing` (#456).

#### Changed behaviour

- **Refusal order.**
  - Per handle operation: handle → family → own state (#451).
  - Per command: world shut → handle released → unbound → lineage →
    removed → kind → own state, with no state change on refusal (#451).
- **Other refusals.**
  - `append!`, `rerun!` and `detach!` from cleanup after release are refused
    (#451).
  - Derivations of a creation refused by release fail `::released` (#453,
    #458).
  - A watch installation changed under itself is refused with
    `:reentrant-watch` (#453).
  - `value-async` queued behind the release of an unactivated instance gets
    `::released` (#444).
- **Worlds and pending handles.**
  - Implicit creation uses `current-world`, including in callbacks under a
    gate; `atom` creation is an item, not a synchronous call (#456).
  - Commands and registrations from a gate holder on a pending handle are
    queued behind its creation (#464).
- **Completion and callbacks.**
  - Completion is announced only after the terminal close report (#444), and
    an owner's only after its owned worlds' (#455).
  - `await-complete` on a completed world returns at once (#444).
  - Engine work after a gate runs before user callbacks (#444).
  - The callback-threads contract is stated (#455).
- **Retries and swaps.**
  - A step failing with its fork's injected `::forked` is retried once per
    link and world (#450).
  - `swap-await!` compares versions in its own world and reruns only on
    staleness (#459).
- **Mounts.** `stop!` and `unmount!` run outside any gate, and a caller
  outside engine dispatch returns once the request has run (#457).
- **Routers** (#466).
  - A router's close obligation runs exactly once per world copy, in the step
    that ends its worker: the source's end, a source error or `topic-fn`
    throw, cancellation, its scope's close, a fork-local owner retired in a
    fork, or the world's release. It closes the topic streams with the
    outcome and gives each pending `sub` reply the outcome; at the world's
    release the pending replies are not given aliases (they read
    `::sp/released`).
  - `pub` in a computation body makes a fresh router on every run, and the
    run's invalidation cancels the old router's worker.
  - A fork copies its routers: a `sub` on an inherited router is served by
    the fork's own copy, and a live fork keeps serving after its parent is
    released.
  - In a savepoint instance that has not been activated, a router's
    obligation waits: activation runs it (`:cancelled`) before the savepoint
    fires, and a discard runs none and reclaims the instance's routers.
  - On a sealed or released world, `pub` and `sub` are refused at the call
    (`::sp/sealed`, `::sp/released`). One already queued when a seal lands
    makes a router that has failed with `::sp/sealed` (`pub`) or a reply
    settled with `::sp/sealed` (`sub`); one queued behind a release is
    refused.
  - A `sub` made by a topic's key method (`hash`/`equals`) on the router
    serving it is admitted; the serve fails with
    `::sp/invalid :reentrant-sub`, which fails the router and settles that
    `sub` with the same error.
  - `pub` under a bound `*world*` other than the processed world now creates
    in the bound world instead of being refused (B7).

#### Fixed

- A host operation admitted just before a concurrent release could run after
  the world finished (for example `write!` with a NullPointerException).
  Admitted work now always runs and is decided before the world finishes
  (#444).
- A parking callback after a gate could deadlock a two-world reply, an
  owner's acknowledgement or a finalizer's close join (#444).
- `complete?`, `on-complete` and `await-complete` could report completion
  before the close report was published (#444).
- `sequence` of a pending alias racing completion threw the wrong error
  (#444).
- CLJS host calls in unoptimized builds could return nil instead of their
  value (#444).
- A late `on-joined` or `on-cancel!` could run its callback under an
  enclosing gate (#455).
- A merge's second gate could skip work that became due under it (#455).
- An executor that rejects work, or queues it and then throws, could lose
  the work or run it twice (#455).
- A clean external CLJS build failed with "savepoint outside a body" (#448).
- A forged `{:spindel/forked true}` restarted a step forever, and the genuine
  retry was unbounded (#449, #450).
- `(sp/semaphore 0.5)` had 0 permits (#450).
- A deferred invocation returned `true` when the delivery was refused (#451).
- `(close! h false)` ended the stream cleanly instead of with an error
  (#451).
- CLJS `host-call!` could run `f` after reporting that it did not (#451).
- `rerun!` from a finalizer after release still invalidated the computation
  (#451).
- `apply-delta` dropped `:replace` (#452).
- Deltas composed across equal junctions of different shape did not replay
  (#452).
- Printing a world on CLJS overflowed the stack (#453).
- `trace/anchor-id` retained its publication and any world in its address
  (#453).
- Implicit constructors in a callback with `*world*` unbound threw
  `expects :world` (#456).
- `render!` with `{:world child}` rendered the parent's value, and a stopped
  mount kept its alias reachable (#457).
- Refs and aliases derived from an alias of a pending creation were never
  bound (#458).
- JVM `compare-and-set!` on a handle wrote the old value on failure (#459).
- CLJS builds warned "no longer fn, references are stale" for every facade
  var (#462).
- Operations on a handle whose creation was queued failed with a
  NullPointerException or a wrong-kind error (#464).

- A pub source error ended the subscribers' streams cleanly instead of
  failing them, and a `sub` accepted before the router started or after it
  died was never settled (#466).

#### Internal and CI

- Multi-family oracle and multi-world stress tests (#444).
- A controlled-scheduling explorer for the host boundary (#454).
- Verify-mode handle evidence (#451) and the `[:cas-stale …]` diagnostic
  (#459).
- CI splits the formal job and uses a proof cache (#460).
- Test fixes for idle-cache retention (#461) and gate holds (#463).
- Router items in the formal model, the oracle and its recorded samples; a
  recorded log states its projection format (#466).
