# Changelog

## 0.2 (unreleased)

0.2 freezes the public API of `org.replikativ.spindel.core` (`sp`) and the
library namespaces, gives every engine error a stable `:type`, makes commands
report what they observed, and fixes a set of concurrency bugs at the host
boundary. The API reference ([docs/api-reference.md](docs/api-reference.md))
states the contract; the engine spec ([docs/engine-spec.md](docs/engine-spec.md))
states the rules behind it.

<!-- PR 10(b) (pub/sub router) entries are added before this section is merged. -->

### Breaking changes

**Public surface**

- `sp` has 136 names instead of 154. These are no longer part of `sp`
  (#445):
  - `root-scope`: use `(sp/detach! h)`, which detaches to the root scope.
  - `host!`: use `sp/host-call!` to wait for the result, or `sp/send-world!`
    to enqueue.
  - `no-inline`: use `sp/without-inline-turns`.
  - `new-aseq`: use `sp/aseq`.
  - `cancelled-ex`, `closed-ex`, `cycle-ex`, `released-ex`, `sealed-ex`,
    `unborn-ex`, `forked-ex`, `forked-local-ex`: recognize engine errors by
    their `:type` (see Errors below), or with `sp/cancelled?`.
  - `cleanup-operation`: no public replacement.
  - `debounce`, `throttle`, `sample`, `relieve`: no replacement in 0.2.
  - `discard!` is deleted: use `sp/release-world!`.
- `sp/value` is JVM-only. The CLJS facade no longer defines it; it used to
  throw there (#445). On CLJS, use `sp/value-async` or `sp/observe!`.
- `org.replikativ.spindel.result` is deleted. `org.replikativ.spindel.select`
  is deleted; Foerster takes it over (#445).
- Implementation namespaces are `^:no-doc`, and so is each of their vars:
  `seq`, `combinators`, `pubsub`, `impl.*`, `incremental.deltaable.protocols`,
  `incremental.permutation`, `dom.discharge`, `dom.router`, `dom.foreign` and
  `testing.dom`. Use their functions through `sp` (#445).
- Hidden from the library namespaces (#445): `savepoint/session`,
  `live-world-count`, `spend-key` and the `Session` factories;
  `dom.elements/make-slot`, `flatten-slots`; `dom.render/committed`, `ledger`,
  `store`, `clean?`, `deferred-revision`, `on-deferred`, `await-revision`,
  `await-deferred`, `PMountHost`; `dom.ssr/escape-html`;
  `dom.browser/get-html`, `DOMDischarge`. The delta namespaces keep only the
  names listed in the API reference (#452).

**Renames and options** (#447). There are no aliases: an old name is undefined
and an old option key is refused.

| Old | New |
|---|---|
| `sp/swap-changed?` | `sp/swap-changed!` |
| `sp/sem-release!` | `sp/release-permit!` |
| `sp/consume [pub k] [pub k owner] [pub k owner init-of]` | `sp/consume! [pub k] [pub k {:owner :init-of}]` |
| `sp/instantiate [pub owner] [pub owner init-state]` | `sp/instantiate [pub] [pub {:owner :init-state}]` |
| `sp/detach! [h s]` | `sp/detach! [h]` |
| `savepoint/fork`, `copy`, `resume`, `abandon`, `dispose` | `savepoint/fork!`, `copy!`, `resume!`, `abandon!`, `dispose!` |
| `savepoint/close!` (returned a cold op) | `savepoint/close-op` |
| `:fork-local` (`task-with`), `:detach` (`await-op`), `:multi` (`pub`) | `:fork-local?`, `:detach?`, `:multi?` |

- Every entry point that takes options refuses an unknown key before anything
  is submitted, with `{:type ::sp/invalid :reason :unknown-option :op op :key k}`,
  and a value that is not a map with `{:type ::sp/invalid :reason op :expected :map}`.
  The positional `instantiate`/`consume` forms get the latter. A key given as
  `nil` counts as omitted. On CLJS a non-nil `:executor` or `:pool` is
  refused (#447, #449). Migration: rename the keys; drop keys that were
  silently ignored.
- `(sp/world {:slice-ms nil})` now gives the default slice (5 ms on JS, none
  on the JVM). Write `:slice-ms 0` for no time slice (#447).
- `sp/atom` takes only `:meta`; `:validator` is refused (#447).
- Extra effect arguments are refused when the body is compiled:
  `(await-op op nil {...})`, a three-argument core `savepoint`, a third
  `offload` argument (#447).

**Errors** (#449)

- Every engine condition carries `:type`: `::sp/cancelled` (with `:reason`),
  `::sp/closed`, `::sp/released`, `::sp/sealed`, `::sp/forked` (with
  `:fork-local?`), `::sp/unborn`, `::sp/invalid` (with `:reason`),
  `::sp/unsafe-transducer` and `::sp/cleanup-failed` (with `:failures`). The
  `:spindel/*` marker keys are gone. Migration: replace
  `(:spindel/invalid (ex-data e))` and similar checks with
  `(= ::sp/invalid (:type (ex-data e)))`; use `sp/cancelled?` for
  cancellation, which is true for any `:reason`.
- The engine recognizes its own errors by where they were made, not by their
  data. A user exception carrying these keys passes through as a user error;
  a user `ex-info` with `:type ::sp/forked` (or the old `:spindel/forked`) no
  longer restarts a sequence step (#449, #450).
- A sequence source's type is reported as `:input-type`, and the rows owner
  check as `:row-type`, so they no longer collide with `:type` (#449).

**Commands and host calls** (#451)

- `write!`, `post!`, `deliver!`, `append!`, `close!`, `rerun!`,
  `release-permit!`, `detach!` and `activate!` return a status: `true`
  committed during the call, `false` refused during the call (no state
  change), `nil` submitted and decided later. Before, `deliver!` returned the
  value, `detach!` the task, and `append!`, `post!` and `close!` nil.
  Migration: keep your own reference to the value or handle; never resubmit
  on `nil`, and issue the command from an item of the target world
  (`send-world!`, or `host-call!` on the JVM) when you need the outcome.
- Invoking a deferred or mailbox, `(d v)`, returns `deliver!`'s or `post!`'s
  status.
- A handle of another family is a programming error: every operation on it
  (commands, `reset!`/`swap!`, reads, callbacks, body effects, `world-ref`,
  `in-world`, `release!`, pins, watches) throws
  `::sp/invalid {:reason :lineage}` at the call, whether the handle is live or
  released. Before, a released foreign handle gave `::sp/released`, and
  `world-ref` of a live foreign handle in a body returned a ref.
- `reset!` and `swap!` on a handle throw the typed condition of a refusal
  decided during the call (`::sp/released`, `::sp/sealed`, `::sp/closed`, or
  `::sp/invalid` with `:reason` `:lineage`, `:unbound`, `:removed` or
  `:kind`). On the JVM, `swap!` waits for its decision and throws any
  refusal; a queued `reset!` returns the value and is decided as `write!`
  is. `swap!` checks the source before the updater runs.
- CLJS: a bare `swap!` or `fork!` on a world that is not inline throws
  `::sp/invalid :not-synchronous` and never applies (before: it was enqueued,
  then threw). `host-call!` on such a world refuses before submission.
- `value-async` registered from a finalizer after release throws
  `::sp/released` on the calling thread, as `observe!` does.
- Over-release of a semaphore is a refused command (`false` or `nil`) instead
  of a throw (Q9).

**Values that became opaque** (#453)

- `release-world!` returns nil. It used to return a function counting rows;
  use `diagnostics/census` for row counts.
- A savepoint publication answers lookup only for `:site`, `:payload`,
  `:address` and `:world`. `:basis`, `:state`, `:act` and `:fork-local` are
  gone. `resume!`, `abandon!`, `instantiate`, `consume!` and `dispose!` refuse
  a value that is not a publication (`{:reason op :expected :publication}`).
- A savepoint `Session` is an opaque type without lookup. Migration: replace
  reads of its fork counter with `savepoint/next-seed!` (see New).
- `trace/anchor-id` returns an opaque, value-equal `AnchorId` instead of a
  `[publication address]` vector.
- The `merge!` resolver gets `(f ref base parent-value child-value)` with
  `ref` a world ref of the source, not the raw row. The resolver is pure;
  calling `resolve-ref` or a world operation from it is unsupported.

**Savepoint and custom-effect ops** (#448)

- `publish-op` returns `[:savepoint site payload {:address a}]`: the address
  travels beside the payload instead of wrapping it. `savepoint`'s `unwrap` is
  deleted. Session handlers keep reading `:savepoint/payload` and
  `:savepoint/address`.
- The op vocabulary of custom effects is frozen: `[:value v]`, `[:error e]`,
  `[:external f]`, `[:await h]`, `[:savepoint site payload]` and
  `[:savepoint site payload {:address a}]`, each with its exact element
  count. Any other op settles as `::sp/invalid` with `:reason :effect`.
- The handler context keys `:effect`, `:site`, `:frame`, `:key`, `:path` and
  `:run` (an opaque token, compare with `=`) are the contract; `:effect-index`
  is diagnostic.
- The expansion target `impl.engine/savepoint-effect!` takes an extra
  argument: recompile code compiled against 0.1.

**Rendering** (#457)

- `dom.render/render!` returns an opaque mount instead of
  `{:state :stop! :unmount!}`. Use `stop!`, `unmount!`, `phase`, `error`,
  `revision` and `on-revision` on it.
- `on-revision` returns a withdrawal function.
- `render!` of a handle of another family throws `::sp/invalid :lineage`, and
  a stream root is refused (`::sp/invalid`, `:kind`); nothing is mounted.

**Sequences and deltas**

- `partition-all` and `take-latest` take a positive integer size, refused at
  construction otherwise (`:reason :partition-size` and `:window`).
  `take-latest` no longer clamps to 1. `semaphore` takes a positive integer
  within the host's exact range (`:reason :semaphore`); `0.5` used to become
  0 (#450).
- Automatic stream ids are an opaque reserved type. Passing one as a
  `stream` or `aseq` `:id` is refused with `:reason :stream-id` (#450).
- `incremental.deltaable/apply-delta` throws
  `{:type ::sp/invalid :reason :delta :op op}` for every op it cannot apply,
  before any change: unknown ops, `:move` on a non-vector, out-of-range
  indexes, negative indexes, a wrong parent shape, `:add`/`:update`/`:replace`
  without `:value`, an absent intermediate key in a nested path. It used to
  ignore unknown ops, append on a negative `:add`, or leak a host
  `IndexOutOfBounds` (#452).
- `incremental.algebra/compose-deltas` takes two or more deltas; the 0- and
  1-arity are removed (#452).
- `merge-intervals` and `as-interval-with-old` keep known deltas only across
  an identical junction, or one authoritative for the same source. An equal
  junction of another shape now gives unknown deltas (or a replacement), and
  equal but not identical endpoints no longer certify "no change" (#452).

**Unbound handles** (#464)

- Inside a running body, an operation on a handle whose creation is still
  queued (`await`, `await-all`, `await-any`, `track`, `take!`, commands,
  `value-async`, `observe!`, `pin!`, ...) throws `::sp/invalid :unbound` at the
  call. Before, most of them failed with a NullPointerException.
- Composite constructors check their operands' kinds at the call:
  `swap-await!` on a source that is not a signal or cell, `accumulate` on a
  non-signal, `parallel`/`race`/`timeout` on a stream, mailbox or semaphore,
  and `attempt`/`absolve` on a stream or semaphore throw `::sp/invalid`
  instead of returning a task that fails.
- `owned-task?` of another family's task, bound or pending, throws
  `::sp/invalid :lineage` instead of returning `false`; a let-go task gives
  `::sp/released`. A value that is not a handle still gives `false`.

### New

- `(sp/detach! h)`: detach a task to the root scope of the world the body
  runs in (#445).
- `savepoint/next-seed! [s w key]`: the next seed for a key in a world,
  derived as `(derive-seed (seed w) key n)` with `n` counted per world and
  key. It returns nil without a seed and consumes no index then. Keys must be
  inert data (keywords, symbols, strings, booleans, nil, exact-class numbers
  in Clojure collections), otherwise `::sp/invalid :seed-key`; metadata is
  dropped and nothing in a key keeps a world alive (#453).
- World refs have value equality: a ref taken while its object exists equals
  every ref of the same object, including one taken through a fork's alias,
  with a hash fixed at construction, so refs work as map keys. A ref taken
  before its object's creation committed equals only itself (#453).
- The mount returned by `render!` has `phase` (`:pending :committing :mounted
  :failed :stopped :tearing-down :unmounted`), `error` and `revision`, and
  prints as `#mount[phase]` (#457).
- On CLJS a world prints as `#world[id]`; worlds, forks, refs, handles,
  sessions and anchor ids print without walking their state (#453).
- `(sp/sequence nil)` and a `nil` source are a fresh position of the current
  world that is already at its end: ready at once, starting nothing (#450).
- Refusals of a missing or wrong world, and the B7 refusals of `host-call!`
  and `census`, carry `:world` (the target world's id) and `:processing` (the
  world whose gate the thread holds, when it differs) (#456).

### Changed behaviour

**Refusal reasons and order**

- Every operation on a handle checks, in order: that it is a handle, its
  family (`:lineage`), then its own state (`::sp/released`) (#451).
- A command decides in its item with one read-only probe, in this order:
  world shut (`:released`, `:sealed`), handle released (`:released-handle`),
  creation unbound (`:unbound`), lineage, row removed (`:removed`), kind
  (`:kind`), then the command's own state (`:closed`, `:final`,
  `:over-release`; `detach!`: `:done :scope :closed :owner :cycle
  :fork-local`; `activate!`: `:born :released :missing`). A refusal changes no
  state; it is `false` when the call observed it (#451).
- After a world's release (T21), `append!`, `rerun!` and `detach!` from its
  cleanup are refused (`:released`) (#451).
- `resolve-ref` and `in-world` check family, lineage, the destination's
  liveness, then the creation's refusal. A ref, alias or `in-world` derived
  from a creation refused by its world's release fails `::sp/released` (#453,
  #458).
- Once a world is released, no handle of it is made and nothing is added to
  its watches, except in its own cleanup: a `position` or `diff` queued
  behind a release fails `::sp/released` (#453).
- A watch installation that its own key's `hash` or `equals` (or a callback)
  changes under it is refused with `::sp/invalid :reentrant-watch` (#453).
- `value-async` queued behind the release of an unactivated instance receives
  `::sp/released` (before: `::sp/unborn`) (#444).
- Group awaits refuse with `:await-any`/`:await-all`; `(await-any [])` adds
  `:expected :non-empty`. A cleanup wait outside a running finally clause, or
  a second one in it, is `:finalizer` with `:op :await-finalization` (#449).
- Savepoint lifecycle errors carry their `:operation` (#449).
- `yggdrasil` (provisional): a precheck refusal is `:conflicts` or
  `:precheck-refused`, and any throw from the precheck callback is
  `:precheck` with the original exception as cause (#449).

**Ordering and delivery guarantees**

- Implicit creation uses `current-world`: the body's world, else the bound
  `*world*`, else the world whose gate the thread holds. This covers
  `signal`, `mailbox`, `semaphore`, `deferred`, `stream`, `spin`, `task`, the
  host paths of `aseq` and `(sequence nil)`, `atom`, `pub` and the origin of
  `close-world!`. `(sp/stream x)` treats `x` as a world if `world?`, else as
  options (#456).
- Creating an `atom` is an item of the selected world, no longer a
  synchronous call: a callback under one world's gate can create an atom in
  another, and on CLJS a world that is not inline no longer refuses atom
  creation. `deref` and `swap!` stay synchronous (#456).
- A handle can be used before its creation ran. Commands and callback
  registrations from a holder of the home world's gate are queued behind the
  creation instead of being refused or failing; synchronous reads still need
  the creation now (#464).
- Completion is announced only after the world's terminal close report is
  published: `complete?`, `on-complete` and `await-complete` agree, and
  `observe-close!` then finds the report (#444). An owner's completion is
  announced only after its owned worlds' completions (#455).
- `await-complete` on a completed world returns at once and registers
  nothing. `await-complete` and `await-joined` register without running
  inline turns (#444).
- After a gate is released, engine work (world hand-offs, owner
  acknowledgements, built-in close joins, engine waits) runs before user
  after-gate callbacks, so a parking callback cannot hold it back (#444).
- Callback threads (#455): `observe!` and `value-async` callbacks run under
  the gate and must not block. After-gate callbacks run on the thread that
  releases the gate where they became due, and must not wait for a host
  thread (they may wait for engine progress). A registration that is due at
  once (`on-joined` of a completed world's task, `observe-close!` of a
  published report, `on-cancel!` on a cancelled op) runs after the innermost
  gate the thread holds, or synchronously without one.
- A sequence step that fails with the `::forked` error injected by its fork
  is retried once per link and world; any other error, including a wrapped or
  user-made `::forked` and a second injected one, is memoized (#450).
- CLJS `host-call!`: `:not-synchronous` guarantees that `f` never ran; any
  other throw is `f`'s own. `nil` and `false`, returned or thrown, arrive
  unchanged on every path (#451).
- `swap-await!` compares against the source version it read in its own
  world, reruns its updater only when that version is stale, and fails the
  task with the refusal's condition otherwise. `f` never runs on a wrong kind
  or a closed source (#459).
- `stop!` and `unmount!` run outside any gate. A caller outside engine
  dispatch returns once its request has run; a caller in engine dispatch
  returns at once; a finalizer of another world's run is refused with
  `:finalizer` (#457). When `render!`'s own call runs a registration refused
  by a release, the refusal is thrown to the caller (#464).
- `render!` observes the handle's alias in the requested world, and the mount
  drops the alias when the observation is withdrawn (#457).
- A savepoint with no matching handler evaluates to its payload on every
  path (#448).

### Fixed

- A host operation admitted just before a concurrent release could run after
  the world finished (for example `write!` failing with a
  NullPointerException). Every admitted submission now runs before the world
  finishes and is decided there: refused with its journal entry, replies
  delivered, release callbacks run (#444).
- A parking user callback after a gate could deadlock engine work queued
  behind it: a two-world reply, an owner's acknowledgement, a finalizer's
  close join (#444).
- `complete?`, `on-complete` and `await-complete` could report completion
  before the world's close report was published (#444).
- `sequence` of a pending alias racing its world's completion threw an
  invalid-argument error instead of the release error (#444).
- CLJS (unoptimized builds): a host call could return nil instead of its
  value, and its throw went to the reporter (#444).
- A late `on-joined` or `on-cancel!` registration could run its callback
  under an enclosing gate (#455).
- A merge's second gate could be released without running work that became
  due under it (#455).
- An executor that rejects work, or queues it and then throws, could lose
  the work or run it twice. Each submission is now claimed once and falls
  back to the dispatching thread or a fresh thread (savepoint `off-world`,
  the default JVM deferral, yggdrasil lifecycle work, fork rollback) (#455).
- A clean external CLJS build compiled `savepoint/savepoint` as a plain call
  and failed with "savepoint outside a body" (#448).
- A forged `{:spindel/forked true}` error restarted a sequence step forever
  while demanded, and the genuine retry was unbounded (#449, #450).
- `(sp/semaphore 0.5)` created a semaphore with 0 permits (#450).
- A deferred invocation returned `true` even when the delivery was refused,
  and `(close! h false)` ended the stream cleanly instead of with an error
  (#451).
- CLJS `host-call!` could run `f` after it had reported that it did not run
  (#451).
- `rerun!` from a finalizer after the world's release could still invalidate
  the computation (#451).
- `apply-delta` silently dropped `:replace`, the op `as-interval-with-old`
  emits (#452).
- Composing deltas across equal junctions of different shape (a list and a
  vector) produced deltas that did not replay (#452).
- Printing a world on CLJS overflowed the stack (#453).
- `trace/anchor-id` retained its publication, and with an address that
  contains a world, that world (#453).
- In a callback under a world's gate with `*world*` unbound, implicit
  constructors threw `expects :world` (#456).
- `render!` with `{:world child}` observed the parent's computation and
  committed the parent's value; a stopped or unmounted mount kept the alias
  reachable (#457).
- Refs and aliases derived from an alias of a pending creation never got
  their row (`observe!` failed with a NullPointerException), and a refused
  creation kept accepting derivations (#458).
- JVM `compare-and-set!` on a handle wrote the old value on failure, bumping
  the version, firing dependents and discarding deltas (#459).
- CLJS builds warned "no longer fn, references are stale" for every facade
  var (#462).
- Operations on a handle whose creation was still queued, from a callback of
  its world or a body, failed with a NullPointerException or a wrong-kind
  error (#464).

### Internal and CI

- Oracle runs over two root families with colliding ids, cross-family
  refusals and per-family strict replay; a multi-threaded multi-world stress
  test (#444).
- A controlled-scheduling explorer for the JVM host boundary, with negative
  controls (#454).
- CI splits the formal job into parallel proof shards, tests, replay and
  oracle, with an ansatz proof cache and a path filter (#460).
- Test fixes: idle-cache retention in the one-shot parallel read (#461); tests
  hold a world's gate only through `with-held-gate`, which always hands off
  (#463).
- Verify-mode handle evidence and the oracle's evidence pass (#451); the
  `[:cas-stale …]` diagnostic (#459).
