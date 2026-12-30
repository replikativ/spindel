# World stores

A world can hold a version of an external store: a Datahike database, all that
lives in one, or a Git repository. A fork then has the data of its parent at the
cut, can write its own, and leaves the store's canonical branch alone. JVM only.

```clojure
(require '[org.replikativ.spindel.core :as sp :refer [task world]]
         '[org.replikativ.spindel.stores :as stores]
         '[org.replikativ.spindel.stores.datahike :refer [datahike-store]]
         '[datahike.api :as d])

(def root (world))
(stores/register! root "kb" (datahike-store conn))   ; conn: your own connection

(def try-out (stores/fork! root))

(def names
  (sp/with-world try-out
    (task
      (stores/write "kb" (fn [conn] (d/transact conn [{:name "Ada"}]) nil))
      (stores/view "kb" (fn [db] (d/q '[:find [?n ...] :where [_ :name ?n]] db))))))

(sp/value names)                                     ; wait before you close
(stores/close! try-out)                              ; removes what the fork made
(stores/close! root)                                 ; when you need the world no more
```

Spindel doesn't bring Datahike along; add it to your own dependencies (0.8.2080 or later).

## Upgrading from 0.2

Recompile callers of the store macros together with Spindel. Existing sid-based
calls to `register!`, `view`, `write`, `retain!` and `land-in-fork!` still work.
The old `org.replikativ.spindel.yggdrasil` namespace was removed in 0.2.
Use [the optional Yggdrasil provider](#trying-the-yggdrasil-integration)
and `stores/query` to make reads reactive.

1. Stop new dispatch and establish physical completion of outstanding writers.
   Preserve the host journal, provider descriptors and every old session root.
2. Reopen existing stores at the same physical identities. Use `recover!` to
   reconcile pending 0.2 plans. It accepts unversioned records with existing
   registrations only, including their original session, entries, order and
   root names. A missing format cannot represent an adoption. Unknown formats
   are refused.
3. Persist new protections before dropping old ones. Reconcile any unknown
   outcomes and review remaining work again. A recovered approval cannot be
   replayed as a new plan. Reauthorize the exact prepared entries and order.
4. Store the whole new plan including `:format 2`. Keep the host's durable
   membership decisions, authorizations and physical descriptors alongside it.
   Never send a format 2 plan to a 0.2 writer. Before a rollback settle these
   plans or isolate them for a 0.3 recovery process.

The plan version concerns publication records only. The host owns its own
journal schema. JVM handles, refs, callbacks and providers stay in memory.

## Restore a fork at a checkpoint

Pass `:begin` to `stores/fork!` for existing registrations whose versions you
already protect. Each entry needs the provider's physical identity and the
exact version. Authorize both before the call and keep the original holds
through physical completion, including when interrupted.

```clojure
(def restored
  (stores/fork! root {:begin {"kb" {:identity physical-key :version pinned-version}}}))
```

The child acquires its own holds and reads those versions before the fork.
A missing name, mismatched provider, unavailable version or failed hold
refuses the fork. Its initial versions form its review base. The other
entries come from the parent at the cut.

## How it works

A world holds the name of a version, never a connection, so a fork costs no
access to a store. A `write` runs its function on a new private branch. When the
task goes on, the world has the new version; if the function throws or the task is
cancelled before that, the write has not happened.

A store operation finishes before the body continues. This includes the return of the operation's start function,
even for an immediate result. Spindel delivers and acknowledges the result
in one engine item so the next savepoint can be copied without retaining
the store wait. Ordinary `await-op` keeps early delivery unless the caller
requests `{:join-before-resume? true}`.

**Your function can run more than once**, when another task of the world wrote
first or the world was forked in between. Use only what it is given, wait for what
you start, commit what you change, and return plain data: not a connection,
nor a lazy sequence over one. It can't call this namespace itself.
After 64 repetitions, `write` throws `::stores/contention`; set another number with
`(stores/write sid f {:contentions n})`.

`view` and `write` are for task bodies. A `spin` runs again when its inputs
change, and would write again. A root world doesn't write: change the canonical
branch as you always do, then call `stores/refresh!` for the root to follow.
Outside a task, read with `(stores/view-in world sid f)`. To join data from
several stores, use `(stores/view-many world sids f)`. It captures one world
map and calls `f` with a map of ids to immutable views. Realize the result
inside the callback. All views stay open until the callback returns.

To start authorized new work without inheriting some registrations, use
`(stores/fork! world {:exclude #{sid}})`. This drops the registration from
both maps of the new fork. It cannot delete a parent entry, invalidate a
prior decision, or strip guards from a pending review. Earlier data in
signals, task results and application state can still be present. Start
a fresh world when the new actor cannot inherit that knowledge.

## Reactive reads

After registering a store, look up its ref once. The same code works in a
root, a plain `sp/fork!` that shares its holder, and a `stores/fork!` with
its own cleanup. The executing world determines the version.

```clojure
(def kb (stores/store-ref root "kb"))
(defn read-names [db]
  (set (d/q '[:find [?n ...] :where [_ :name ?n]] db)))

(def report (sp/with-world root (sp/spin (stores/query kb read-names))))
(def child (sp/fork! root))
(def child-report (sp/in-world child report))

(sp/value (sp/with-world child
            (sp/task (stores/write kb (fn [conn]
                                        (d/transact conn [{:name "Ada"}])
                                        nil)))))
(sp/value child-report)  ; includes "Ada"
(sp/value report)        ; root still reads its own version
```

`query` runs a pure function on an exact view. Return realized data. A
successful write, an accepted local landing or a changed root refresh
invalidates readers of each changed entry in that world, including a spin
waiting on a different store. Reading from a task takes a snapshot. Use
`(stores/track-version kb)` to track a descriptor without opening the
backend. If a registration can arrive later, first depend on membership.

```clojure
(sp/with-world root
  (sp/spin
    (when (contains? (stores/track-ids) "optional")
      (stores/query "optional" read-names))))
```

The original sid works too. A ref from a separately registered world
raises `::stores/wrong-binding`, even with the same sid and backend. The
host controls access to worlds and must check current grants when issuing
work and delivering results, including previously cached values. A ref
identifies a registration only. Never give an untrusted caller direct
access to a world, a computation handle or its cached results.

### Checking current access

Before the first registration and any forks, the host can install one
callback with `(stores/set-access-check! root check)`. Consult live host
policy, so an older snapshot cannot restore a grant. The callback must be
thread safe, nonblocking and return literal true to permit the operation.
It may run under the world gate or on a worker. Do not call Spindel from it.

The callback gets `:world-id`, `:sid`, `:registration`, `:version`,
`:operation` and `:phase`. A read (including `view-in` and each binding in
`view-many`), write or membership
read uses `:read`, `:write` or `:membership` at `:use` and `:deliver`.
Membership supplies `:sids`, the exact ids in this cut. Restore, preparation, landing and activation check
each proposed entry at use and before acceptance, with `:restore`, `:prepare`
or `:adopt`. For `:publish`, delivery checks precede backend dispatch, including
each move in a sequence. An unchanged guard needs only `:read` and carries
the enclosing operation in `:operation-context`. The host still serializes
grants through publication.
A write denied on delivery leaves its attempt for
normal cleanup. A check that returns false or nil yields `::stores/denied`.
Keep initial registration, host inspection and all delivery of computed
data behind your own authorization boundary. An ordinary `sp/value` may
serve a cached result without reevaluating any effect.

## Trying the Yggdrasil integration

The optional provider `org.replikativ.spindel.stores.yggdrasil` ships in
the Spindel jar. Include Yggdrasil 0.5 and the desired backend dependencies
in your application before requiring the provider.

The development alias `:world-versions` pins Yggdrasil for testing.
Use `:test:world-versions` for the matching
Datahike and Geschichte dependencies. The normal classpath remains independent
of Yggdrasil. Choose one provider per physical registration.

```clojure
(require '[org.replikativ.spindel.stores.yggdrasil :as y]
         '[yggdrasil.adapters.datahike :as dh])

(def root (world))
(def kb (y/register! root "kb" (dh/create conn)))
(def source (stores/fork! root))
(def target (stores/fork! root))
```

`y/register!` combines `stores/register!` and `stores/store-ref`. Its
optional fourth argument goes to `y/world-store`. The low-level
`stores/register!` still returns the version.
Use the ordinary Yggdrasil constructor for Git or Geschichte.
`world-store` checks `p/supports-isolated-writes?` and then calls
`p/with-checkpoints`. Git reads receive a directory and commit. Always
query that commit with `yggdrasil.adapters.git/checkpoint-git`.
A physical Geschichte checkpoint includes its dirty working files.
For a process-local register, pass `{:ephemeral true}` to `y/world-store`.
Each opening has its own fixed base. Keep one registration for that scope.

## Review and land into another fork

After waiting for the source's writes, capture what you want to review.
Dereferencing a change set yields a map from sid to the exact before and
after entries. Later writes in the source leave it unchanged.

```clojure
(def review (stores/changes source))
(def held @(stores/retain! review))
(stores/close! source)
(when (= :retained (:status held))
  (try
    (let [chosen (stores/select-changes (:changes held) ["kb"])]
      ;; Review @chosen and inspect the payload before deciding.
      (when (approve? @chosen (stores/view-change chosen "kb" :after inspect-db))
        @(stores/land-in-fork! target chosen)))
    (finally (stores/close! (:holder held)))))
```

Here `approve?` and `inspect-db` belong to the application. Without `retain!`
a review borrows its source's lifetime. Close the independent holder after
using all parts of a retained review. Keep connections open until deletion
finishes. The host records durable approvals and recovery obligations.

Pass inherited, unchanged dependencies as the second argument to
`stores/changes`. Each selection keeps all of them. A fork can receive a
new registration with `(stores/land-in-fork! target chosen {:bindings {"kb" store}})`.
Provide authorized target providers for exactly the names absent before, and keep
them open through target deletion. The same name and physical identity must
still be free at the commit. A root uses publication and activation below. While both
holders protect the operation, the target acquires a separate root for
each changed entry. In one world commit it compares every required entry
by ID and installs exactly the reviewed entries. The promise reports
`:landed`, `:conflict` or `:failed` with an error. Keep the promise if a
wait times out. A stale target receives no changes. Its holder cleans up
any roots acquired during the attempt. A diverged target requires preparing
and approving a new review.

```clojure
(def prepared
  @(stores/prepare! chosen target
                    (fn [{:keys [sid before origin after target writer]}]
                      (resolve! sid (or before origin) after target writer))))
```

Here the application's `resolve!` reads the original base, proposal and
current target. A new registration has nil `:before` and an `:origin` view
of the original canonical version for detecting overlapping edits. It writes to a private branch of
the target and throws on unresolved conflicts. Each moved entry needs a
resolver. For an exact match Spindel carries the proposed version unless
requested in `:merge`, a set of names in the optional fourth argument.
Pass `:bindings` there too for new registrations. If the target has since
acquired the same registration, explicitly request a merge to compare against
presence. A changed read dependency returns `:conflict` and needs a new decision.

On `:retained`, inspect and approve `(:changes prepared)` before landing.
Close `(:holder prepared)` independently of the original review. To inspect the registration's original version outside a resolver, use
`(stores/view-change chosen "kb" :origin inspect-db)` while the review is open.
The prepared history includes the target base. Keep the original if its tip still matters.

Durable GSet, TwoPSet, ORSet and ORMap systems accept
`(y/world-store committed-system {:exclusive? true})` for a single local
JVM with one Konserve handle. Commit the canonical value first. A reader
receives the CRDT value, a writer a private atom. For example, call
`(swap! writer g/conj x)` on a GSet. The owning collector follows the
entire captured canonical history and retained private histories.

### Conditional canonical publication

The optional `:guarded-writer` alias selects Datahike 0.8.2083 and its
public `datahike.api/compare-and-fast-forward!` operation. Publication is available for
revision-fenced Datahike and physical Geschichte stores on this writer.
Datahike 0.8.2080 supports private attempts and retention.

For a retained review with two changed stores the host builds
`(stores/publication-plan changes ["code" "room"])`. Persist and approve
that exact data, including the session, entries, guards and order. Call
`(stores/publish! root changes approved-plan)` while excluding changes to
the unchanged dependencies. Every changed registration must support the
operation before the first move. The backend compares each approved base
in its writer. A mismatch stops the sequence and leaves earlier successes
in place. A successful prefix triggers a refresh of existing root entries.

New registrations need a separate membership decision. Save the authorized
physical descriptors, grants and adoption intent alongside the plan. Order only
backend moves. For a new registration at its origin the order omits that name.
A pure attachment has an empty order.

```clojure
(def opts {:bindings {"files" files-store}})
(def plan (stores/publication-plan changes []))
;; Persist and authorize plan before dispatch.
(def result @(stores/publish! root changes plan opts))
;; Reconcile outcomes and commit the host's membership decision durably.
;; Only then install the chosen registrations in this root.
@(stores/activate! root changes opts)
```

Keep grants, guards and registrations stable during dispatch and activation.
A conflict after a physical success still requires reconciliation. Activation
checks inclusion and accepts previously installed matching registrations.
No backend operation grants access or authorizes adoption.

Keep the promise and the retained holder. Record the acknowledged
`:published` prefix, any `:unknown` store and the `:remaining` order.
Check `:refresh-error` separately. A timeout or lost reply requires
reconciliation after the attempt has physically ended. An uncertain
store may already contain the result. A new session must reconstruct
protection and reconcile the recorded work before releasing roots.
The host owns the durable journal and establishes that the process and
outstanding attempts have stopped. Keep the recorded roots protected and
reopen existing registrations in a fresh root world. Supply authorized
bindings for new names without installing them. Call
`@(stores/recover! root recorded-plan opts)` with the same binding keys. The result provides a new
`:holder`, inspection-only `:changes`, independent `:roots` and per-store
`:observations`. Record the new roots with `stores/session` before retiring
the old ones. An included version may have been published by another
writer. A pending version has its exact base, a divergent one needs review,
and an unknown observation must be checked again. An unchanged dependency
must match exactly. No observation reauthorizes publication.

```sh
clojure -X:deps prep :aliases '[:test :world-versions :guarded-writer]'
clojure -M:test:world-versions:guarded-writer -d integration/publication \
  -n org.replikativ.spindel.stores.publication-test
```

Run the integration tests with sibling writes, closure during retention,
a stale comparison and a joint Git and Geschichte landing.

```sh
clojure -M:test:world-versions -d integration/yggdrasil \
  -n org.replikativ.spindel.stores.yggdrasil-test
```

### Model replay

The optional `:checkpoint-oracle` alias loads the Yggdrasil formal project
only in the test JVM. The oracle samples the real target entry before the
decision and feeds its ID, the reviewed IDs and the scheduled retention
outcome into the kernel-checked `install-held` function. Six schedules
cover success, target advancement, a same-content write, continued source
edits, refused retention and loss of a reply after acquisition. Each run
checks the decision, exact new entry, readable payload and final inventory.

```sh
clojure -M:test:world-versions:checkpoint-oracle -d integration/oracle \
  -n org.replikativ.spindel.stores.checkpoint-oracle-test
```

## Clean up

You close every fork that `stores/fork!` made, and the world that registered the first store. The forks that you make below one with
`sp/fork!`, and savepoint instances, share its branches, and `close!` removes them all. If you
give one of them another `:owner`, it can live on after that, but no longer use its stores.

```clojure
(def k (stores/close! try-out))        ; doesn't wait
(stores/await-closed k 10000)          ; => {:status :deleted}
```

Nothing is removed while a function is still running or an inner `stores/fork!` is still
open; the status names what it waits for. If a step failed, the status is `:failed` with the
reason; a fork above it is `:closing` until that is settled. `(stores/retry! k)` tries again, and `(stores/retry!)` does so for everything in the
process. `(stores/status)` shows all that is open or owed.

To do something of your own, pass `:before` and `:after` to `stores/fork!`:
functions that run before the branches are removed, and after. One that throws runs
again with the next `retry!`. If `stores/fork!` throws, they have run or will if it had begun to make the
fork, for example when your `:init-state` throws. They don't run if it had not: the fork above was
closed, or you were interrupted while it waited. An action must not wait for another holder's
action or deletion, and `:init-state` makes a value and opens nothing.

A process that ends without closing leaves its private branches. Record where your stores are
and `stores/session` before the first fork. When that process has certainly ended,
`(stores/remove-session! store session)` removes its branches; `(stores/leftovers store)`
lists them by session.

## What your store has to keep

From the registration until everything is deleted, and until you have cleaned up after a crash:

- the canonical branch may only grow: no reset to an older version;
- your own connection stays open;
- a collection keeps the history of every branch.

A version that is gone raises `::stores/version-gone`; it is never read as empty.

If the process runs out of memory or threads, end it and clean up as after a crash.

**Datahike** needs its commit graph (the default) and its writer in this process. Collect in
this process too, and don't pass `gc-storage!` a `remove-before` date. A memory store works, but doesn't survive its process.

**Git**: set `gc.auto` to 0, and don't run `git gc` or `git prune` while a world uses the
repository. Partial and shared clones are refused, and so is a process
that was started with `GIT_DIR`, `GIT_WORK_TREE`, `GIT_INDEX_FILE` or the like.

## Git

```clojure
(require '[org.replikativ.spindel.stores.git :refer [git git-store]])

(stores/register! root "code" (git-store "/path/to/repo" "main"))
(def change (stores/fork! root))

(def text
  (sp/with-world change
    (task
      (stores/write "code" (fn [dir]                 ; a worktree of its own
                             (spit (str dir "/a.txt") "a")
                             (git dir "add" ".")
                             (git dir "commit" "-m" "Add a") nil))
      (stores/view "code" (fn [{:keys [dir commit]}] (git dir "show" (str commit ":a.txt")))))))

(sp/value text)                                      ; => "a"
(stores/close! change)
```

A write that leaves uncommitted files is refused. Files that Git ignores are not part of a
version and are lost. Of a submodule or a file in LFS, a version has only the reference.
Conversions in `.gitattributes` (line ends, `ident`, filters) apply as in any commit, so `view` can
show a file otherwise than `write` left it.

## Adapter requirements

Implement `org.replikativ.spindel.stores.store/Store` for isolated attempts.
Implement `Retainable` for independent review and fork adoption. The
branch-based providers delegate attempts to `PrivateBranches`. The
[engine specification](engine-spec.md#world-stores) describes adoption
and conflict preparation. Implement
`ConditionalPublication` only for atomic comparison and installation.
