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

## How it works

A world holds the name of a version, never a connection, so a fork costs no
access to a store. A `write` runs its function on a new private branch. When the
task goes on, the world has the new version; if the function throws or the task is
cancelled before that, the write has not happened.

**Your function can run more than once**, when another task of the world wrote
first or the world was forked in between. Use only what it is given, wait for what
you start, commit what you change, and return plain data: not a connection,
nor a lazy sequence over one. It can't call this namespace itself.
After 64 repetitions, `write` throws `::stores/contention`; set another number with
`(stores/write sid f {:contentions n})`.

`view` and `write` are for task bodies. A `spin` runs again when its inputs
change, and would write again. A root world doesn't write: change the canonical
branch as you always do, then call `stores/refresh!` for the root to follow.
Outside a task, read with `(stores/view-in world sid f)`.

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

## Not there yet

Bringing a fork's versions into its parent or into the canonical branch is
specified, but not implemented. For another store, implement the protocol
`org.replikativ.spindel.stores.store/Store`. The exact rules are in the
[engine specification](engine-spec.md#world-stores).
