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

(sp/with-world try-out
  (task
    (stores/write "kb" (fn [conn] (d/transact conn [{:name "Ada"}]) nil))
    (stores/view "kb" (fn [db] (d/q '[:find ?n :where [_ :name ?n]] db)))))

(stores/close! try-out)                              ; removes what the fork made
```

Spindel doesn't bring Datahike along; add it to your own dependencies.

## How it works

A world holds the name of a version, never a connection, so a fork costs no
access to a store. A `write` runs its function on a new private branch. When the
task goes on, the world has the new version; if the function throws or the task is
cancelled before that, the write has not happened.

**Your function can run more than once**, when another task of the world wrote
first or the world was forked in between. Use only what it is given, wait for what
you start, commit what you change, and return plain data: not a connection,
nor a lazy sequence over one. It can't call `view` or `write` itself.

`view` and `write` are for task bodies. A `spin` runs again when its inputs
change, and would write again. A root world doesn't write: change the canonical
branch as you always do, then call `stores/refresh!` for the root to follow.

## Clean up

`stores/fork!` makes a fork that you close. The forks that you make below it
with `sp/fork!` share its branches, and `close!` removes them all. Nothing is removed
while a function is still running or an inner `stores/fork!` is still open:

```clojure
(let [k (stores/close! try-out)]       ; doesn't wait
  (stores/await-closed k 10000))       ; => {:status :deleted}
```

Otherwise the status names what it is waiting for. If a removal failed, the status is `:failed`
with the reason, and calling `close!` again tries again. To do something of your own,
pass `:before` and `:after` to `stores/fork!`: functions that run once before the
branches are removed, and after.

After a crash, `stores/leftovers` lists private branches by the session that made
them, and `stores/remove-session!` removes those of a process that has ended.

## What your store has to keep

While a world uses a store:

- its canonical branch may only grow: no reset to an older version;
- a collection must keep the history of every branch. For Datahike, don't pass
  a `remove-before` date. For Git, don't run `git gc` or `git prune`.

A version that is gone raises `:org.replikativ.spindel.stores/version-gone`; it is never read as empty.

## Git

```clojure
(require '[org.replikativ.spindel.stores.git :refer [git git-store]])
(stores/register! root "code" (git-store "/path/to/repo" "main"))

(stores/write "code" (fn [dir]                       ; a worktree of its own
                       (spit (str dir "/a.txt") "a")
                       (git dir "add" ".")
                       (git dir "commit" "-m" "Add a") nil))
(stores/view "code" (fn [{:keys [dir commit]}] (git dir "show" (str commit ":a.txt"))))
```

A write that leaves uncommitted files is refused.

## Not there yet

Bringing a fork's versions into its parent or into the canonical branch is
specified, but not implemented. For another store, implement the protocol
`org.replikativ.spindel.stores.store/Store`. The exact rules are in the
[engine specification](engine-spec.md#world-stores).
