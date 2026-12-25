# SCI integration

[SCI](https://github.com/babashka/sci) interprets Clojure at runtime, so an
application can run scripts it receives as data: user automations, agent
code, notebook cells. `org.replikativ.spindel.sci` installs Spindel's body
macros and effects into a forkable SCI context, so a script can create tasks
and computations, await them, and run in a world like compiled code. Start a
JVM REPL with `clojure -M:sci` from the repository root. The alias adds the
forkable `org.replikativ/sci` dependency. Keep `org.babashka/sci` off this
classpath because it provides the same namespaces.

```clojure
;; no-check: needs the :sci alias
(require '[org.replikativ.spindel.core :refer [world release-world! value]]
         '[org.replikativ.spindel.sci :as ssci]
         '[sci.core :as sci])

(let [w   (world)
      ctx (ssci/install! (sci/init {:runtime-mode :forkable}))]
  (try
    (let [h (ssci/eval-string
             w ctx
             "(ns script
                (:refer-clojure :exclude [await])
                (:require [org.replikativ.spindel.core :refer [task spin await sleep]]))
              (task (sleep 1) (inc (await (spin 41))))")]
      (value h 2000 :timed-out))
    (finally (release-world! w))))
;; => 42
```

The script gets back a native handle, which the host reads with the normal
API.

`install!` supplies the body surface in `org.replikativ.spindel.core`, including `spin`, `task`, `task-with`, `aseq`, `with-scope`, and `with-path`. The installed effects include `await`, `track`, `await-all`, `await-any`, `take!`, `acquire!`, `sleep`, `offload`, `external`, `await-op`, `await-finalization`, and `savepoint`. Host values and additional functions go in through the SCI context configuration.

## Capabilities and effects

Expose a registered host effect with `(ssci/expose-effect! ctx 'sandbox.effects/read-item 'my.host/read-item)` or pass an equivalent mapping as `:effects` to `install!`. The target SCI namespace becomes read-only to interpreted code, so use a dedicated namespace or load its existing definitions first. Expose an effect before compiling interpreted bodies that reference it.

The host chooses which values, operations, and interop classes the interpreter can access. A script can execute any capability the host grants it, including host callbacks. Use a curated environment for untrusted scripts. Treat world access and release authority as host capabilities.

## Interpreter selection across worlds

By default a body uses the interpreter in which it was compiled. For per-world interpreter selection, pass `:select` to `install!` or call `ssci/set-resolver!`. The resolver receives the current world and the captured interpreter at start or resume. It must return an SCI interpreter of the same lineage, such as a `sci/fork` of the original context. Distinct Spindel worlds and distinct SCI interpreter heaps require their own fork operations. The resolver runs under the world gate and must return without waiting. If it returns nil, the run fails without entering SCI.

For example, [Dvergr](https://github.com/replikativ/dvergr/blob/0bd511248492ca3bbdf10d4ddf8912b271330b39/src/dvergr/sandbox/interpreters.clj)
registers interpreters by world and SCI lineage. A working context gets an
`sci/fork` when Dvergr creates a managed child world. A task waiting in the
parent can then resume in the child and call a function redefined there,
while the parent keeps the original definition. The host must register the
child interpreter before the task resumes. See the
[resumption tests](../test/org/replikativ/spindel/tests/sci/world_test.clj)
for a minimal registry and both delivery orders.

## Slice budget

To bound an SCI adapter activation's elapsed time at SCI polling points, set `:slice-budget-ms` in `install!` and configure SCI's `:interrupt-fn` to call `ssci/check-budget!`. The default is no budget. On expiration the run fails with `:type :org.replikativ.spindel.sci/budget-exceeded` and `:hard true`. An optional `:on-abandon` callback runs off the gate with the world, run ID, open region count, and budget.

A hard abort can skip or truncate interpreted finalizers. Effects already performed persist. The budget applies to elapsed time at polling points and does not limit memory allocation.

## Around each activation

A task's code runs in several activations, on whichever thread resumes it. To account for what it uses, pass `:around` to `install!`: `(fn [world interpreter run] ...)` is called for each activation and must call `(run)` once, on the same thread, and return its value.

```clojure
;; no-check: needs the :sci alias
(def nanos (atom {}))

(ssci/install! ctx
               {:around (fn [w _interpreter run]
                          (let [t (System/nanoTime)]
                            (try (run)
                                 (finally (swap! nanos update w (fnil + 0) (- (System/nanoTime) t))))))})
```

It runs under the world gate, so it must not wait for another turn of the world. When one task's code runs another's directly, the calls nest.

See [World scopes](world-scopes.md) for ownership and cleanup in the host.
