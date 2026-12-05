# SCI integration

On the JVM, `org.replikativ.spindel.sci` installs Spindel body macros and effects into a forkable SCI context. Run the repository with the `:sci` alias to include its pinned `org.replikativ/sci` dependency.

```clojure
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.sci :as ssci]
         '[sci.core :as sci])

(let [w (sp/world)
      ctx (ssci/install! (sci/init {:runtime-mode :forkable}))]
  (try
    (let [h (ssci/eval-string
             w ctx
             "(require '[org.replikativ.spindel.core :as sp])
              (sp/task (sp/sleep 1) (inc (sp/await (sp/spin 41))))")]
      (sp/value h 2000 :timed-out))
    (finally (sp/release-world! w))))
;; => 42
```

`install!` supplies the body surface in `org.replikativ.spindel.core`, including `spin`, `task`, `task-with`, `aseq`, `with-scope`, and `with-path`. The installed effects include `await`, `track`, `await-all`, `await-any`, `take!`, `acquire!`, `sleep`, `offload`, `external`, `await-op`, `await-finalization`, and `savepoint`. Host values and additional functions can be supplied through the SCI context configuration. The host can receive native Spindel handles from interpreted code and observe them through the normal host API.

## Capabilities and effects

Expose a registered host effect with `(ssci/expose-effect! ctx 'sandbox.effects/read-item 'my.host/read-item)` or pass an equivalent mapping as `:effects` to `install!`. The target SCI namespace becomes read-only to interpreted code, so use a dedicated namespace or load its existing definitions first. Expose an effect before compiling interpreted bodies that reference it.

The host chooses which values, operations, and interop classes the interpreter can access. A script can execute any capability the host grants it, including host callbacks. Use a curated environment for untrusted scripts. Treat world access and release authority as host capabilities.

## Interpreter selection across worlds

By default a body uses the interpreter in which it was compiled. For per-world interpreter selection, pass `:select` to `install!` or call `ssci/set-resolver!`. The resolver receives the current world and the captured interpreter at start or resume. It must return an SCI interpreter of the same lineage, such as a `sci/fork` of the original context. Distinct Spindel worlds and distinct SCI interpreter heaps require their own fork operations. The resolver runs under the world gate and must return without waiting. If it returns nil, the run fails without entering SCI.

## Slice budget

To bound an SCI adapter activation's elapsed time at SCI polling points, set `:slice-budget-ms` in `install!` and configure SCI's `:interrupt-fn` to call `ssci/check-budget!`. The default is no budget. On expiration the run fails with `:type :org.replikativ.spindel.sci/budget-exceeded` and `:hard true`. An optional `:on-abandon` callback runs off the gate with the world, run ID, open region count, and budget.

A hard abort can skip or truncate interpreted finalizers. Effects already performed persist. The budget applies to elapsed time at polling points and does not limit memory allocation.

See [World scopes](world-scopes.md) for ownership and cleanup in the host.
