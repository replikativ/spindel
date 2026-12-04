# Savepoints

A savepoint lets a task publish its continuation for a handler to resume, abandon, or replay in another world. The effect evaluates to the value the handler supplies. With no matching handler, it evaluates to its payload.

## Sessions

The `org.replikativ.spindel.savepoint` namespace manages one task and the worlds that continue it. Open a session on a world you own, install site handlers, then start the task. A handler receives a map with `:savepoint/site`, `:savepoint/payload`, `:savepoint/address`, `:savepoint/seq`, and `:savepoint/world`. Handlers run as host code after publication.

This JVM example forks a savepoint, continues the child with a different value, and resumes the original with its payload.

```clojure
(require '[org.replikativ.spindel.core :as s]
         '[org.replikativ.spindel.savepoint :as sp])

(let [w (s/world)
      published (promise)
      session (sp/open! w {:handlers {:choose #(deliver published %)}})]
  (try
    (let [t (sp/start! session
                       #(s/task (+ 100 (sp/savepoint :choose 1 {:id :choice}))))
          p (or (deref published 2000 nil)
                (throw (ex-info "Savepoint publication timed out" {})))
          branch (sp/fork p)]
      (try
        (sp/resume branch 9)
        (sp/resume p (:savepoint/payload p))
        [(s/value t 2000 :timed-out)
         (s/value (s/in-world (:savepoint/world branch) t) 2000 :timed-out)]
        (finally (sp/dispose p))))
    (finally
      (try
        (let [closed (promise)]
          ((sp/close! session) #(deliver closed [:ok %]) #(deliver closed [:error %]))
          (let [[status error] (deref closed 2000 [:timeout])]
            (case status
              :ok nil
              :error (throw error)
              :timeout (throw (ex-info "Session close timed out" {})))))
        (finally (s/release-world! w))))))
;; => [101 109] (JVM)
```

- `sp/fork` creates a pending savepoint in an independent world. A resumed publication remains an anchor until disposed.
- `sp/copy` takes a pending publication and makes a fixed number of instances. Its original computation does no further work.
- `sp/resume` continues the selected publication or instance once. `sp/abandon` cancels the suspended computation or discards an instance that has yet to run.
- `sp/dispose` drops an anchor and abandons it first if still pending.
- `sp/close!` returns a partial-cps operation. Invoking it closes admission and resolves after all session-owned child worlds complete, including children already being released. The caller still owns the root.

Handlers can subscribe to `sp/result-site`, `sp/error-site`, and `sp/abandoned-site` for terminal events. The payload is the result, error, or cancellation, respectively.

## Addresses and traces

`(sp/savepoint site payload {:id address})` supplies an explicit address. The default uses the engine's frame and occurrence key. `s/with-path` prefixes the address with its path. Explicit addresses are useful when a trace must identify the same program point after code moves. Use unique addresses within each trace.

`org.replikativ.spindel.trace/run` executes a session under a policy and records its site decisions. Supply `:anchor?` to choose which sites to retain or `:until` to stop at a pending site. `trace/replay` starts an independent execution from a retained anchor and applies a policy from there. Both return partial-cps operations. `trace/release!` gives back retained worlds and anchors, with an optional retained trace for anchors shared with another result.

## Engine publications and limits

For direct management, `s/install-handlers!` installs handlers for `(s/savepoint site payload)`. A handler receives a publication. Use `s/resume!` or `s/abandon!` on the original, `s/instantiate` and `s/activate!` on a branch, and `s/dispose!` when finished. The session wrapper adds addresses, terminal events, and ownership of its child worlds.

Handled savepoints suspend task bodies. The engine refuses publishing from a reactive computation, a nested slice, or a finalizer. An anchor retains an in-process world basis and continuation. For storage-backed subsystem history and its separate capture boundary, see [Historical worlds](historical-workspaces.md). For the runtime contract, see [Engine specification](engine-spec.md).
