# Custom effects

`org.replikativ.spindel.core/defeffect` defines a named CPS effect. Its handler receives a vector of evaluated arguments and an effect context, then returns an operation for the engine. Register the effect before compiling any body that calls it.

```clojure
(require '[org.replikativ.spindel.core :as sp])

(sp/defeffect checked-divide [[numerator denominator] _ctx]
  (if (zero? denominator)
    [:error (ex-info "Denominator cannot be zero" {:denominator denominator})]
    [:value (/ numerator denominator)]))

(let [w (sp/world)]
  (try
    (sp/with-world w
      (sp/value
       (sp/task
         [(checked-divide 12 3)
          (try
            (checked-divide 12 0)
            (catch clojure.lang.ExceptionInfo e
              (:denominator (ex-data e))))])))
    (finally (sp/release-world! w))))
;; => [4 0] (JVM)
```

Use `(sp/register-effect! qualified-symbol handler)` when defining the callable stub separately. The stub should throw when called outside a transformed body. Both forms register by symbol, so the compiler recognizes the effect call lexically in `spin`, `task`, or `aseq`. A plain callback has its own lexical scope and needs its own body form to use effects.

## Handler operations

| Operation | Meaning |
| --- | --- |
| `[:value v]` | Continue with `v`. |
| `[:error e]` | Continue through the body's error path with `e`. |
| `[:await h]` | Await a Spindel handle with the same dependency semantics as `await`. |
| `[:external start]` | Use the external effect's host-start protocol. |
| `[:savepoint site payload]` | Publish a [savepoint](savepoints.md) at `site`, with no address. |
| `[:savepoint site payload {:address a}]` | Publish a savepoint at `site` with address `a`; `savepoint/publish-op` builds it. |

Any other value settles `:spindel/invalid :effect` through the body's error path. With no handler for `site`, a savepoint op evaluates to `payload` itself. The address travels beside the payload: a raw handler reads `(:address pub)`, a session handler `:savepoint/address`.

The context supplies `:effect`, the stable compiled `:site`, `:frame`, `:key`, and `:path`. For addresses, pass the context to `savepoint/address`. `:run` is an opaque token for the current run: it is never nil, stays equal throughout one run, and differs between successive runs of the same frame in a world. Compare it only with `=`, because its representation is unspecified. A computation that reruns from a changed read does not execute the effects before that read again, so their results, including any token they returned, come from the earlier run. `:effect-index` is diagnostic only. A handler executes inside a world slice. Return promptly and use `:external` for callback-driven work.

For the external protocol, `start` receives one completion callback. Call it as `(complete! value)` for success or `(complete! error true)` for failure. The start function may return a zero-argument cancellation function. When cancellation returns `:joined`, the operation joins immediately. Otherwise the engine waits for its completion and discards the late result. Use [SCI integration](sci-integration.md) to explicitly expose registered effects to interpreted code.
