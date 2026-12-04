# Getting started

Spindel runs reactive computations and asynchronous tasks in worlds. This guide uses a JVM REPL from a checkout of the v2 source tree. Run `clojure -M` in the checkout.

## Read a reactive computation

```clojure
(require '[org.replikativ.spindel.core :as s :refer [spin task track]]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [counter (s/signal 3)
            doubled (spin (* 2 (iv/get-new (track counter))))
            before (s/value doubled)]
        (s/write! counter 4)
        [before (s/value doubled)]))
    (finally (s/release-world! w))))
;; => [6 8]
```

The world owns the signal and the state of the computation. `spin` declares a cached computation. `value` asks it to produce a result. Inside the spin, `track` records a dependency and returns the interval at that site. `iv/get-new` reads its current value. After the signal changes, the next demand for the spin sees the updated result.

Use `s/value-async` in ClojureScript, or whenever host code should receive a result without blocking. Its callback takes `[value err?]`. When `err?` is true, the first argument is the error. The call returns a function that withdraws the wait. Use `s/observe!` for a continuing subscription and call the returned function to unsubscribe. Keep the world alive until you are done with its results and subscriptions.

## Wait for an asynchronous result

```clojure
(let [w (s/world)]
  (try
    (binding [s/*world* w]
      (let [response (s/deferred)
            result (task (str "Hello, " (s/await response)))]
        (s/deliver! response "Spindel")
        (s/value result)))
    (finally (s/release-world! w))))
;; => "Hello, Spindel"
```

A `task` starts eagerly and runs once. The `await` effect lets it suspend until the deferred is delivered. Use `await` inside a task or spin body and keep `value` at the JVM host boundary. When the wait belongs inside a higher-order callback, give it its own `task` or `spin` body.

## Where to go next

- [Concepts](concepts.md) explains demand, dependency tracking and lifetimes.
- [Forking](forking.md) shows how to read and change a branch independently.
- [API reference](api-reference.md) maps the user-facing namespaces.
