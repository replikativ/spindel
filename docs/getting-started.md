# Getting started

For one example you can run unchanged on the JVM and Node, see [Writing portable spins](portable-spins.md).

Start a JVM REPL with `clojure -M` from a checkout of Spindel. Evaluate the examples in order. You'll create a counter, watch a calculation update, then fork the world so you can change the counter in two branches independently.

## Create a signal and read a spin

```clojure
(require '[org.replikativ.spindel.core :as sp :refer [spin track]]
         '[org.replikativ.spindel.incremental.interval :as iv])

(def parent (sp/world))

(sp/with-world parent
  (def counter (sp/signal 3))
  (def doubled (spin (* 2 (iv/get-new (track counter))))))

(sp/value doubled)
;; => 6
```

`sp/with-world` selects the world for both creations. `counter` and `doubled` are handles that carry that world with them, so `sp/value` works outside it.

`spin` declares a cached computation. Calling `sp/value` creates demand for its result. The body calls `track`, which reads the signal and records a dependency on it. `iv/get-new` extracts the current value from the interval returned by `track`.

## Keep the result under observation

```clojure
(let [initial (promise)
      updated (promise)
      stop! (sp/observe! doubled
                        (fn [value err?]
                          (let [result (if err? [:error value] value)]
                            (if (realized? initial)
                              (deliver updated result)
                              (deliver initial result)))))]
  (try
    (let [before (deref initial 5000 :timeout)]
      (reset! counter 4)
      [before (deref updated 5000 :timeout)])
    (finally (stop!))))
;; => [6 8]
```

Signals support the familiar atom operations. Here `(reset! counter 4)` calls `sp/write!`. Use `(swap! counter inc)` for a read and update in one world operation.

The first callback gets the current result. The write invalidates the computation's result and the observation keeps the spin in demand, so it recomputes and the callback receives `8`. The promises let the REPL wait for both deliveries with a timeout. An observation reports the newest pending result and can coalesce updates when writes come faster than delivery.

Calling `stop!` removes the observation. Keep the `doubled` handle to ask for another result later. The next `sp/value` supplies its own one-shot demand.

## Fork the world and compare the results

```clojure
(let [child (sp/fork! parent)]
  (try
    (let [child-counter (sp/in-world child counter)
          child-doubled (sp/in-world child doubled)]
      (sp/write! counter 5)
      (let [at-fork (sp/value child-doubled)]
        (sp/write! child-counter 7)
        [(sp/value doubled) at-fork (sp/value child-doubled)]))
    (finally (sp/release-world! child))))
;; => [10 8 14]
```

The child inherits the counter's value of `4` at the fork. Its first demand for `child-doubled` sees that value even though the parent has already written `5`. Writing `7` to the child's counter updates only the child's result. The `finally` block requests release of the child.

When you're done with the parent, request its release too.

```clojure
(sp/release-world! parent)
```

Use `sp/on-complete` if you need to be notified when a world's shutdown and cleanup have finished.

## Read a result in ClojureScript

ClojureScript uses `sp/value-async` for a one-shot host read. This standalone namespace prints `6` and releases the world after delivery.

```clojure
(ns counter-demo
  (:require [org.replikativ.spindel.core :as sp :include-macros true]
            [org.replikativ.spindel.incremental.interval :as iv]))

(let [w (sp/world)]
  (sp/with-world w
    (let [counter (sp/signal 3)
          doubled (sp/spin (* 2 (iv/get-new (sp/track counter))))]
      (sp/value-async doubled
                     (fn [value err?]
                       (try
                         (if err?
                           (js/console.error value)
                           (println value))
                         (finally (sp/release-world! w))))))))
```

The function returned by `sp/value-async` withdraws a pending read. For continuing updates, `sp/observe!` uses the same callback signature and returns an unsubscribe function on both platforms.

## Where to go next

- [Concepts](concepts.md) follows the counter through the dependency graph.
- [Forking](forking.md) covers fork ownership, merge and savepoints.
- [Effects](effects.md) introduces asynchronous tasks and body effects.
- [API reference](api-reference.md) maps the user-facing namespaces.
