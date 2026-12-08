# Writing spins in Clojure and ClojureScript

Suppose the same cart runs on a server and in a browser. Adding a price should update the displayed total. Requesting a shipping quote should capture the total once. Both behaviors can live in the same Clojure namespace. The host supplies events and decides what to do with the result.

The [complete cart](../examples/src/examples/portable_cart.cljc) is a `.cljc` file. Try it from the `examples/` directory with `clojure -M` for a JVM REPL or `clojure -M -m cljs.main -re node -r` for a ClojureScript REPL with Node installed. The following REPL forms work on either host.

## Derive one value from another

Here is the cart's definition. The signal holds prices in whole units. One spin computes their sum. A second spin adds a flat shipping charge.

```clojure
;; no-check: loaded from examples/
(ns examples.portable-cart
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :refer [signal spin track task await]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn cart []
  (let [prices (signal [3 5])
        subtotal (spin (reduce + (iv/get-new (track prices))))
        total (spin (+ 2 (await subtotal)))]
    {:prices prices :total total}))
```

The namespace never mentions a world: the handles are created in whichever
world the caller selected, here the default world.

`track` reads the signal and records which input the subtotal depends on. Its interval contains the current prices. Once you have the vector, `reduce` and `+` are ordinary Clojure. In the second spin, `await` reads another computation. If its result is pending, the body suspends at that expression and continues with the value when it arrives. With demand for the total, a price change can propagate through both spins.

Load the example, set a default world and subscribe. Evaluate the write after
seeing the initial delivery.

```clojure
;; no-check: REPL session
(require '[examples.portable-cart :as cart]
         '[org.replikativ.spindel.core :refer [world set-default-world! release-world!
                                               observe! value-async deferred deliver!]])

(def w (world))
(set-default-world! w)
(def basket (cart/cart))
(defn report [value error?]
  (println (if error? :error :total) value))

(def stop! (observe! (:total basket) report))
;; prints :total 10

(swap! (:prices basket) conj 7)
;; prints :total 17
```

Creating a spin gives you a handle. Observing it keeps it active across writes. A UI can call `stop!` when a view unmounts. A one-shot caller can use `(value-async (:total basket) report)` on either host. The callback may run before that call returns. The returned function withdraws a pending read. For a blocking read at a JVM REPL, use `value`. Inside a body, `(await subtotal)` and `(track prices)` are the effect sites. Replacing them with `@subtotal` or `@prices` loses the semantics the example depends on.

## Wait for an event once

In the same namespace the quote is a task. It starts when created, waits for a deferred, and returns the total it reads after the event.

```clojure
;; no-check: part of examples.portable-cart
(defn quote-once [total ready]
  (task
    (await ready)
    (await total)))
```

Try this at either REPL after the cart prints 17.

```clojure
;; no-check: REPL session
(def ready (deferred))
(def quote-result (cart/quote-once (:total basket) ready))
(value-async quote-result report)
(deliver! ready :ready)
;; prints :total 17
```

A button handler or a server callback can deliver `ready`. A later edit to the prices updates the observed spin. Reading this task again still gives its completed quote. Keep side effects that should happen once in a task or at the host boundary. Spindel may re-execute a spin when its dependencies change.

## Put suspension where the body can see it

A helper that computes a price from plain data can be an ordinary function. A helper that may suspend can return a spin or task for its caller to await. In particular, `(mapv #(await %) handles)` puts the effect in an ordinary callback outside the enclosing body's transformation. For sequential reads, keep the effect in the lexical body with `loop` and `recur`.

```clojure
;; no-check: part of examples.portable-cart
(defn read-in-order [handles]
  (spin
    (loop [xs (seq handles) values []]
      (if xs
        (let [v (await (first xs))]
          (recur (next xs) (conj values v)))
        values))))
```

For handles whose results can be awaited together, `(spin (await-all handles))` returns a vector in input order. The loop is useful when the next read depends on a preceding result. Back at the REPL, try adding one more price after the quote has arrived. Stop the subscription first so you can see precisely what the one-shot read delivers.

```clojure
;; no-check: REPL session
(stop!)
(swap! (:prices basket) conj 3)
(value-async (cart/read-in-order [quote-result (:total basket)]) report)
;; prints :total [17 20]

;; After the callback prints the pair:
(release-world! w)
(set-default-world! nil)
```

## What crosses an asynchronous boundary?

A handle knows its world, and the engine resumes a suspended body in that world on both hosts. So a later browser event or JVM callback can capture `prices` or `ready` and use the handle directly. A callback of a world (`observe!`, `value-async`) creates new handles in that world; a callback the engine does not run, such as a browser event or a JavaScript timer, creates them in the default world. An application with several worlds selects one explicitly, `(with-world w (cart/quote-once total ready))`: a JavaScript timer or Promise callback runs after any host `binding` around the original call has ended.

For application dynamic vars, a lexical `binding` **inside** a Spindel body spans its suspension. To convey an application var from a host binding into newly created bodies on ClojureScript, declare it at namespace scope with `(convey *my-var*)` from `org.replikativ.spindel.core`. The JVM captures the creator's binding frame. Passing ordinary arguments is sufficient for the cart on both platforms.

Use [custom effects](custom-effects.md) to adapt a platform-specific callback and its cancellation to Spindel. The application can then await the adapter through the same body on each platform.
