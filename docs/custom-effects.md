# Custom effects

The built-in effects cover waiting for Spindel values. To make your own
operation suspendable, such as a call into a callback-based client library or
a domain step a trace should be able to record, define an effect. A body then
calls it like a function, and the engine treats the call like `await`.

## Set up

```clojure
(ns custom-effects
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world! task value defeffect]]))

(def w (world))
(set-default-world! w)
```

## Define an effect

`defeffect` defines a named effect. Its handler receives the evaluated
arguments as a vector and an effect context, and returns an *operation* that
tells the engine how to continue:

```clojure
(defeffect checked-divide [[numerator denominator] _ctx]
  (if (zero? denominator)
    [:error (ex-info "Denominator cannot be zero" {:denominator denominator})]
    [:value (/ numerator denominator)]))

(value (task [(checked-divide 12 3)
              (try
                (checked-divide 12 0)
                (catch clojure.lang.ExceptionInfo e
                  (:denominator (ex-data e))))]))
;; => [4 0]
```

Define the effect before compiling any body that calls it: the body macros
recognize effect calls by symbol, lexically. A function you pass to `map` is
not part of the body, so it needs its own `task` or `spin` to use effects.
`(sp/register-effect! qualified-symbol handler)` registers a handler for a
stub you define yourself; the stub should throw when called outside a body.

## Operations

| Operation | Meaning |
| --- | --- |
| `[:value v]` | continue with `v` |
| `[:error e]` | continue through the body's error path with `e` |
| `[:await h]` | wait for a Spindel handle, exactly like `await` |
| `[:external start]` | wait for a callback-driven operation (below) |
| `[:savepoint site payload]` | publish a [savepoint](savepoints.md) at `site`, with no address |
| `[:savepoint site payload {:address a}]` | publish with address `a`; `savepoint/publish-op` builds it |

Anything else fails the body with `::sp/invalid :effect`. With no handler for
`site`, a savepoint operation evaluates to `payload`. The address travels
beside the payload: a raw handler reads `(:address pub)`, a session handler
`:savepoint/address`.

## Wrap a callback API

A handler runs inside the world's slice and must return promptly. Work that
finishes later goes through `[:external start]`: `start` receives a completion
callback, `(complete! value)` for success or `(complete! error true)` for
failure, and may return a function that cancels the work.

```clojure
(defn fetch-price!
  "Stands in for a client library that reports through a callback."
  [sku callback]
  (future (Thread/sleep 5) (callback (case sku :apple 3 :pear 4))))

(defeffect price-of [[sku] _ctx]
  [:external (fn [complete!]
               (fetch-price! sku complete!)
               nil)])

(value (task (+ (price-of :apple) (price-of :pear))))
;; => 7
```

The completion callback may run on any thread. If the cancellation function
returns `:joined`, the operation counts as finished at once; otherwise the
engine waits for the completion and discards its result.

## The effect context

The context supplies `:effect`, the stable compiled `:site`, `:frame`, `:key`
and `:path`; pass it to `savepoint/address` to build an address. `:run` is an
opaque token for the current run: never nil, equal throughout one run,
different between successive runs of the same frame in a world. Compare it
only with `=`. A computation that reruns from a changed read does not run the
effects before that read again, so their results, including any token they
returned, come from the earlier run. `:effect-index` is for diagnostics only.

Use [SCI integration](sci-integration.md) to expose registered effects to
interpreted code.

```clojure
(release-world! w)
(set-default-world! nil)
```
