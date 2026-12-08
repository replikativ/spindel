# Fork-safe atoms

Some state should follow forks without driving recomputation: a cache, a
counter, a memo of what a computation has seen. A Spindel atom keeps such
state in a world. A fork starts with the atom's value at the fork and then
changes its own copy. Use a [signal](effects.md#track) instead when a change
should re-run the computations that read it.

## Set up

```clojure
(ns atoms
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! with-world release-world! fork! in-world
                     signal write! spin track value
                     assoc-in-world! get-in-world world-state]]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def root (world))
(set-default-world! root)
```

`atom` would clash with `clojure.core/atom`, so call it as `sp/atom`.

## An atom in two worlds

```clojure
(let [cache (sp/atom [:initial])
      child (fork! root)]
  (try
    [(with-world child (swap! cache conj :child))
     @cache]
    (finally (release-world! child))))
;; => [[:initial :child] [:initial]]
```

`deref`, `swap!`, `reset!` and `compare-and-set!` work as on a Clojure atom,
and act in the current world: the default here, `child` inside
`with-world`. Construction takes metadata, `(sp/atom [] :meta {:doc "…"})`.

Isolation holds for immutable values. A mutable host object inside the atom,
or a plain Clojure atom captured by a body, is still shared between worlds.
When the atom wrapper is garbage-collected, its cells in every world of the
family are cleaned up. Values are held strongly, so a value that refers back
to its own atom keeps the atom alive: store an id instead.

## Where should state live?

| State | Use | Read with |
|---|---|---|
| a value that drives the UI or other computations | `signal` | `track`, reactively |
| a cache or counter captured by a closure | `sp/atom` | `deref` in the current world |
| named scenario settings | the world's state map | `get-in-world`, `world-state` |

An atom suits state whose identity the caller holds. The world's state map
suits named settings that independent callers should agree on, or that host
code inspects. Reading either does not subscribe: a computation needs a
signal for any change that should make it run again.

## A live quote and a hypothetical one

This checkout quote tracks the item count reactively. The unit price is a
scenario setting in the world's state map, and a memo atom records which
counts the quote has seen. A fork tries a different price without touching
the live quote:

```clojure
(defn quote-for [w item-count memo]
  (with-world w
    (spin
      (let [n (iv/get-new (track item-count))
            unit-price (get-in-world w [:pricing :unit-price])]
        (swap! memo conj n)
        (* n unit-price)))))

(assoc-in-world! root [:pricing :unit-price] 10)

(let [n       (signal 2)
      memo    (sp/atom [])
      live    (quote-for root n memo)
      initial (value live)]
  (write! n 3)
  (let [updated (value live)
        child   (fork! root)]
    (try
      (assoc-in-world! child [:pricing :unit-price] 8)
      (let [hypothetical (value (quote-for child (in-world child n) memo))]
        {:live [initial updated]
         :hypothetical hypothetical
         :live-memo @memo
         :hypothetical-memo (with-world child @memo)})
      (finally (release-world! child)))))
;; => {:live [20 30], :hypothetical 24, :live-memo [2 3], :hypothetical-memo [2 3 3]}
```

The child inherits the memo `[2 3]` at the fork and appends its own `3`; the
live memo is unchanged. If price changes should refresh the live quote too,
keep the price in a signal and track it next to the count.

## Watches

`add-watch` and `remove-watch` register callbacks in the current world. A
fork starts without the parent's watches; add a watch in the child to hear
about writes there. Signal watches follow the same rule.

```clojure
(release-world! root)
(set-default-world! nil)
```

See [Forking](forking.md) for ownership and release of worlds.
