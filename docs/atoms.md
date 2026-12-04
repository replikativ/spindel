# Fork-safe atoms

A Spindel atom stores non-reactive state in a world. Use it for state such as a cache or counter when a fork should inherit the current value and update its own copy. Use a [signal](effects.md#track) when a change should re-run dependent computations.

## Creating and using an atom

```clojure
(require '[org.replikativ.spindel.core :as s])

(let [root (s/world)]
  (try
    (binding [s/*world* root]
      (let [cache (s/atom [:initial])
            child (s/fork! root)]
        (try
          [(binding [s/*world* child]
             (swap! cache conj :child))
           @cache]
          (finally (s/release-world! child)))))
    (finally (s/release-world! root))))
;; => [[:initial :child] [:initial]]
```

Use ordinary atom operations such as `deref`, `swap!`, `reset!`, and `compare-and-set!`. Construction accepts optional metadata as in `(s/atom [] :meta {:doc "Branch cache"})`. Access uses the current world. Bind `s/*world*` when calling from the host. An unrelated world has no state for the atom.

An atom allocates a cell in the world. Forking preserves its value at the fork point. Use immutable values for isolation, since a mutable host object stored in the atom can still be shared between worlds. A plain Clojure atom captured by a task or computation also remains shared. When the atom wrapper is collected, the runtime can clean up its cell across the world family. Atom values are held strongly, so an atom value that refers back to its wrapper keeps that wrapper reachable.

## Choose a storage location

| State | Primitive | How consumers see it |
| --- | --- | --- |
| A current value that drives the UI or another computation | `s/signal` | Read reactively with `s/track`. |
| An internal cache or counter captured by a closure | `s/atom` | Read with `deref` in the selected world. |
| Scenario settings or other named application state | World state map | Read by path with `s/get-in-world` or as a map with `s/world-state`. |

An atom is useful when the caller has its identity. The world map is useful when independent callers should agree on a named key or when host code should inspect the scenario's configuration. Reads of either are non-reactive. A computation that reads one of them needs a tracked signal for any change that should trigger another run.

### Compare a live value with a hypothetical configuration

This checkout quote tracks the item count reactively. A quote in a new world can use a different unit price and its own memo. The explicit world passed to `quote-for` selects the configuration. The count is rebound to the child with `in-world`, and the atom resolves through the child's world when read or updated.

```clojure
(require '[org.replikativ.spindel.core :as s]
         '[org.replikativ.spindel.incremental.interval :as iv])

(defn quote-for [w item-count memo]
  (binding [s/*world* w]
    (s/spin
      (let [n (iv/get-new (s/track item-count))
            unit-price (s/get-in-world w [:pricing :unit-price])]
        (swap! memo conj n)
        (* n unit-price)))))

(let [root (s/world)]
  (try
    (binding [s/*world* root]
      (s/assoc-in-world! root [:pricing :unit-price] 10)
      (let [n (s/signal 2)
            memo (s/atom [])
            live (quote-for root n memo)
            initial (s/value live)]
        (s/write! n 3)
        (let [updated (s/value live)
              child (s/fork! root)]
          (try
            (s/assoc-in-world! child [:pricing :unit-price] 8)
            (let [hypothetical (s/value (quote-for child (s/in-world child n) memo))]
              {:live [initial updated]
               :hypothetical hypothetical
               :live-memo @memo
               :hypothetical-memo (binding [s/*world* child] @memo)})
            (finally (s/release-world! child))))))
    (finally (s/release-world! root))))
;; => {:live [20 30], :hypothetical 24, :live-memo [2 3], :hypothetical-memo [2 3 3]}
```

If price changes should also refresh the live quote automatically, store the unit price in another signal and track it alongside the count.

## Watches

Use `add-watch` and `remove-watch` for world-local callbacks. A fork starts without the parent's watches. Add a watch in the child for notifications from writes in that child. Signal watches follow the same isolation rule.

See [Forking](forking.md) for world ownership and release.
