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

## Watches

Use `add-watch` and `remove-watch` for world-local callbacks. A fork starts without the parent's watches. Add a watch in the child for notifications from writes in that child. Signal watches follow the same isolation rule.

See [Forking](forking.md) for world ownership and release.
