# Incremental collections

Signals hold ordinary values. A computation can use `track` to read the current value together with a baseline and, when available, shallow edits from that baseline.

## Intervals

`org.replikativ.spindel.incremental.interval` provides `get-old`, `get-new`, `get-deltas`, and `baseline?`. The first read has no baseline. A present old endpoint can itself be nil, so check `baseline?` when this distinction matters. A tracked interval also exposes `:old-version` and `:version` for source provenance. Ordinary maps with interval-like keys remain ordinary values.

Deltas describe the interval's endpoints.

| Delta | Meaning |
| --- | --- |
| nil | Unknown edits. Recompute from the new endpoint. |
| Empty delta for that algebra, with equal endpoints | The value did not change. |
| Valid non-empty delta | Applying it to the old endpoint produces the new endpoint. |

A consumer applying deltas against cached state needs a matching old endpoint, matching old version when available, and the same delta algebra. Recompute if any of these checks fails. `track` provides source deltas when the engine retains the necessary edit history. To construct intervals manually, use `(iv/interval new)` for a first read, `(iv/interval old new deltas)` when the baseline is known, or `(iv/unchanged value)` for an unchanged value.

## Record collection updates

Use `swap-recording-deltas!` to run a mutation against a clean, shallow delta-tracking view. Operations on that view record top-level edits. A nested edit, such as updating a vector within a map, is recorded as a change to the enclosing map entry. The resulting signal value is plain data. Use `write!` for ordinary signal replacement when you have the new value without a record of edits.

```clojure
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.incremental :as i]
         '[org.replikativ.spindel.incremental.interval :as iv])

(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [items (sp/signal [1 2])
            doubled (sp/spin (i/imap #(* 2 %) (sp/track items)))
            before (iv/get-new (sp/value doubled))]
        (i/swap-recording-deltas! items conj 3)
        [before (iv/get-new (sp/value doubled))]))
    (finally (sp/release-world! w))))
;; => [[2 4] [2 4 6]] (JVM)
```

A shallow map edit such as adding `:b` with value `2` is recorded as `{:delta :add :path [:b] :value 2}`. The `org.replikativ.spindel.incremental.deltaable` namespace also provides explicit map, vector, and set wrappers, plus vector operations such as `insert-at`, `remove-at`, and `move-to`.

## Typed delta algebra

A typed interval carries an `:algebra`. The algebra defines its identity delta, state diff, application, and composition. Use `scalar-algebra` from `org.replikativ.spindel.incremental.algebra` for scalar replacement and `sequence-algebra` from `org.replikativ.spindel.incremental.sequence-algebra` for ordered collection changes.

| Combinator | Output |
| --- | --- |
| `(imap f input)` | Map each supplied endpoint through `f`, yielding a sequence interval. |
| `(ifilter pred input)` | Filter both endpoints, yielding a sequence interval. |
| `(ireduce rf init input)` | Reduce each endpoint independently from `init`, yielding a scalar interval. |
| `(islice window input)` | Take a clamped `[start, end)` slice. An interval-valued window can supply different bounds for the old and new endpoints. |

These functions transform the supplied endpoints and compute a diff under the output algebra. A raw input produces a new endpoint without a baseline. If a function, captured value, or window changes, the transformed old endpoint may differ from the output that the consumer last received.

## Keyed computations

Use `for-keyed` inside a computation to run one child computation per item. The result follows collection order. Reordering can reuse children with the same keys and captures. Use stable distinct keys when items should keep their identities independently of position. Equal keys are positional within the key.

```clojure
(let [w (sp/world)]
  (try
    (sp/with-world w
      (let [items (sp/signal [{:id :a :n 2} {:id :b :n 3}])
            sums (sp/spin
                   (i/for-keyed [item (sp/track items) :key :id]
                     (* 10 (:n item))))]
        (sp/value sums)))
    (finally (sp/release-world! w))))
;; => [20 30] (JVM)
```

For keyed DOM lists, use `org.replikativ.spindel.dom.foreach/ifor-each`. DOM keys must be distinct and neither nil nor false.
