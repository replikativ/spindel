# Incremental collections

When a signal holds a list of ten thousand items and one item changes, a
computation over it should not redo ten thousand items of work. Signals still
hold ordinary values, but `track` gives a computation more than the current
value: the previous value it saw and, when known, the edits between the two.
A computation can then update its own result from those edits.

## Set up

```clojure
(ns incremental
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as sp
             :refer [world set-default-world! release-world!
                     signal write! spin track value]]
            [org.replikativ.spindel.incremental :as i]
            [org.replikativ.spindel.incremental.interval :as iv]))

(def w (world))
(set-default-world! w)
```

## Intervals

`track` returns an *interval*: the old and the new value, plus the edits
between them.

```clojure
(let [items (signal [1 2])
      seen  (spin (let [v (track items)]
                    [(iv/baseline? v) (iv/get-new v) (iv/get-deltas v)]))
      stop  (sp/observe! seen (fn [_value _error?]))
      first-read (value seen)]
  (i/swap-recording-deltas! items conj 3)
  (let [second-read (value seen)]
    (stop)
    [first-read second-read]))
;; => [[false [1 2] nil] [true [1 2 3] [{:delta :add, :path [2], :value 3}]]]
```

The first read has no baseline. After the update, the interval knows the old
value and the one edit that leads to the new one. A baseline is what the
computation itself saw last, so it needs a computation that stays demanded:
here `observe!` keeps it. Holding the handle is not enough: a computation
nobody demands loses its dependencies and starts fresh the next time it is
asked, with no baseline.

`org.replikativ.spindel.incremental.interval` provides `get-old`, `get-new`, `get-deltas`, and `baseline?`. A present old endpoint can itself be nil, so check `baseline?` when this distinction matters. A tracked interval also exposes `:old-version` and `:version` for source provenance. Ordinary maps with interval-like keys remain ordinary values.

Deltas describe the interval's endpoints.

| Delta | Meaning |
| --- | --- |
| nil | Unknown edits. Recompute from the new endpoint. |
| Empty delta for that algebra, with equal endpoints | The value did not change. |
| Valid non-empty delta | Applying it to the old endpoint produces the new endpoint. |

A consumer applying deltas against cached state needs a matching old endpoint, matching old version when available, and the same delta algebra. Recompute if any of these checks fails. `track` provides source deltas when the engine retains the necessary edit history. To construct intervals manually, use `(iv/interval new)` for a first read, `(iv/interval old new deltas)` when the baseline is known, or `(iv/unchanged value)` for an unchanged value.

## Record collection updates

`write!` replaces a signal's value without saying what changed, so the next interval has unknown deltas. Use `swap-recording-deltas!` instead to run a mutation against a clean, shallow delta-tracking view. Operations on that view record top-level edits. A nested edit, such as updating a vector within a map, is recorded as a change to the enclosing map entry. The resulting signal value is plain data.

```clojure
(let [items   (signal [1 2])
      doubled (spin (i/imap #(* 2 %) (track items)))
      before  (iv/get-new (value doubled))]
  (i/swap-recording-deltas! items conj 3)
  [before (iv/get-new (value doubled))])
;; => [[2 4] [2 4 6]]
```

A shallow map edit such as adding `:b` with value `2` is recorded as `{:delta :add :path [:b] :value 2}`. The `org.replikativ.spindel.incremental.deltaable` namespace also provides explicit map, vector, and set wrappers, plus vector operations such as `insert-at`, `remove-at`, and `move-to`.

## The shallow delta vocabulary

`apply-delta` from `org.replikativ.spindel.incremental.deltaable` applies one shallow delta and is a reducing function: `(reduce apply-delta old deltas)`. Paths are vectors. The parent of a path is `(get-in coll (pop path))`, or `coll` itself for a one-element path.

| Op | Valid input | Applied as |
| --- | --- | --- |
| `{:delta :add :path [] :value x}` | a vector or set | `conj` |
| `{:delta :add :path [k] :value x}` | a vector parent with an integer `k >= 0`, a map parent, a set parent | insert at `k` (`k >= count` appends), `assoc`, `conj x` |
| `{:delta :remove :path []}` | a collection with an empty value (not a record or map entry) | `empty`; a wrapper keeps its log and records the clear |
| `{:delta :remove :path [k]}` | a vector parent with `0 <= k < count`, a map or set parent | remove the index, `dissoc`, `disj` |
| `{:delta :update :path [] :value x}` | any value | `x` |
| `{:delta :update :path [k] :value x}` | a vector parent with `0 <= k < count`, a map parent | `assoc` |
| `{:delta :move :from-path [i] :to-path [j]}` | a top-level vector, `0 <= i, j < count` | remove `i`, then insert so that the element ends at `j` |
| `{:delta :replace :value x}` | any value | `x` |

`:add`, `:update` and `:replace` require `:value`; an explicit nil is a value. `:old-value`, and the `:value` of a `:move`, are informative. For a path longer than one, every intermediate key must be present: a map containing it, or a vector index in range. The op then applies the single-level rule at the parent. On `{:xs [1 2]}`, `{:delta :add :path [:xs 1] :value v}` inserts, giving `{:xs [1 v 2]}`; use `:update` to replace at an index. On `{}`, `{:delta :add :path [:a :b] :value 1}` throws, because `:a` is missing. Anything outside these rules, including an unknown op, throws `{:type ::sp/invalid :reason :delta :op op}` before any change. On a deltaable wrapper `apply-delta` applies through the wrapper's own operations, so the result records the delta again.

## Advisory deltas

Deltas are claims made by their producer. `track` delivers the operations recorded for the source. For `swap-deltas!` these are the operations the updater returned, and the engine checks only that they are nil or a vector. A manual interval carries whatever deltas its producer wrote. A consumer that must not act on a false claim recomputes from the new endpoint.

A producer promises that `(reduce apply-delta old deltas)` yields the new endpoint itself, up to the collection types later deltas address, not merely a value `=` to it. A step from `[]` to `[1]` described as `{:delta :replace :value (list 1)}` passes `(= new (reduce apply-delta old deltas))`, since `(= (list 1) [1])`, but an indexed `:add` that follows it is applied to a list and throws. So an equality check catches wrong values, not wrong shapes. Typed deltas are checked the same way: application under the algebra, then equality.

`merge-intervals` composes two intervals into one with the first baseline and the latest endpoint. It keeps known deltas only when the second leg starts at the first leg's new endpoint and that junction can carry them. Two intervals `track` delivered from one source in one world meet at a version. Otherwise the first leg's new endpoint must be the identical value the second leg starts from. Two equal but distinct values do not qualify. Neither do two intervals delivered in different worlds, for example in a world and its fork, or a delivered interval and a manual one. In those cases the composed deltas are unknown, and unknown deltas stay unknown through further merges.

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
(let [items (signal [{:id :a :n 2} {:id :b :n 3}])
      sums  (spin (i/for-keyed [item (track items) :key :id]
                    (* 10 (:n item))))
      before (value sums)]
  (write! items [{:id :b :n 3} {:id :a :n 4}])
  [before (value sums)])
;; => [[20 30] [30 40]]
```

For keyed DOM lists, use `org.replikativ.spindel.dom.foreach/ifor-each`. DOM keys must be distinct and neither nil nor false.

```clojure
(release-world! w)
(set-default-world! nil)
```
