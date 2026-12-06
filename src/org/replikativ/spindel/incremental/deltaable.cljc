(ns org.replikativ.spindel.incremental.deltaable
  "Deltaable collections for incremental computation with SHALLOW wrapping.

   This namespace provides collections that track TOP-LEVEL changes as deltas:
   - IDeltaable: Protocol for delta tracking
   - IUnwrapDeltaable: Protocol for unwrapping deltaables to plain collections
   - DeltaableVector/Map/Set: Top-level wrappers with delta tracking
   - DeltaableValue: Simple value wrapper (no structural deltas)

   **IMPORTANT**: Deltaables only track TOP-LEVEL operations!
   - Nested collections remain plain (no deep wrapping)
   - For fine-grained tracking, use separate signals

   Note: Delta transducer functions use the `-delta` suffix (map-delta,
   filter-delta, etc.) to avoid shadowing clojure.core functions and
   namespace clashes in CLJS. Use with namespace qualification: (d/map-delta f)

   Usage:

   (let [dm (deltaable-map {:a 1 :users []})]
     (-> dm
         (assoc :b 2)              ; :add delta for :b
         (update :users conj \"Alice\"))  ; :update delta for :users (NOT for conj)
     (get-deltas dm))  ; => [{:delta :add :path [:b] :value 2}
                       ;;     {:delta :update :path [:users] :value [\"Alice\"] :old-value []}]"
  (:require [org.replikativ.spindel.incremental.deltaable.protocols :as proto]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.deltaable.vector :as dvec]
            [org.replikativ.spindel.impl.deltaable.map :as dmap]
            [org.replikativ.spindel.impl.deltaable.set :as dset])
  #?(:clj (:import [org.replikativ.spindel.impl.deltaable.vector DeltaableVector]
                   [org.replikativ.spindel.impl.deltaable.map DeltaableMap]
                   [org.replikativ.spindel.impl.deltaable.set DeltaableSet])))

;; =============================================================================
;; Re-export protocols from deltaable.protocols
;; =============================================================================

(def ^:no-doc PDeltaable proto/PDeltaable)
(def ^:no-doc PWrapDeltaable proto/PWrapDeltaable)
(def ^:no-doc PUnwrapDeltaable proto/PUnwrapDeltaable)

;; =============================================================================
;; Re-export constructors and helpers from sub-namespaces
;; =============================================================================

(def deltaable-vector dvec/deltaable-vector)
(def remove-at dvec/remove-at)
(def insert-at dvec/insert-at)
(def move-to dvec/move-to)
(def ^:no-doc filter-vec dvec/filter-vec)
(def ^:no-doc find-index dvec/find-index)
(def ^:no-doc update-first-where dvec/update-first-where)
(def ^:no-doc update-by-key dvec/update-by-key)
(def deltaable-map dmap/deltaable-map)
(def ^:no-doc deltaable-map-with-deltas dmap/deltaable-map-with-deltas)
(def deltaable-set dset/deltaable-set)

;; =============================================================================
;; Simple Value Wrapper (No Structural Deltas)
;; =============================================================================

#?(:clj
   (defrecord DeltaableValue [v]
     proto/PDeltaable
     (get-deltas [_]
       "Simple values have no structural deltas"
       nil)
     (deltaable? [_]
       "DeltaableValue is not a deltaable collection"
       false)

     clojure.lang.IDeref
     (deref [_]
       "Deref returns the wrapped value"
       v))

   :cljs
   (defrecord DeltaableValue [v]
     proto/PDeltaable
     (get-deltas [_]
       "Simple values have no structural deltas"
       nil)
     (deltaable? [_]
       "DeltaableValue is not a deltaable collection"
       false)

     IDeref
     (-deref [_]
       "Deref returns the wrapped value"
       v)))

#?(:clj (doseq [v [#'->DeltaableValue #'map->DeltaableValue]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc deltaable-value
  "Create a DeltaableValue wrapper for simple values.

   This is used for numbers, strings, keywords, etc. that don't have
   structural deltas but need to be treated uniformly with collections."
  [v]
  (->DeltaableValue v))

;; Extend protocol to everything for uniform interface

(extend-protocol proto/PDeltaable
  #?(:clj Object :cljs default)
  (get-deltas [_]
    "Non-deltaable values return nil (no structural changes)"
    nil)
  (deltaable? [_]
    "Default: not a deltaable collection"
    false)

  nil
  (get-deltas [_]
    "nil has no deltas"
    nil)
  (deltaable? [_]
    "nil is not deltaable"
    false))

;; Helper Functions

(defn ^:no-doc has-deltas?
  "Returns true if value has non-empty structural deltas.

   Returns false for:
   - nil
   - Non-deltaable values
   - Deltaable values with empty delta vector"
  [x]
  (seq (proto/get-deltas x)))

(defn ^:no-doc unwrap
  "Unwrap a deltaable value to get the raw value.

   For DeltaableValue: returns the wrapped value
   For DeltaableVector/Map/Set: returns the collection itself
   For other values: returns as-is

  Note: SignalDeltaView unwrapping is handled by signal.cljc"
  [x]
  (cond
    (instance? DeltaableValue x) (.-v x)
    :else x))

;; =============================================================================
;; Print methods - avoid multimethod dispatch ambiguity
;; =============================================================================

#?(:clj
   (do
     (defmethod print-method DeltaableVector [dv ^java.io.Writer w]
       (.write w (str (.-v ^DeltaableVector dv))))
     (defmethod print-method DeltaableMap [dm ^java.io.Writer w]
       (.write w (str (.-m ^DeltaableMap dm))))
     (defmethod print-method DeltaableSet [ds ^java.io.Writer w]
       (.write w (str (.-s ^DeltaableSet ds))))))

;; =============================================================================
;; wrap-deltaable - Extend PWrapDeltaable for all types
;; =============================================================================

(extend-protocol proto/PWrapDeltaable
  ;; Deltaable collections return themselves unchanged
  #?(:clj DeltaableVector :cljs dvec/DeltaableVector)
  (wrap-deltaable [x] x)

  #?(:clj DeltaableMap :cljs dmap/DeltaableMap)
  (wrap-deltaable [x] x)

  #?(:clj DeltaableSet :cljs dset/DeltaableSet)
  (wrap-deltaable [x] x)

  #?@(:clj
      [;; Records: this extension is shadowed. A record implements both
       ;; IRecord and IPersistentMap, and protocol dispatch on the JVM picks
       ;; the IPersistentMap extension below, so a record is wrapped like a
       ;; plain map (a DeltaableMap holding the record). Behaviour kept as is.
       clojure.lang.IRecord
       (wrap-deltaable [x] x)

       ;; Plain vectors: wrap shallowly (NO nested wrapping)
       clojure.lang.IPersistentVector
       (wrap-deltaable [x]
                       (DeltaableVector. x [] nil nil))

       ;; Plain maps: wrap shallowly (NO nested wrapping)
       ;; Note: Records don't match this due to IRecord extension above
       clojure.lang.IPersistentMap
       (wrap-deltaable [x]
                       (DeltaableMap. x [] nil nil))

       ;; Plain sets: wrap shallowly (NO nested wrapping)
       clojure.lang.IPersistentSet
       (wrap-deltaable [x]
                       (DeltaableSet. x [] nil nil))]

      :cljs
      [;; Plain vectors: wrap shallowly (NO nested wrapping). The concrete
       ;; types mirror the JVM's IPersistentVector/Map/Set extensions, so a
       ;; subvec (e.g. from remove-at) or a sorted collection records too.
       cljs.core/PersistentVector
       (wrap-deltaable [x]
                       (dvec/DeltaableVector. x [] nil nil))

       cljs.core/Subvec
       (wrap-deltaable [x]
                       (dvec/DeltaableVector. x [] nil nil))

       cljs.core/PersistentTreeMap
       (wrap-deltaable [x]
                       (dmap/DeltaableMap. x [] nil nil))

       cljs.core/PersistentTreeSet
       (wrap-deltaable [x]
                       (dset/DeltaableSet. x [] nil nil))

       ;; Plain maps: wrap shallowly (NO nested wrapping)
       cljs.core/PersistentArrayMap
       (wrap-deltaable [x]
                       (dmap/DeltaableMap. x [] nil nil))

       cljs.core/PersistentHashMap
       (wrap-deltaable [x]
                       (dmap/DeltaableMap. x [] nil nil))

       ;; Plain sets: wrap shallowly (NO nested wrapping)
       cljs.core/PersistentHashSet
       (wrap-deltaable [x]
                       (dset/DeltaableSet. x [] nil nil))])

  ;; Default: return unchanged (scalars, records, etc.)
  #?(:clj Object :cljs default)
  (wrap-deltaable [x] x)

  nil
  (wrap-deltaable [_] nil))

(defn ^:no-doc wrap-nested
  "DEPRECATED: Shallow wrapping doesn't need wrap-nested anymore.

   This function is kept for backwards compatibility but now just
   calls wrap-deltaable without path parameter.

   With shallow wrapping architecture, nested collections are NOT wrapped.
   Only use this if you explicitly want to wrap a value as top-level deltaable."
  [x path]
  (proto/wrap-deltaable x))

(defn ^:no-doc clear-deltas
  "Return a copy of deltaable collection with deltas cleared (O(1) operation).

   This creates a new deltaable with the same inner value but empty delta vector.
   Since we use shallow wrapping, this is O(1) - just creates new wrapper.
   Used by the runtime after propagating deltas to observers."
  [deltaable]
  (cond
    (instance? #?(:clj DeltaableVector :cljs dvec/DeltaableVector) deltaable)
    #?(:clj  (DeltaableVector. (.-v ^DeltaableVector deltaable) [] (.-_meta ^DeltaableVector deltaable) nil)
       :cljs (dvec/DeltaableVector. (.-v deltaable) [] (.-_meta deltaable) nil))

    (instance? #?(:clj DeltaableMap :cljs dmap/DeltaableMap) deltaable)
    #?(:clj  (DeltaableMap. (.-m ^DeltaableMap deltaable) [] (.-_meta ^DeltaableMap deltaable) nil)
       :cljs (dmap/DeltaableMap. (.-m deltaable) [] (.-_meta deltaable) nil))

    (instance? #?(:clj DeltaableSet :cljs dset/DeltaableSet) deltaable)
    #?(:clj  (DeltaableSet. (.-s ^DeltaableSet deltaable) [] (.-_meta ^DeltaableSet deltaable) nil)
       :cljs (dset/DeltaableSet. (.-s deltaable) [] (.-_meta deltaable) nil))

    :else
    deltaable))

;; =============================================================================
;; IUnwrapDeltaable Protocol Implementations
;; =============================================================================

(defn- empty-plain
  "An empty collection for an unwrapped copy of `coll`: a sorted collection
   keeps its kind and comparator, anything else becomes `plain`. Like the
   plain case, the copy carries no metadata."
  [coll plain]
  (if (sorted? coll) (with-meta (empty coll) nil) plain))

;; Deltaable collections unwrap recursively
(extend-protocol proto/PUnwrapDeltaable
  #?(:clj DeltaableVector :cljs dvec/DeltaableVector)
  (unwrap-deltaable [x]
    (mapv proto/unwrap-deltaable #?(:clj (.deref x) :cljs (-deref x))))

  #?(:clj DeltaableMap :cljs dmap/DeltaableMap)
  (unwrap-deltaable [x]
    (let [m #?(:clj (.deref x) :cljs (-deref x))]
      (into (empty-plain m {}) (clojure.core/map (fn [[k v]] [k (proto/unwrap-deltaable v)])) m)))

  #?(:clj DeltaableSet :cljs dset/DeltaableSet)
  (unwrap-deltaable [x]
    (let [s #?(:clj (.deref x) :cljs (-deref x))]
      (into (empty-plain s #{}) (clojure.core/map proto/unwrap-deltaable) s)))

  ;; Default: plain values pass through unchanged
  #?(:clj Object :cljs default)
  (unwrap-deltaable [x] x)

  ;; Handle nil explicitly
  nil
  (unwrap-deltaable [_] nil))

;; =============================================================================
;; Delta Transducers - Transform delta streams
;; =============================================================================

(defn ^:no-doc map-delta
  "Delta transducer that transforms values in deltas.

   Applies f to:
   - :add delta: transforms :value
   - :update delta: transforms both :value and :old-value
   - :remove delta: passes through unchanged (no value to transform)

   Works with standard transducer composition:
     (transduce (comp (d/map-delta inc) (d/filter-delta even?)) ...)

   Example:
     (d/map-delta inc) transforms:
     {:delta :add :path [0] :value 1}
     => {:delta :add :path [0] :value 2}"
  [f]
  (fn [rf]
    (fn
      ([] (rf))
      ([result] (rf result))
      ([result delta]
       (rf result
           (case (:delta delta)
             :add (update delta :value f)
             :update (-> delta
                         (update :value f)
                         (update :old-value f))
             :remove delta))))))

(defn ^:no-doc filter-delta
  "Delta transducer that filters deltas with enter/exit semantics.

   Uses :old-value to determine if items entered or exited the filter:
   - Old passed, new passed: :update (stay in)
   - Old didn't pass, new passed: :add (entered)
   - Old passed, new didn't pass: :remove (exited)
   - Neither passed: filter out entirely

   For :add deltas (no old-value): treat as entering if pred passes
   For :remove deltas: treat as exiting if value would have passed

   Example with (d/filter-delta even?):
     {:delta :update :value 4 :old-value 3}
     => {:delta :add :value 4}  ; entered the filter

     {:delta :update :value 3 :old-value 4}
     => {:delta :remove :value 4}  ; exited the filter

     {:delta :update :value 6 :old-value 4}
     => {:delta :update :value 6 :old-value 4}  ; stayed in"
  [pred]
  (fn [rf]
    (fn
      ([] (rf))
      ([result] (rf result))
      ([result delta]
       (case (:delta delta)
         :add
         (if (pred (:value delta))
           (rf result delta)
           result)

         :remove
         ;; For remove, we don't have access to the value
         ;; Pass through - caller needs to handle
         (rf result delta)

         :update
         (let [old-pass? (pred (:old-value delta))
               new-pass? (pred (:value delta))]
           (cond
             ;; Both pass: update (stay in filter)
             (and old-pass? new-pass?)
             (rf result delta)

             ;; Entered filter: change to :add
             (and (not old-pass?) new-pass?)
             (rf result (-> delta
                            (assoc :delta :add)
                            (dissoc :old-value)))

             ;; Exited filter: change to :remove
             (and old-pass? (not new-pass?))
             (rf result (-> delta
                            (assoc :delta :remove)
                            (dissoc :old-value)))

             ;; Neither pass: filter out
             :else
             result)))))))

(defn ^:no-doc remove-delta
  "Delta transducer that removes deltas - inverse of filter-delta.

   Equivalent to (d/filter-delta (complement pred))

   Example:
     (d/remove-delta odd?) removes odd numbers from the delta stream"
  [pred]
  (filter-delta (complement pred)))

(defn ^:no-doc keep-delta
  "Delta transducer that transforms and filters in one step.

   Applies f to values, keeps only non-nil results.
   Similar semantics to filter-delta but with transformation.

   Example:
     (d/keep-delta #(when (even? %) (* 2 %)))
     Keeps only even numbers and doubles them"
  [f]
  (fn [rf]
    (fn
      ([] (rf))
      ([result] (rf result))
      ([result delta]
       (case (:delta delta)
         :add
         (let [new-val (f (:value delta))]
           (if (some? new-val)
             (rf result (assoc delta :value new-val))
             result))

         :update
         (let [old-val (f (:old-value delta))
               new-val (f (:value delta))
               old-some? (some? old-val)
               new-some? (some? new-val)]
           (cond
             ;; Both some: update
             (and old-some? new-some?)
             (rf result (-> delta
                            (assoc :value new-val)
                            (assoc :old-value old-val)))

             ;; Entered: change to :add
             (and (not old-some?) new-some?)
             (rf result (-> delta
                            (assoc :delta :add)
                            (assoc :value new-val)
                            (dissoc :old-value)))

             ;; Exited: change to :remove
             (and old-some? (not new-some?))
             (rf result (-> delta
                            (assoc :delta :remove)
                            (dissoc :old-value)))

             ;; Neither: filter out
             :else
             result))

         :remove
         (rf result delta))))))

;; =============================================================================
;; Delta Application - Apply deltas to collections
;; =============================================================================

(defn- delta-ex
  "::sp/invalid :delta for an op `apply-delta` refuses (D-V1)."
  [op msg]
  (hs/engine-made! (ex-info (str "apply-delta: " msg)
                            {:type :org.replikativ.spindel.core/invalid :reason :delta :op op})
                   :invalid))

(defn- index? [k] (and (integer? k) (<= 0 k)))

(defn- dvector? [x] (instance? #?(:clj DeltaableVector :cljs dvec/DeltaableVector) x))

(defn- fresh-vec
  "A new persistent vector of the elements of `parts`. Not a subvector: that
   would keep its backing vector, and a removed element, alive."
  [& parts]
  (persistent! (reduce (fn [t p] (reduce conj! t p)) (transient []) parts)))

(defn- vec-insert [v k x]
  (cond (>= k (count v)) (conj v x)
        (dvector? v) (dvec/insert-at v k x)
        :else (fresh-vec (subvec v 0 k) [x] (subvec v k))))

(defn- vec-remove [v k]
  (cond (dvector? v) (dvec/remove-at v k)
        ;; pop drops the last element from a persistent vector
        (and (== k (dec (count v)))
             (instance? #?(:clj clojure.lang.PersistentVector :cljs PersistentVector) v)) (pop v)
        :else (fresh-vec (subvec v 0 k) (subvec v (inc k)))))

(defn- vec-move [v i j]
  (if (dvector? v)
    (dvec/move-to v i j)
    (let [x (nth v i) without (fresh-vec (subvec v 0 i) (subvec v (inc i)))]
      (fresh-vec (subvec without 0 j) [x] (subvec without j)))))

(def ^:private clear-op {:delta :remove :path []})

(defn- clear
  "The empty value of `coll`. A wrapper keeps its log and records the clear
   itself, so its log still replays to its value (`empty` on a wrapper that
   is not recording starts a fresh log)."
  [coll]
  (cond
    (dvector? coll)
    (let [^DeltaableVector w coll]
      (#?(:clj DeltaableVector. :cljs dvec/DeltaableVector.) [] (conj (.-deltas w) clear-op) (meta w) (.-recording w)))
    (instance? #?(:clj DeltaableMap :cljs dmap/DeltaableMap) coll)
    (let [^DeltaableMap w coll m (.-m w)]
      (#?(:clj DeltaableMap. :cljs dmap/DeltaableMap.) (if (sorted? m) (empty m) {}) (conj (.-deltas w) clear-op)
                                                       (meta w) (.-recording w)))
    (instance? #?(:clj DeltaableSet :cljs dset/DeltaableSet) coll)
    (let [^DeltaableSet w coll st (.-s w)]
      (#?(:clj DeltaableSet. :cljs dset/DeltaableSet.) (if (sorted? st) (empty st) #{}) (conj (.-deltas w) clear-op)
                                                       (meta w) (.-recording w)))
    ;; a record or a map entry has no empty value
    :else (or (when-not (record? coll) (empty coll))
              (throw (delta-ex :remove "a top-level :remove needs a collection with an empty value")))))

(defn- apply-at
  "The single-level rule of `op` at `parent`, key `k` (D-V1)."
  [op parent k delta]
  (case op
    :add (cond (vector? parent) (if (index? k)
                                  (vec-insert parent k (:value delta))
                                  (throw (delta-ex op "a vector :add needs an integer index >= 0")))
               (map? parent) (assoc parent k (:value delta))
               (set? parent) (conj parent (:value delta))
               :else (throw (delta-ex op "an :add needs a vector, map or set parent")))
    :remove (cond (vector? parent) (if (and (index? k) (< k (count parent)))
                                     (vec-remove parent k)
                                     (throw (delta-ex op "a vector :remove needs an index in [0, count)")))
                  (map? parent) (dissoc parent k)
                  (set? parent) (disj parent k)
                  :else (throw (delta-ex op "a :remove needs a vector, map or set parent")))
    :update (cond (vector? parent) (if (and (index? k) (< k (count parent)))
                                     (assoc parent k (:value delta))
                                     (throw (delta-ex op "a vector :update needs an index in [0, count)")))
                  (map? parent) (assoc parent k (:value delta))
                  :else (throw (delta-ex op "an :update needs a vector or map parent")))))

(defn- addressable!
  "Throws unless every key of `ks` leads into `coll`: a map containing it or
   a vector index in range (Q10)."
  [op coll ks]
  (loop [x coll ks (seq ks)]
    (when ks
      (let [k (first ks)]
        (cond (and (map? x) (contains? x k)) (recur (get x k) (next ks))
              (and (vector? x) (index? k) (< k (count x))) (recur (nth x k) (next ks))
              :else (throw (delta-ex op "a nested path needs every intermediate key present (Q10)")))))))

(defn apply-delta
  "Reducing function applying one shallow delta (the D-V1 vocabulary) to
   `coll`, a plain collection or a deltaable wrapper (which records the
   application through its own operations):

   | op | input | applied as |
   |---|---|---|
   | `{:delta :add :path [] :value x}` | a vector or set | `conj` |
   | `{:delta :add :path [k] :value x}` | a vector (integer `k >= 0`), map, set | insert at `k` (at or past the end appends), `assoc`, `conj x` |
   | `{:delta :remove :path []}` | a collection with an empty value (not a record or map entry) | `empty` |
   | `{:delta :remove :path [k]}` | a vector (`0 <= k < count`), map, set | remove the index, `dissoc`, `disj` |
   | `{:delta :update :path [] :value x}` | any value | `x` |
   | `{:delta :update :path [k] :value x}` | a vector (`0 <= k < count`), map | `assoc` |
   | `{:delta :move :from-path [i] :to-path [j]}` | a vector, `0 <= i, j < count` | remove `i`, insert so it ends at `j` |
   | `{:delta :replace :value x}` | any value | `x` |

   `:add`, `:update` and `:replace` require `:value` (an explicit nil is a
   value). `:old-value` and a `:move`'s `:value` are informative. A longer path
   applies the single-level rule at its parent, `(get-in coll (pop path))`;
   every intermediate key must be present: a map containing it or a vector
   index in range (Q10). Anything else, including an unknown op or a
   non-vector path, throws `{:type ::sp/invalid :reason :delta :op op}`
   before any change.

   Example:
     (reduce d/apply-delta [] deltas)
     (reduce d/apply-delta (d/deltaable-vector []) deltas)"
  ([] [])  ; 0-arity: init
  ([coll] coll)  ; 1-arity: completion (identity)
  ([coll delta]  ; 2-arity: step
   (let [op (when (map? delta) (:delta delta))]
     (case op
       (:add :update :replace)
       (when-not (contains? delta :value)
         (throw (delta-ex op "the op needs a :value (nil is a value)")))
       nil)
     (case op
       :replace (:value delta)
       :move (let [from (:from-path delta) to (:to-path delta)
                   n (when (vector? coll) (count coll))
                   ok? (fn [p] (and (vector? p) (== 1 (count p)) (index? (nth p 0)) (< (nth p 0) n)))]
               (if (and n (ok? from) (ok? to))
                 (vec-move coll (nth from 0) (nth to 0))
                 (throw (delta-ex op "a :move needs a top-level vector and indices in [0, count)"))))
       (:add :remove :update)
       (let [path (:path delta)]
         (when-not (vector? path) (throw (delta-ex op "the :path must be a vector")))
         (case (count path)
           0 (case op
               :add (if (or (vector? coll) (set? coll))
                      (conj coll (:value delta))
                      (throw (delta-ex op "a top-level :add needs a vector or set")))
               :remove (if (coll? coll)
                         (clear coll)
                         (throw (delta-ex op "a top-level :remove needs a collection")))
               :update (:value delta))
           1 (apply-at op coll (nth path 0) delta)
           (let [ks (pop path)]
             (addressable! op coll ks)
             (update-in coll ks #(apply-at op % (peek path) delta)))))
       (throw (delta-ex op "unknown delta op"))))))

(defn ^:no-doc transduce-deltas
  "Transduce deltas through xf and apply to initial collection.

   Like clojure.core/transduce but specialized for delta streams:
   - xf: delta transducer (d/map-delta, d/filter-delta, etc.)
   - init: initial collection (plain or deltaable)
   - deltas: sequence of delta maps

   Example:
     ;; Process only completed todos
     (d/transduce-deltas (d/filter-delta :completed) [] deltas)

     ;; Transform and filter
     (d/transduce-deltas (comp (d/map-delta inc) (d/filter-delta even?))
                         []
                         deltas)"
  ([xf init deltas]
   (clojure.core/transduce xf apply-delta init deltas))
  ([xf init]
   (fn [deltas]
     (transduce-deltas xf init deltas))))

(defn ^:no-doc merge-deltas
  "Merge multiple delta sequences into one.

   Concatenates delta sequences in order. Useful for combining
   deltas from multiple sources or time periods.

   Example:
     (d/merge-deltas deltas1 deltas2 deltas3)"
  [& delta-seqs]
  (apply concat delta-seqs))

(defn ^:no-doc compact-deltas
  "Compact a sequence of deltas by removing redundant operations.

   Optimizations:
   - Multiple updates to same path: keep only last
   - Add followed by remove: cancel out
   - Remove followed by add: convert to update

   Note: Preserves order within non-redundant operations.

   Example:
     [{:delta :add :path [0] :value 1}
      {:delta :update :path [0] :value 2}
      {:delta :update :path [0] :value 3}]
     =>
     [{:delta :add :path [0] :value 3}]"
  [deltas]
  (let [;; Group by path
        by-path (group-by :path deltas)]
    ;; For each path, compact the operations
    (vec
     (mapcat
      (fn [[path ops]]
        (loop [result []
               [op & rest] ops]
          (if-not op
            result
            (let [last-op (peek result)]
              (cond
                ;; First operation for this path
                (nil? last-op)
                (recur (conj result op) rest)

                ;; add + remove = cancel
                (and (= :add (:delta last-op))
                     (= :remove (:delta op)))
                (recur (pop result) rest)

                ;; remove + add = update
                (and (= :remove (:delta last-op))
                     (= :add (:delta op)))
                (recur (conj (pop result)
                             (assoc op :delta :update
                                    :old-value nil))
                       rest)

                ;; Multiple updates = keep last
                (and (= :update (:delta last-op))
                     (= :update (:delta op)))
                (recur (conj (pop result)
                             (assoc op :old-value (:old-value last-op)))
                       rest)

                ;; add + update = add with new value
                (and (= :add (:delta last-op))
                     (= :update (:delta op)))
                (recur (conj (pop result)
                             (assoc last-op :value (:value op)))
                       rest)

                ;; update + remove = remove
                (and (= :update (:delta last-op))
                     (= :remove (:delta op)))
                (recur (conj (pop result) op) rest)

                ;; Otherwise keep both
                :else
                (recur (conj result op) rest))))))
      by-path))))

;; =============================================================================
;; Protocol function re-exports (MUST be after all extend-protocol calls)
;; =============================================================================
;; extend-protocol creates new function objects, so re-exports must capture
;; the final versions. Using wrapper fns ensures dispatch goes through vars.

(defn get-deltas
  "Returns sequence of deltas. See PDeltaable."
  [x]
  (proto/get-deltas x))

(defn deltaable?
  "Returns true if x is a deltaable collection. See PDeltaable."
  [x]
  (proto/deltaable? x))

(defn wrap-deltaable
  "Wrap x as a deltaable collection. See PWrapDeltaable."
  [x]
  (proto/wrap-deltaable x))

(defn unwrap-deltaable
  "Unwrap deltaable to plain collection. See PUnwrapDeltaable."
  [x]
  (proto/unwrap-deltaable x))

(defn- recording-id [x]
  (cond
    (instance? #?(:clj DeltaableVector :cljs dvec/DeltaableVector) x)
    (.-recording ^DeltaableVector x)
    (instance? #?(:clj DeltaableMap :cljs dmap/DeltaableMap) x)
    (.-recording ^DeltaableMap x)
    (instance? #?(:clj DeltaableSet :cljs dset/DeltaableSet) x)
    (.-recording ^DeltaableSet x)))

(defn ^:no-doc record-update
  "Call the updater with a clean wrapper carrying a fresh recording identity
   and return [plain-new-value operations]. Operations are nil unless the
   result descends from that wrapper."
  [old f args]
  (let [wrapped (wrap-deltaable old)
        origin #?(:clj (Object.) :cljs (js-obj))
        input (cond
                (instance? #?(:clj DeltaableVector :cljs dvec/DeltaableVector) wrapped)
                (#?(:clj DeltaableVector. :cljs dvec/DeltaableVector.)
                 @wrapped [] (meta wrapped) origin)
                (instance? #?(:clj DeltaableMap :cljs dmap/DeltaableMap) wrapped)
                (#?(:clj DeltaableMap. :cljs dmap/DeltaableMap.)
                 @wrapped [] (meta wrapped) origin)
                (instance? #?(:clj DeltaableSet :cljs dset/DeltaableSet) wrapped)
                (#?(:clj DeltaableSet. :cljs dset/DeltaableSet.)
                 @wrapped [] (meta wrapped) origin)
                :else wrapped)
        result (apply f input args)]
    [(unwrap-deltaable result)
     (when (identical? origin (recording-id result)) (get-deltas result))]))
