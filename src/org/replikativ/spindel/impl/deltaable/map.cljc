(ns ^:no-doc org.replikativ.spindel.impl.deltaable.map
  "DeltaableMap - map with top-level delta tracking.

   Tracks assoc, dissoc, and other top-level map operations as deltas.
   Inner values are stored as-is (no deep wrapping)."
  (:require [org.replikativ.spindel.incremental.deltaable.protocols :as proto]))

#?(:clj
   (deftype ^:no-doc DeltaableMap [m deltas _meta recording]
     ;; NO path field - always top-level
     ;; NO nested wrapping - inner values are plain

     proto/PDeltaable
     (get-deltas [_]
       "Returns sequence of deltas from this operation"
       deltas)
     (deltaable? [_]
       "DeltaableMap is a deltaable collection"
       true)

     clojure.lang.IPersistentCollection
     (cons [this o]
       "Add a map entry, a [k v] vector or every entry of a map, as a
        persistent map does (merge conjoins maps)"
       (cond
         (map-entry? o) (.assoc this (key o) (val o))
         (vector? o) (if (== 2 (count o))
                       (.assoc this (nth o 0) (nth o 1))
                       (throw (IllegalArgumentException. "Vector arg to map conj must be a pair")))
         :else (reduce (fn [acc e] (.assoc ^DeltaableMap acc (key e) (val e))) this (seq o))))

     (empty [this]
       "Return empty deltaable map"
       (if recording
         (reduce dissoc this (keys m))
         (DeltaableMap. (if (sorted? m) (empty m) {}) [] _meta nil)))

     (equiv [this other]
       "DeltaableMap only equals other DeltaableMap with same value + deltas"
       (or (identical? this other)
           (and (instance? DeltaableMap other)
                (= m (.-m other))
                (= deltas (.-deltas other)))))

     ;; IPersistentMap
     clojure.lang.IPersistentMap
     (assoc [this k v]
       "Associate key with value (records top-level delta only)"
       (let [is-update? (contains? m k)
             old-value (when is-update? (get m k))
             new-delta (if is-update?
                         {:delta :update
                          :path [k]
                          :value v
                          :old-value old-value}
                         {:delta :add
                          :path [k]
                          :value v})]
         (DeltaableMap. (assoc m k v) (conj deltas new-delta) _meta recording)))

     (without [this k]
       "Remove key from map (records top-level delta only)"
       (if (contains? m k)
         (let [old-value (get m k)
               new-delta {:delta :remove
                          :path [k]
                          :old-value old-value}]
           (DeltaableMap. (dissoc m k) (conj deltas new-delta) _meta recording))
         this))

     ;; ILookup
     clojure.lang.ILookup
     (valAt [this k]
       (get m k))
     (valAt [this k not-found]
       (get m k not-found))

     ;; Seqable
     clojure.lang.Seqable
     (seq [_] (seq m))

     ;; Associative
     clojure.lang.Associative
     (containsKey [this k]
       (contains? m k))
     (entryAt [this k]
       (when (contains? m k)
         (clojure.lang.MapEntry. k (get m k))))

     ;; Counted
     clojure.lang.Counted
     (count [_] (count m))

     ;; IObj
     clojure.lang.IObj
     (meta [_] _meta)
     (withMeta [this new-meta]
       (DeltaableMap. m deltas new-meta recording))

     ;; IDeref - convenience for unwrapping
     clojure.lang.IDeref
     (deref [_]
       "Unwrap to plain map"
       m)

     ;; IFn - enable (map :key) syntax
     clojure.lang.IFn
     (invoke [this k]
       (get m k))
     (invoke [this k not-found]
       (get m k not-found))

     ;; Iterable - needed for keys, vals, reduce, etc.
     java.lang.Iterable
     (iterator [_]
       (.iterator m))

     ;; IMapIterable - enables efficient keyIterator/valIterator
     clojure.lang.IMapIterable
     (keyIterator [_]
       (clojure.lang.RT/iter (keys m)))
     (valIterator [_]
       (clojure.lang.RT/iter (vals m)))

     ;; Object
     Object
     (toString [_]
       (str m))
     (hashCode [_]
       (.hashCode m))
     (equals [this other]
       "DeltaableMap equals other DeltaableMap if both value and deltas match.
        Use (= plain (->plain deltaable)) for plain collection comparison."
       (or (identical? this other)
           (and (instance? DeltaableMap other)
                (= m (.-m other))
                (= deltas (.-deltas other))))))

   :cljs
   (deftype ^:no-doc DeltaableMap [m deltas _meta recording]
     ;; NO nested wrapping - inner values are plain

     proto/PDeltaable
     (get-deltas [_]
       deltas)
     (deltaable? [_]
       "DeltaableMap is a deltaable collection"
       true)

     ICollection
     (-conj [this entry]
       ;; a map entry, a [k v] vector or every entry of a map, as a
       ;; persistent map does (merge conjoins maps)
       (cond
         (map-entry? entry) (-assoc this (key entry) (val entry))
         (vector? entry) (if (== 2 (count entry))
                           (-assoc this (nth entry 0) (nth entry 1))
                           (throw (js/Error. "Vector arg to map conj must be a pair")))
         :else (reduce (fn [acc e] (-assoc acc (key e) (val e))) this (seq entry))))

     IEmptyableCollection
     (-empty [this]
       (if recording
         (reduce dissoc this (keys m))
         (DeltaableMap. (if (sorted? m) (empty m) {}) [] _meta nil)))

     IEquiv
     (-equiv [this other]
       (or (identical? this other)
           (and (map? other)
                (= (count m) (count other))
                (let [other-m (if (instance? DeltaableMap other)
                                (.-m other)
                                other)]
                  (= m other-m)))))

     IAssociative
     (-assoc [this k v]
       "Associate key with value (records top-level delta only)"
       (let [is-update? (contains? m k)
             old-value (when is-update? (get m k))
             new-delta (if is-update?
                         {:delta :update
                          :path [k]
                          :value v
                          :old-value old-value}
                         {:delta :add
                          :path [k]
                          :value v})]
         (DeltaableMap. (assoc m k v) (conj deltas new-delta) _meta recording)))
     (-contains-key? [this k]
       (contains? m k))

     IMap
     (-dissoc [this k]
       "Remove key from map (records top-level delta only)"
       (if (contains? m k)
         (let [old-value (get m k)
               new-delta {:delta :remove
                          :path [k]
                          :old-value old-value}]
           (DeltaableMap. (dissoc m k) (conj deltas new-delta) _meta recording))
         this))

     ILookup
     (-lookup [this k]
       (get m k))
     (-lookup [this k not-found]
       (get m k not-found))

     ISeqable
     (-seq [_] (seq m))

     ICounted
     (-count [_] (count m))

     IMeta
     (-meta [_] _meta)

     IWithMeta
     (-with-meta [this new-meta]
       (DeltaableMap. m deltas new-meta recording))

     IDeref
     (-deref [_] m)

     IFn
     (-invoke [this k]
       (get m k))
     (-invoke [this k not-found]
       (get m k not-found))

     Object
     (toString [_]
       (str m))))
#?(:clj (doseq [v [#'->DeltaableMap]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc deltaable-map
  "Create a DeltaableMap that tracks all assoc/dissoc operations as deltas (NO deep wrapping).

   Values are stored as-is without wrapping nested collections.
   Only top-level key operations are tracked as deltas.

   Example:
     (deltaable-map {:a 1 :b 2})
     (deltaable-map {:users [{:name \"Alice\"}]})  ; Nested vectors/maps NOT wrapped"
  [coll]
  (DeltaableMap. (if (sorted? coll) coll (into {} coll)) [] nil nil))

(defn ^:no-doc deltaable-map-with-deltas
  "Create a DeltaableMap with pre-computed deltas.

   This is used when you've already computed the deltas (e.g., from attribute
   reconciliation) and want to create a DeltaableMap that carries those deltas.

   Args:
     m - The map value
     deltas - Vector of delta maps (or nil for no deltas)

   Example:
     (deltaable-map-with-deltas {:a 1} [{:delta :update :path [:a] :value 1 :old-value 0}])"
  [m deltas]
  (DeltaableMap. (into {} m) (or deltas []) nil nil))
