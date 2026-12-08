(ns org.replikativ.spindel.incremental.interval
  "Nominal intervals: `Interval` (shallow operations, as `track` delivers)
   and `TypedInterval` (deltas under an `:algebra`). Both expose `:old`,
   `:new` and `:deltas` by name and implement `PInterval`. Any other value,
   including a map or record with those keys, is an ordinary value: no old
   endpoint, itself as new, no deltas.

   Baseline presence is separate from the old endpoint, so an old value of
   nil is a real baseline; `(interval new)` and a first read have none.

   Deltas have three states: nil is unknown (recompute from `:new`); the
   identity of the delta vocabulary with equal endpoints certifies no
   change; anything else claims `apply(old, deltas) = new`. Deltas describe
   the interval's own endpoints. Before taking a shortcut, a consumer must
   check that `:old` is the value it last saw (and `:old-version` when
   present), that the algebra is the same and that the deltas are valid;
   otherwise it recomputes from `:new`.

   Deltas are advisory claims. The engine checks only the shape of the ops
   an application hands to `swap-deltas!`, and a manual interval's deltas
   are whatever its producer wrote, so a claim can be false even on an
   interval `track` delivered. A producer promises more than equality:
   `(reduce apply-delta old deltas)` yields `new` itself, up to the
   collection types later deltas address (`[]` -> `[1]` claimed as a
   replace by `(list 1)` is `=` but breaks an indexed `:add` after it). A
   consumer that must not fail recomputes from `:new`; checking
   `(= new (reduce apply-delta old deltas))` catches wrong values, not wrong
   shapes. Typed deltas are checked by application and equality.

   Composition (`merge-intervals`, and the shortcut of
   `as-interval-with-old`) carries known deltas across a junction only when
   both legs have the same provenance (none for manual and transformed
   intervals; a private token naming the source and the world for those
   `track` delivers to a computation) and either the first leg's new endpoint is `identical?`
   to the second leg's old one, or both legs were delivered from one source
   in one world and the versions meet. Equal endpoints are not enough.
   Otherwise the composed deltas are unknown. The token is not part of
   equality, printing or lookup. The types, factories and fields are not API, and
   `PInterval` is not an extension point (its readers are)."
  (:require [org.replikativ.spindel.incremental.algebra :as a]
            [org.replikativ.spindel.incremental.deltaable :as d]))

(defprotocol ^:no-doc PInterval
  (get-old [this] "Return the old endpoint, or nil when absent.")
  (get-new [this] "Return the new endpoint.")
  (get-deltas [this] "Return the recorded operations or algebra delta, or nil if unknown.")
  (^:no-doc has-deltas? [this] "Whether the interval carries effective operations.")
  (^:no-doc commit [this] "Advance an interval's baseline to its new endpoint (keeping its source token)."))

(def ^:private missing #?(:clj (Object.) :cljs (js-obj)))

(defn- old-endpoint [old]
  (when-not (identical? old missing) old))

(declare baseline?)

;; Equality compares baseline presence, endpoints and deltas. Source versions
;; and the source token `src` are provenance, like metadata: a computation
;; returning an interval keeps the engine's equality cutoff. `src` is
;; [family source world] of the world that delivered it (`track`), as
;; numbers, so it retains no rows; nil for every other interval (D-V3).
(deftype Interval [old-value new-value deltas old-version version src]
  PInterval
  (get-old [_] (old-endpoint old-value))
  (get-new [_] new-value)
  (get-deltas [_] deltas)
  (has-deltas? [_] (and (vector? deltas) (boolean (seq deltas))))
  (commit [_] (Interval. new-value new-value [] version version src))

  #?(:clj clojure.lang.IDeref :cljs IDeref)
  (#?(:clj deref :cljs -deref) [_] new-value)

  #?(:clj clojure.lang.ILookup :cljs ILookup)
  (#?(:clj valAt :cljs -lookup) [this k]
    (#?(:clj .valAt :cljs -lookup) this k nil))
  (#?(:clj valAt :cljs -lookup) [_ k not-found]
    (case k
      :old (old-endpoint old-value)
      :new new-value
      :deltas deltas
      :old-version old-version
      :version version
      not-found))

  #?@(:clj [Object
            (equals [_ other]
                    (and (instance? Interval other)
                         (= old-value (.-old-value ^Interval other))
                         (= new-value (.-new-value ^Interval other))
                         (= deltas (.-deltas ^Interval other))))
            (hashCode [_] (hash [old-value new-value deltas]))
            (toString [this] (pr-str this))]
      :cljs [IEquiv
             (-equiv [_ other]
                     (and (instance? Interval other)
                          (= old-value (.-old-value other))
                          (= new-value (.-new-value other))
                          (= deltas (.-deltas other))))
             IHash
             (-hash [_] (hash [old-value new-value deltas]))]))

(defn- valid-typed-deltas? [algebra old new deltas]
  (and (some? deltas)
       (try
         (= new (a/apply-deltas algebra old deltas))
         ;; any failure to apply (also a platform exception on an
         ;; unusable endpoint) means the deltas are not valid here
         (catch #?(:clj Throwable :cljs :default) _
           false))))

(deftype TypedInterval [algebra old-value new-value deltas]
  PInterval
  (get-old [_] (old-endpoint old-value))
  (get-new [_] new-value)
  (get-deltas [_] deltas)
  (has-deltas? [_]
    (and (not (identical? old-value missing))
         (valid-typed-deltas? algebra old-value new-value deltas)
         (not (a/empty-deltas? algebra deltas))))
  (commit [_]
    (TypedInterval. algebra new-value new-value
                    (a/empty-deltas algebra {:value new-value})))

  #?(:clj clojure.lang.IDeref :cljs IDeref)
  (#?(:clj deref :cljs -deref) [_] new-value)

  #?(:clj clojure.lang.ILookup :cljs ILookup)
  (#?(:clj valAt :cljs -lookup) [this k]
    (#?(:clj .valAt :cljs -lookup) this k nil))
  (#?(:clj valAt :cljs -lookup) [_ k not-found]
    (case k
      :algebra algebra
      :old (old-endpoint old-value)
      :new new-value
      :deltas deltas
      not-found))

  #?@(:clj [Object
            (equals [_ other]
                    (and (instance? TypedInterval other)
                         (= algebra (.-algebra ^TypedInterval other))
                         (= old-value (.-old-value ^TypedInterval other))
                         (= new-value (.-new-value ^TypedInterval other))
                         (= deltas (.-deltas ^TypedInterval other))))
            (hashCode [_] (hash [algebra old-value new-value deltas]))
            (toString [this] (pr-str this))]
      :cljs [IEquiv
             (-equiv [_ other]
                     (and (instance? TypedInterval other)
                          (= algebra (.-algebra other))
                          (= old-value (.-old-value other))
                          (= new-value (.-new-value other))
                          (= deltas (.-deltas other))))
             IHash
             (-hash [_] (hash [algebra old-value new-value deltas]))]))

;; Printing: a tag and the fields as a map, `:old` only with a baseline and
;; the versions only when known. No reader is registered for the tags.
(defn- print-fields [i]
  (cond-> (array-map)
    (instance? TypedInterval i) (assoc :algebra (.-algebra ^TypedInterval i))
    (baseline? i) (assoc :old (get-old i))
    true (assoc :new (get-new i) :deltas (get-deltas i))
    (some? (:old-version i)) (assoc :old-version (:old-version i))
    (some? (:version i)) (assoc :version (:version i))))

(defn- print-tag [i]
  (if (instance? TypedInterval i) "#spindel/typed-interval " "#spindel/interval "))

#?(:clj
   (do
     (defmethod print-method Interval [i ^java.io.Writer w]
       (.write w ^String (print-tag i))
       (print-method (print-fields i) w))
     (defmethod print-method TypedInterval [i ^java.io.Writer w]
       (.write w ^String (print-tag i))
       (print-method (print-fields i) w)))
   :cljs
   (extend-protocol IPrintWithWriter
     Interval
     (-pr-writer [i writer opts]
       (-write writer (print-tag i))
       (pr-writer (print-fields i) writer opts))
     TypedInterval
     (-pr-writer [i writer opts]
       (-write writer (print-tag i))
       (pr-writer (print-fields i) writer opts))))

;; The provenance token: the delivering world's family rank, the source's row
;; id and the world's id, as the engine's own (already boxed) numbers. A
;; three-field type, not a vector: one is allocated per delivery.
(deftype Src [family source world]
  #?@(:clj [Object
            (equals [_ o]
                    (and (instance? Src o)
                         (= family (.-family ^Src o)) (= source (.-source ^Src o)) (= world (.-world ^Src o))))
            (hashCode [_] (hash [family source world]))]
      :cljs [IEquiv
             (-equiv [_ o]
                     (and (instance? Src o)
                          (= family (.-family o)) (= source (.-source o)) (= world (.-world o))))
             IHash
             (-hash [_] (hash [family source world]))]))

#?(:clj (doseq [v [#'->Interval #'->TypedInterval #'->Src]] (alter-meta! v assoc :no-doc true)))

(defn interval
  "Create a shallow interval. The one-argument form has no old endpoint."
  ([new-value] (Interval. missing new-value nil nil nil nil))
  ([old-value new-value] (interval old-value new-value nil))
  ([old-value new-value deltas] (Interval. old-value new-value deltas nil nil nil)))

(defn ^:no-doc source-interval
  "The interval `track` delivers, with the provenance token of the
   delivering world's `family` rank, the `source` row id and the `world`
   id (D-V3)."
  [old new deltas old-version version family source world]
  (Interval. (if (some? old-version) old missing) new deltas old-version version
             (Src. family source world)))

(defn typed-interval
  "Create an interval under algebra. The two-argument form has no old endpoint."
  ([algebra new-value] (TypedInterval. algebra missing new-value nil))
  ([algebra old-value new-value deltas] (TypedInterval. algebra old-value new-value deltas)))

(defn typed-interval? [x] (instance? TypedInterval x))

(defn interval?
  "Whether x is a shallow or typed interval."
  [x]
  (or (instance? Interval x) (typed-interval? x)))

(defn baseline?
  "Whether the interval has an old endpoint, including a present nil."
  [x]
  (cond
    (instance? Interval x) (not (identical? missing (.-old-value ^Interval x)))
    (typed-interval? x) (not (identical? missing (.-old-value ^TypedInterval x)))
    :else false))

(defn ^:no-doc as-interval
  "Coerce to an interval. Raw values have no old endpoint. Deltaable
   collections expose their shallow operation log and current value."
  [x]
  (cond
    (interval? x) x
    (d/deltaable? x) (Interval. missing @x (d/get-deltas x) nil nil nil)
    :else (interval x)))

(extend-protocol PInterval
  #?(:clj Object :cljs default)
  (get-old [_] nil)
  (get-new [this] this)
  (get-deltas [_] nil)
  (has-deltas? [_] false)
  (commit [this] this)

  nil
  (get-old [_] nil)
  (get-new [_] nil)
  (get-deltas [_] nil)
  (has-deltas? [_] false)
  (commit [_] nil))

(defn no-change?
  "Whether the interval has equal endpoints and a valid identity delta.
   A consumer also needs to verify its own baseline before skipping work."
  [i]
  (and (baseline? i)
       (let [old (get-old i) new (get-new i) ds (get-deltas i)]
         (and (= old new)
              (if (typed-interval? i)
                (let [algebra (:algebra i)]
                  (and (some? ds)
                       (a/empty-deltas? algebra ds)
                       (valid-typed-deltas? algebra old new ds)))
                (and (vector? ds) (empty? ds)))))))

(defn unchanged
  "Construct a shallow interval with equal endpoints and no operations."
  [value]
  (interval value value []))

(defn changed?
  "Whether the interval has a baseline and the endpoints differ."
  [i]
  (and (baseline? i) (not= (get-old i) (get-new i))))

(defn ^:no-doc static?
  "Whether the value has neither a baseline nor effective operations."
  [i]
  (and (not (baseline? i)) (not (has-deltas? i))))

(defn ^:no-doc matches-baseline?
  "Whether i starts at the previously consumed value, algebra and version."
  [i value algebra version]
  (and (baseline? i)
       (= algebra (when (typed-interval? i) (:algebra i)))
       (= value (get-old i))
       (let [v (:old-version i)]
         (or (nil? v) (= version v)))))

(defn- src-of [x] (when (instance? Interval x) (.-src ^Interval x)))

(defn- junction?
  "D-V3: whether known deltas may cross from `acc`'s new endpoint to
   `next`'s old one. The tokens agree (both absent, or equal) and the
   junction is the identical value, or both legs carry the same token and
   the versions meet (one source, one world, one version: one row state).
   Equal values are not enough: equality ignores the collection type later
   deltas address."
  [acc next]
  (let [a (src-of acc)]
    (and (= a (src-of next))
         (or (identical? (get-new acc) (get-old next))
             (and (some? a)
                  (let [v (:version acc)]
                    (and (some? v) (= v (:old-version next)))))))))

(defn- shape-diff
  "A typed fallback delta from `old` to `new` that replays to `new` itself,
   or nil (unknown). A state diff under `=` elides equal values of another
   shape (`(list 1)` and `[1]`): the scalar algebra diffs under `identical?`
   instead; an algebra without that relation gives unknown deltas unless
   the endpoints are identical."
  [algebra old new]
  (cond
    (identical? old new) (a/state-diff algebra old new)
    (= algebra a/scalar-algebra) (a/state-diff algebra old new {:eq-fn identical?})
    :else nil))

(defn ^:no-doc as-interval-with-old
  "Describe current relative to prev's new endpoint. A nil prev supplies no
   baseline. `current` is kept only when it starts at prev's new endpoint
   (`matches-baseline?`) across a D-V3 junction. Otherwise the result has
   no token and deltas that replay to the new endpoint itself: none when
   the endpoints are identical, else a shallow or scalar replace, and
   unknown deltas under another algebra."
  [prev current]
  (let [i (as-interval current)]
    (if (nil? prev)
      i
      (let [old (get-new prev) new (get-new i)]
        (cond
          (and (matches-baseline? i old (when (typed-interval? prev) (:algebra prev))
                                  (when (instance? Interval prev) (:version prev)))
               (junction? prev i)) i
          (typed-interval? i) (let [algebra (:algebra i)]
                                (typed-interval algebra old new (shape-diff algebra old new)))
          ;; equal is not enough: the consumer's value may differ in shape
          (identical? old new) (unchanged new)
          :else (interval old new [{:delta :replace :old-value old :value new}]))))))

(defn ^:no-doc derive-interval
  "Create a shallow output interval based on the previous output, when present."
  [prev-output new-value deltas]
  (if (some? prev-output)
    (interval (get-new prev-output) new-value deltas)
    (interval new-value)))

(defn ^:no-doc valid-deltas? [i]
  (and (baseline? i)
       (let [ds (get-deltas i)]
         (if (typed-interval? i)
           (valid-typed-deltas? (:algebra i) (get-old i) (get-new i) ds)
           (and (vector? ds)
                (or (some? (seq ds)) (= (get-old i) (get-new i))))))))

(defn merge-intervals
  "Compose contiguous intervals, retaining the first baseline and the latest
   value and version. Deltas are unknown if either leg is unknown or
   invalid, if the second leg does not start at the first's new endpoint
   (value, algebra, version), or if the junction does not carry deltas: it
   must be the identical value, or both legs come from one source in one
   world with meeting versions (D-V3). Unknown is absorbing."
  [acc next]
  (if (nil? acc)
    next
    (let [old (get-old acc)
          mid (get-new acc)
          new (get-new next)
          algebra (when (typed-interval? next) (:algebra next))
          acc-algebra (when (typed-interval? acc) (:algebra acc))
          ds (when (and (baseline? acc)
                        (matches-baseline? next mid acc-algebra (:version acc))
                        (junction? acc next)
                        (valid-deltas? acc) (valid-deltas? next))
               (if algebra
                 (a/compose-deltas algebra (get-deltas acc) (get-deltas next))
                 (into (get-deltas acc) (get-deltas next))))]
      (if algebra
        (if (baseline? acc)
          (typed-interval algebra old new ds)
          (typed-interval algebra new))
        ;; the second leg's token: the common one when the deltas crossed
        (Interval. (if (baseline? acc) old missing) new ds
                   (:old-version acc) (:version next) (src-of next))))))
