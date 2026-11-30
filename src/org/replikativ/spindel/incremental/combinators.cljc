(ns org.replikativ.spindel.incremental.combinators
  "Legacy cached combinators. State diffs describe changes from the last
   output. Input deltas are advisory until their baseline matches the last
   input at the site."
  (:refer-clojure :exclude [filter map reduce])
  (:require [org.replikativ.spindel.engine.core :as ec]
            [org.replikativ.spindel.incremental.algebra :as a]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.incremental.sequence-algebra :as sa]))

;; =============================================================================
;; Address-based caching scaffold
;; =============================================================================

(defn- combinator-address
  "Stable address derived from a source-loc map. Same source-loc → same
   address; addresses don't collide across files or call sites."
  [source-loc]
  (keyword (str "comb-" (:file source-loc) "-" (:line source-loc) "-" (:column source-loc))))

(defn- with-cache
  "Run compute at the call site of source-loc. The cached output is kept
   only when the source certifies no change from the input this site last
   consumed, under the same algebra, version and params. compute receives
   the source's new value and the previous per-key memo."
  [source-loc algebra params source compute]
  (let [addr (combinator-address source-loc)
        prev (ec/get-state [:incremental addr])
        src (iv/as-interval source)
        new (iv/get-new src)
        keep? (and prev (= params (:params prev))
                   (iv/matches-baseline? src (:input prev) (:algebra prev) (:version prev))
                   (iv/no-change? src))
        old (when prev (iv/get-new (:output prev)))
        [result by-key] (if keep?
                          [old (:by-key prev)]
                          (compute new (:by-key prev)))
        out (cond
              (nil? prev) (iv/typed-interval algebra result)
              keep? (iv/typed-interval algebra old old (a/empty-deltas algebra {:value old}))
              :else (iv/typed-interval algebra old result (a/state-diff algebra old result)))]
    (ec/swap-state! [:incremental addr]
                    (constantly {:input new :algebra (:algebra src) :version (:version src)
                                 :output out :params params :by-key by-key}))
    out))

(defn ^:no-doc map*
  "Apply f to each source item. Output algebra: sequence."
  [source-loc f source]
  (with-cache source-loc sa/sequence-algebra [f] source
    (fn [new _] [(mapv f new) nil])))

(defn ^:no-doc map [f source]
  (map* {:file "unknown" :line 0 :column 0} f source))

(defn ^:no-doc filter*
  "Retain the source items that match pred. Output algebra: sequence."
  [source-loc pred source]
  (with-cache source-loc sa/sequence-algebra [pred] source
    (fn [new _] [(filterv pred new) nil])))

(defn ^:no-doc filter [pred source]
  (filter* {:file "unknown" :line 0 :column 0} pred source))

(defn ^:no-doc reduce*
  "Fold the source items with rf and init. Output algebra: scalar."
  [source-loc rf init source]
  (with-cache source-loc a/scalar-algebra [rf init] source
    (fn [new _] [(clojure.core/reduce rf init new) nil])))

(defn ^:no-doc reduce [rf init source]
  (reduce* {:file "unknown" :line 0 :column 0} rf init source))

(defn ^:no-doc slice*
  "Slice the source in [start, end). Window may be a map or interval."
  [source-loc window source]
  (let [w (iv/get-new window)]
    (with-cache source-loc sa/sequence-algebra [w] source
      (fn [new _]
        (let [len (count new)
              start (max 0 (min (:start w 0) len))
              end (max start (min (:end w 0) len))]
          [(if (= start end) [] (subvec new start end)) nil])))))

(defn ^:no-doc slice [window source]
  (slice* {:file "unknown" :line 0 :column 0} window source))

(defn ^:no-doc for-each*
  "Map transform-fn over the source, reusing the previous output of an
   equal item at the same key. Output algebra: sequence."
  [source-loc key-fn transform-fn source]
  (with-cache source-loc sa/sequence-algebra [key-fn transform-fn] source
    (fn [new prev-by-key]
      (clojure.core/reduce
       (fn [[values by-key] item]
         (let [k (key-fn item)
               [prev-input prev-output] (get prev-by-key k)
               result (if (and (some? prev-input) (= prev-input item))
                        prev-output
                        (transform-fn item))]
           [(conj values result) (assoc by-key k [item result])]))
       [[] {}]
       new))))

(defn ^:no-doc for-each [key-fn transform-fn source]
  (for-each* {:file "unknown" :line 0 :column 0} key-fn transform-fn source))

;; =============================================================================
;; Macros — capture source-loc from caller for stable per-call-site addressing.
;; =============================================================================

#?(:clj
   (defmacro imap
     "Incremental map: `(imap f source)`."
     [f source]
     (let [source-loc {:file *file*
                       :line (:line (meta &form))
                       :column (:column (meta &form))}]
       `(map* ~source-loc ~f ~source))))

#?(:clj
   (defmacro ifilter
     "Incremental filter: `(ifilter pred source)`."
     [pred source]
     (let [source-loc {:file *file*
                       :line (:line (meta &form))
                       :column (:column (meta &form))}]
       `(filter* ~source-loc ~pred ~source))))

#?(:clj
   (defmacro ireduce
     "Incremental reduce: `(ireduce rf init source)`. The 5-arg form
      from the previous iteration (with explicit enter/exit fns) is
      removed; the new implementation recomputes the fold from source-
      new whenever there's any change. Wrap an expensive `rf`'s input
      in `for-each*` for per-element memoisation."
     [rf init source]
     (let [source-loc {:file *file*
                       :line (:line (meta &form))
                       :column (:column (meta &form))}]
       `(reduce* ~source-loc ~rf ~init ~source))))

#?(:clj
   (defmacro islice
     "Incremental slice: `(islice {:start :end} source)`."
     [window source]
     (let [source-loc {:file *file*
                       :line (:line (meta &form))
                       :column (:column (meta &form))}]
       `(slice* ~source-loc ~window ~source))))

#?(:clj
   (defmacro ifor-each
     "Incremental keyed map: `(ifor-each key-fn transform-fn source)`."
     [key-fn transform-fn source]
     (let [source-loc {:file *file*
                       :line (:line (meta &form))
                       :column (:column (meta &form))}]
       `(for-each* ~source-loc ~key-fn ~transform-fn ~source))))
