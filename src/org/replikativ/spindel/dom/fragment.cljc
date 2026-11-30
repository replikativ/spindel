(ns org.replikativ.spindel.dom.fragment
  "KeyedFragment, the representation of a keyed list in the vdom.

  `ifor-each` returns a KeyedFragment of the rendered item vnodes; the
  parent element keeps it in a `:keyed` slot and flattens its items into
  its children. Engine-v2 fragments also carry their call-site `:addr` and
  `:keys`, one key per item, which the commit orders by.")

;; =============================================================================
;; KeyedFragment Record
;; =============================================================================

(defrecord KeyedFragment
           [items   ; Vector of vnodes
            deltas] ; Vector of deltas (internal to this fragment)

  ;; Implement IDeref for convenient access to items
  #?(:clj clojure.lang.IDeref :cljs IDeref)
  (#?(:clj deref :cljs -deref) [_]
    items))

;; =============================================================================
;; Constructors
;; =============================================================================

(defn keyed-fragment
  "Create a KeyedFragment with items and optional deltas.

  Args:
    items - Vector of vnodes
    deltas - Vector of delta maps (default: nil)"
  ([items]
   (->KeyedFragment items nil))
  ([items deltas]
   (->KeyedFragment items deltas)))

(defn keyed-fragment?
  "Check if x is a KeyedFragment."
  [x]
  (instance? KeyedFragment x))

;; =============================================================================
;; Accessors
;; =============================================================================

(defn fragment-items
  "Get the items vector from a KeyedFragment."
  [fragment]
  (:items fragment))

(defn fragment-deltas
  "Get the deltas from a KeyedFragment."
  [fragment]
  (:deltas fragment))
