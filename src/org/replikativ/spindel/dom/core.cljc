(ns org.replikativ.spindel.dom.core
  "Virtual DOM node representation: predicates and constructors.

  A vnode is a map with a `:tag`: an element (`:attrs`, `:children`, the
  engine-v2 elements also `:addr` and `:slots`), a text node
  `{:tag :text :content s}` or a fragment `{:tag :fragment :children cs}`.
  Keyed lists are `dom.fragment/KeyedFragment`s."
  (:require [org.replikativ.spindel.incremental.deltaable :as d]))

;; =============================================================================
;; VNode Predicates
;; =============================================================================

(defn vnode?
  "Check if x is a virtual DOM node (map with :tag)."
  [x]
  (and (map? x) (contains? x :tag)))

(defn text-node?
  "Check if x is a text node (has :tag :text)."
  [x]
  (and (map? x) (= (:tag x) :text)))

(defn fragment?
  "Check if x is a fragment (has :tag :fragment)."
  [x]
  (and (map? x) (= (:tag x) :fragment)))

(defn element-node?
  "Check if x is a regular element node (not text or fragment)."
  [x]
  (and (vnode? x)
       (not (text-node? x))
       (not (fragment? x))))

;; =============================================================================
;; VNode Creation
;; =============================================================================

(defn make-vnode
  "Create a new vnode with deltaable attrs and children.

  Args:
    tag: Keyword for HTML tag (e.g. :div, :span)
    attrs: Map of attributes (will be wrapped in deltaable-map)
    children: Optional vector of child vnodes

  Returns: Immutable VNode map with:
    :tag - Element tag keyword
    :key - Explicit key from attrs (for list reconciliation)
    :attrs - DeltaableMap of attributes
    :children - DeltaableVector of child vnodes
    :ref - User's ref callback function (if any)"
  ([tag attrs]
   (make-vnode tag attrs []))
  ([tag attrs children]
   (let [key-val (:key attrs)
         ref-fn (:ref attrs)
         attrs-clean (dissoc attrs :key :ref)]
     (cond-> {:tag tag
              :attrs (d/deltaable-map attrs-clean)
              :children (d/deltaable-vector (vec children))}
       key-val (assoc :key key-val)
       ref-fn (assoc :ref ref-fn)))))

(defn make-text-vnode
  "Create a text vnode. Text nodes are simple strings in the children vector."
  [content]
  {:tag :text
   :content (str content)})

(defn make-fragment-vnode
  "Create a fragment vnode (multiple children without wrapper element)."
  ([]
   (make-fragment-vnode []))
  ([children]
   {:tag :fragment
    :children (d/deltaable-vector (vec children))}))
