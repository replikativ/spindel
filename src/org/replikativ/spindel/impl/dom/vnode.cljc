(ns org.replikativ.spindel.impl.dom.vnode
  "Virtual DOM node representation: predicates and constructors.

  A vnode is a map with a `:tag`: an element (`:attrs`, `:children`, the
  engine-v2 elements also `:addr` and `:slots`), a text node
  `{:tag :text :content s}` or a fragment `{:tag :fragment :children cs}`.
  Keyed lists are `dom.fragment/KeyedFragment`s.")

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

(defn make-text-vnode
  "A text vnode: `{:tag :text :content (str content)}`."
  [content]
  {:tag :text
   :content (str content)})
