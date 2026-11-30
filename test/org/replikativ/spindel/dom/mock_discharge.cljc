(ns org.replikativ.spindel.dom.mock-discharge
  "The old engine's mock discharge: an operation log and an address →
   element registry, no tree model. Only the old engine's DOM tests use it;
   the v2 tests use `v2.dom.mock`."
  (:require [org.replikativ.spindel.dom.discharge :as disch]))

(defrecord MockDischarge [log elements]
  disch/PDischarge

  (create-element! [_ vnode]
    (let [id (gensym "el-")]
      (swap! log conj {:op :create-element :tag (:tag vnode) :id id})
      id))

  (create-text! [_ text]
    (let [id (gensym "text-")]
      (swap! log conj {:op :create-text :text text :id id})
      id))

  (set-attribute! [_ el attr-name attr-value]
    (swap! log conj {:op :set-attr :el el :attr attr-name :value attr-value}))

  (remove-attribute! [_ el attr-name]
    (swap! log conj {:op :remove-attr :el el :attr attr-name}))

  (append-child! [_ parent child]
    (swap! log conj {:op :append-child :parent parent :child child}))

  (insert-child! [_ parent child index]
    (swap! log conj {:op :insert-child :parent parent :child child :index index}))

  (remove-child! [_ parent index]
    (swap! log conj {:op :remove-child :parent parent :index index}))

  (replace-child! [_ parent new-child index]
    (swap! log conj {:op :replace-child :parent parent :child new-child :index index}))

  (move-child! [_ parent from-idx to-idx]
    (swap! log conj {:op :move-child :parent parent :from from-idx :to to-idx}))

  (child-index-of [_ _parent _child]
    ;; No DOM model, so no answer: `apply-seq-diff!` then takes the
    ;; fragment to start at index 0 unless its caller passes the offset.
    nil)

  (set-text-content! [_ el text]
    (swap! log conj {:op :set-text :el el :text text}))

  (get-element [_ addr]
    (get @elements addr))

  (set-element! [_ addr el]
    (swap! elements assoc addr el))

  (remove-element! [_ addr]
    (swap! elements dissoc addr))

  (remove-children-range! [this parent start-idx n]
    (disch/default-remove-children-range! this parent start-idx n))

  (insert-children! [this parent children start-idx]
    (disch/default-insert-children! this parent children start-idx)))

(defn make-mock-discharge
  "Create a mock discharge for testing.

  Returns {:discharge MockDischarge :log atom :elements atom}"
  []
  (let [log (atom [])
        elements (atom {})]
    {:discharge (->MockDischarge log elements)
     :log log
     :elements elements}))
