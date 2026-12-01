(ns org.replikativ.spindel.tests.dom.core-test
  "The vnode representation (`dom.core`, `dom.fragment`) as the engine-v2
   elements build it, and its initial render through the discharge."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.impl.dom.vnode :as dom]
            [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.impl.dom.fragment :as frag]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.testing.dom :as mock]))

;; =============================================================================
;; VNode Creation
;; =============================================================================

(deftest test-make-text-vnode
  (testing "Text node creation"
    (let [t (dom/make-text-vnode "Hello")]
      (is (= :text (:tag t)))
      (is (= "Hello" (:content t)))))

  (testing "Text node with number"
    (let [t (dom/make-text-vnode 42)]
      (is (= "42" (:content t)))))

  (testing "el/text is the text constructor"
    (is (= (dom/make-text-vnode "x") (el/text "x")))))

;; =============================================================================
;; VNode Predicates
;; =============================================================================

(deftest test-predicates
  (let [element (el/div {:class "x"})
        text (el/text "hi")
        fragment (el/fragment (el/span "a"))
        item (el/li "a")
        keyed (frag/keyed-fragment [item])]
    (testing "vnode?"
      (is (dom/vnode? element))
      (is (dom/vnode? text))
      (is (dom/vnode? fragment))
      (is (not (dom/vnode? "string")))
      (is (not (dom/vnode? nil))))

    (testing "text-node?"
      (is (dom/text-node? text))
      (is (not (dom/text-node? element))))

    (testing "fragment?"
      (is (dom/fragment? fragment))
      (is (not (dom/fragment? element)))
      (is (not (dom/fragment? keyed)) "a keyed list is a KeyedFragment, not a :fragment vnode"))

    (testing "element-node?"
      (is (dom/element-node? element))
      (is (not (dom/element-node? text)))
      (is (not (dom/element-node? fragment))))

    (testing "keyed-fragment?"
      (is (frag/keyed-fragment? keyed))
      (is (= [item] (frag/fragment-items keyed) @keyed))
      (is (not (frag/keyed-fragment? fragment))))))

;; =============================================================================
;; Element Helpers
;; =============================================================================

(deftest test-element-helpers
  (testing "div with attrs and children"
    (let [v (el/div {:class "container"}
                    (el/span "Hello")
                    (el/span "World"))]
      (is (= :div (:tag v)))
      (is (= {:class "container"} (:attrs v)))
      (is (= 2 (count (:children v))))
      (is (= [:single :single] (mapv :type (:slots v))))))

  (testing "div without attrs"
    (let [v (el/div (el/span "Hi"))]
      (is (= :div (:tag v)))
      (is (= {} (:attrs v)))
      (is (= 1 (count (:children v))))))

  (testing "a :key is lifted out of the attrs and keys the address"
    (let [v (el/ul {:class "list"}
                   (el/li {:key "1"} "Item 1")
                   (el/li {:key "2"} "Item 2"))
          [a b] (:children v)]
      (is (= :ul (:tag v)))
      (is (= ["1" "2"] (mapv :key (:children v))))
      (is (= {} (:attrs a) (:attrs b)))
      (is (not= (:addr a) (:addr b)))))

  (testing "Text coercion"
    (let [v (el/p "Hello " 42 " times")]
      (is (= 3 (count (:children v))))
      (is (every? dom/text-node? (:children v)))
      (is (= ["Hello " "42" " times"] (mapv :content (:children v))))))

  (testing "A nil child keeps its slot and flattens to no child"
    (let [v (el/div (el/span "a") nil (el/span "b"))]
      (is (= [:single :nil :single] (mapv :type (:slots v))))
      (is (= 2 (count (:children v))))))

  (testing "Sequence flattening"
    (let [items ["A" "B" "C"]
          v (el/ul (mapv (fn [item] (el/li item)) items))]
      (is (= 3 (count (:children v)))))))

;; =============================================================================
;; Initial render through the discharge
;; =============================================================================

(deftest test-initial-render
  (testing "Initial render creates all elements"
    (let [{:keys [discharge log]} (mock/make-mock)
          app (el/div {:class "app"}
                      (el/h1 "Title")
                      (el/p "Content"))
          root (disch/render-initial! discharge app)]
      (disch/append-child! discharge :container root)
      (let [ops @log]
        (is (= 3 (count (filter #(= :create-element (:op %)) ops))))
        (is (= 2 (count (filter #(= :create-text (:op %)) ops))))
        (is (some #(and (= :set-attr (:op %))
                        (= :class (:attr %))) ops)))
      (is (= [[:div {:class "app"} [:h1 {} "Title"] [:p {} "Content"]]]
             (mock/dom discharge :container)))
      (is (= root (disch/get-element discharge (:addr app)))
          "the element is registered under the vnode's address"))))
