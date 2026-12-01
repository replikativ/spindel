(ns org.replikativ.spindel.tests.dom.hoisting-test
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.dom.ssr :as ssr]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.core :as core :refer [await spin track]]
            [org.replikativ.spindel.dom.elements :as el :refer [span]]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx])
  #?(:cljs (:require-macros [org.replikativ.spindel.tests.dom.hoisting-test :refer [expands-hoisted?]])))

#?(:clj
   (defmacro expands-hoisted? [form]
     (boolean
      (some #{'org.replikativ.spindel.dom.elements/hoisted-element}
            (tree-seq coll? seq (apply @#'el/div form &env (rest form)))))))

(deftest only-closed-literal-trees-are-hoisted
  (is (expands-hoisted? (el/div {:class "x"} (span "static") (el/element :b "bold"))))
  (is (expands-hoisted? (el/div {:style {:color "red"} :key [:a 2]} nil 1 "x")))
  (is (expands-hoisted? (el/div [(el/span "a") (el/span "b")])))
  (let [local "value"
        _tag :p
        _deferred nil
        span (fn [x] x)]
    (is (false? (expands-hoisted? (el/div (span "shadowed")))))
    (is (false? (expands-hoisted? (el/div {:class local}))))
    (is (false? (expands-hoisted? (el/div (el/span local)))))
    (is (false? (expands-hoisted? (el/div (el/element _tag "dynamic tag")))))
    (is (false? (expands-hoisted? (el/div (await _deferred)))))
    (is (= "shadowed" (span "shadowed")))
    (is (= "value" local)))
  (is (false? (expands-hoisted? (el/div (str "arbitrary call")))))
  (is (false? (expands-hoisted? (el/div {:ref (fn [_])}))))
  (is (false? (expands-hoisted? (el/div {:on-commit-deferred nil}))))
  (is (false? (expands-hoisted? (el/div {:on-click nil})))))

(defn- badge []
  (el/span {:key :badge :class "badge"} (el/b "fixed & ready")))

(defn- badges [key]
  (el/div {:key key} (badge) (badge)))

(deftest constant-vnodes-keep-their-addressed-placement
  (let [a (badge)
        one (badges :one)
        again (badges :one)
        two (badges :two)
        [left right] (:children one)]
    (is (identical? a (badge)))
    (is (= :badge (:key left) (:key right)))
    (is (apply distinct? (map :addr (into [a] (concat (:children one) (:children two))))))
    (is (not= (get-in left [:children 0 :addr]) (get-in right [:children 0 :addr])))
    (is (every? true? (map identical? (:children one) (:children again))))
    (is (= "<div><span class=\"badge\"><b>fixed &amp; ready</b></span><span class=\"badge\"><b>fixed &amp; ready</b></span></div>"
           (ssr/render-to-string one)))))

(deftest a-reactive-build-reuses-only-the-static-child
  (fx/each-world
   (fn [env]
     (let [signal (core/signal "before")
           root (spin
                 (el/div (el/aside (el/b "a static sibling"))
                         (el/p (iv/get-new (track signal)))))
           {:keys [state] :as ctl} (fx/render! env root)
           first-tree (render/committed state)]
       (fx/write! env signal "after")
       (let [next-tree (render/committed state)]
         (is (identical? (get-in first-tree [:children 0]) (get-in next-tree [:children 0])))
         (is (not (identical? (get-in first-tree [:children 1]) (get-in next-tree [:children 1]))))
         (is (= "<div><aside><b>a static sibling</b></aside><p>after</p></div>"
                (ssr/render-to-string next-tree))))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))
