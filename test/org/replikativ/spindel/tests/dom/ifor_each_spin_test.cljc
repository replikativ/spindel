(ns org.replikativ.spindel.tests.dom.ifor-each-spin-test
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.core :as core :refer [spin await]]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(deftest nested-item-components-join-in-list-order
  (fx/each-world
   (fn [env]
     (let [a (core/deferred)
           b (core/deferred)
           items [{:id :a :text a} {:id :b :text b}]
           content (fn [text] (el/component (el/span (await text))))
           column (fn [item] (el/component (el/div (await (content (:text item))))))
           root (spin (el/main (ifor-each :id items column)))
           ctl (fx/render! env root)
           d (:discharge (:mock env))]
       (core/deliver! b "second")
       (fx/settle! env)
       (is (empty? (mock/children d :container)))
       (core/deliver! a "first")
       (fx/settle! env)
       (is (= [[:main {} [:div {} [:span {} "first"]] [:div {} [:span {} "second"]]]]
              (mock/dom d :container)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))
