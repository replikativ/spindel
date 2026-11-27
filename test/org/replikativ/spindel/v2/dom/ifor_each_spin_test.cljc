(ns org.replikativ.spindel.v2.dom.ifor-each-spin-test
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.v2.core :as v2 :refer [spin await]]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.v2.dom.mock :as mock]
            [org.replikativ.spindel.v2.dom.render-fixture :as fx]))

(deftest nested-item-components-join-in-list-order
  (fx/each-world
   (fn [env]
     (let [a (v2/deferred)
           b (v2/deferred)
           items [{:id :a :text a} {:id :b :text b}]
           content (fn [text] (el/component (el/span (await text))))
           column (fn [item] (el/component (el/div (await (content (:text item))))))
           root (spin (el/main (ifor-each :id items column)))
           ctl (fx/render! env root)
           d (:discharge (:mock env))]
       (v2/deliver! b "second")
       (fx/settle! env)
       (is (empty? (mock/children d :container)))
       (v2/deliver! a "first")
       (fx/settle! env)
       (is (= [[:main {} [:div {} [:span {} "first"]] [:div {} [:span {} "second"]]]]
              (mock/dom d :container)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))
