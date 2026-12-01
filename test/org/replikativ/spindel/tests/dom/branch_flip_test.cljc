(ns org.replikativ.spindel.tests.dom.branch-flip-test
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [spin await track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- branch [loading? same-key?]
  (if loading?
    (el/div {:key "page" :class "loading"} (el/p "LOADING"))
    (el/div {:key (if same-key? "page" "content") :class "loaded"} (el/section "CONTENT"))))

(deftest a-loading-view-can-change-its-structure-at-the-root-or-in-a-child
  (doseq [nested? [false true] same-key? [false true]]
    (testing (str "nested=" nested? ", same key=" same-key?)
      (fx/each-world
       (fn [env]
         (let [loading (core/signal true)
               parent-runs (atom 0)
               branch-runs (atom 0)
               child (fn [] (el/component
                             (let [loading? (iv/get-new (track loading))]
                               (swap! branch-runs inc)
                               (branch loading? same-key?))))
               root (if nested?
                      (spin (do (swap! parent-runs inc) (el/main (await (child)))))
                      (child))
               ctl (fx/render! env root)
               d (:discharge (:mock env))
               tree (fn [x] (if nested? [[:main {} x]] [x]))]
           (is (= (tree [:div {:class "loading"} [:p {} "LOADING"]]) (mock/dom d :container)))
           (fx/write! env loading false)
           (is (= (tree [:div {:class "loaded"} [:section {} "CONTENT"]]) (mock/dom d :container)))
           (is (= 2 @branch-runs))
           (when nested? (is (= 1 @parent-runs)))
           (fx/unmount! env ctl)
           (is (empty? (fx/leftovers env (:state ctl))))))))))
