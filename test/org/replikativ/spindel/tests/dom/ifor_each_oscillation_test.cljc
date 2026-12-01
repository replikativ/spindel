(ns org.replikativ.spindel.tests.dom.ifor-each-oscillation-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(deftest removing-and-restoring-a-key-preserves-the-other-elements
  (fx/each-world
   (fn [env]
     (let [base ["a" "b" "c"]
           extended (conj base "d")
           items (core/signal base)
           root (spin (el/ul (ifor-each identity (track items) (fn [x] (el/li x)))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge log]} (:mock env)
           [ul] (mock/children discharge :container)
           before (mock/children discharge ul)]
       (is (= 3 (count before)))
       (reset! log [])
       (dotimes [_ 6]
         (fx/write! env items extended)
         (let [children (mock/children discharge ul)]
           (is (= 4 (count children)))
           (is (= before (vec (take 3 children)))))
         (fx/write! env items base)
         (is (= before (mock/children discharge ul))))
       (fx/write! env items extended)
       (is (= [[:ul {} [:li {} "a"] [:li {} "b"] [:li {} "c"] [:li {} "d"]]]
              (mock/dom discharge :container)))
       (is (= {:insert-child 7 :remove-child 6}
              (frequencies (map :op (filter #(= ul (:parent %)) @log)))))
       (is (= [ul] (mock/children discharge :container)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))
