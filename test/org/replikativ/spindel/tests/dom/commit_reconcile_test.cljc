(ns org.replikativ.spindel.tests.dom.commit-reconcile-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(deftest repeated-builds-reconcile-against-the-committed-tree
  (fx/each-world
   (fn [env]
     (let [source (core/signal [])
           revision (core/signal 0)
           builds (atom 0)
           root (spin (do (track revision)
                          (swap! builds inc)
                          (el/div
                           (ifor-each :id (iv/get-new (track source))
                                      (fn [row]
                                        (el/section {:class (:class row)}
                                                    (when (:open? row) (el/ul (el/li "one")))
                                                    (el/p "stable")))))))
           ctl (fx/render! env root)
           {:keys [discharge log]} (:mock env)]
       (doseq [open? [true false true]]
         (let [tree [{:id 1 :class (if open? "open" "closed") :open? open?}]]
           (fx/write! env source tree)
           (let [before (mock/dom discharge :container)]
             (is (= [[:div {} (if open?
                                [:section {:class "open"} [:ul {} [:li {} "one"]] [:p {} "stable"]]
                                [:section {:class "closed"} [:p {} "stable"]])]] before))
             (reset! log [])
             (let [start @builds]
               (dotimes [i 5] (fx/write! env revision (inc (+ start i))))
               (is (= (+ start 5) @builds)))
             (is (= before (mock/dom discharge :container)))
             (is (empty? (filter #(#{:create-element :insert-child :remove-child :replace-child
                                     :move-child :set-attr :remove-attr} (:op %)) @log))))))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))
