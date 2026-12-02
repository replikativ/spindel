(ns org.replikativ.spindel.tests.dom.unkeyed-children-test
  "Children without keys: the items of a `for` are identified by their
   position, the items of an `ifor-each` by its key fn, also when the item
   root carries no `:key`. Regression: the items of an unkeyed `for` shared
   one address, so every update of the first item was written to the last
   one's element (the first never changed after mount)."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- chip [t] (el/span {:class "c"} t))

(def ^:private steps [["b" "a"] ["q"] ["x" "y"] [] ["w" "x"] ["w"] []])

(defn- spans [ts] (mapv (fn [t] [:span {:class "c"} t]) ts))

(defn- expected-for [ts]
  [[:div {}
    (into [:p {:class "inline"}] (spans ts))
    (into [:p {:class "nested"}] (map (fn [t] [:span {:class "c"} [:i {} t]])) ts)
    (into [:p {:class "str"}] (spans ts))
    (-> [:p {:class "sibling"} [:span {:class "s"} "head"]] (into (spans ts)) (conj [:b {} (str (count ts))]))
    (into [:p {:class "helper"}] (spans ts))
    (into [:p {:class "when"}] (when (seq ts) (spans ts)))
    (into [:p {:class "let"}] (spans ts))]])

(deftest unkeyed-for-items-are-patched-by-position
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a"])
           root (spin
                 (let [ts (iv/get-new (track texts))]
                   (el/div
                    (el/p {:class "inline"} (for [t ts] (el/span {:class "c"} t)))
                    (el/p {:class "nested"} (for [t ts] (el/span {:class "c"} (el/i t))))
                    (el/p {:class "str"} (for [t ts] (el/span {:class "c"} (str t))))
                    (el/p {:class "sibling"} (el/span {:class "s"} "head") (for [t ts] (el/span {:class "c"} t)) (el/b (str (count ts))))
                    (el/p {:class "helper"} (for [t ts] (chip t)))
                    (el/p {:class "when"} (when (seq ts) (for [t ts] (el/span {:class "c"} t))))
                    (el/p {:class "let"} (let [n (count ts)] (for [i (range n)] (el/span {:class "c"} (nth ts i))))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           first-span (fn [] (-> (mock/children discharge :container) first
                                 (->> (mock/children discharge)) first
                                 (->> (mock/children discharge)) first))]
       (is (= (expected-for ["a"]) (mock/dom discharge :container)))
       (doseq [ts steps]
         (let [before (first-span)]
           (fx/write! env texts ts)
           (is (= (expected-for ts) (mock/dom discharge :container)) (str "after " ts))
           (when (and before (seq ts))
             (is (= before (first-span)) (str "the first item's element is patched in place, after " ts)))))
       (is (empty? (fx/violations)) "the items of a for have distinct addresses")
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))

(deftest unkeyed-ifor-each-items-are-removed-and-emptied
  (fx/each-world
   (fn [env]
     (let [texts (core/signal ["a"])
           root (spin (let [ts (iv/get-new (track texts))]
                        (el/div
                         (el/p {:class "nokey"} (ifor-each identity ts (fn [t] (el/span {:class "c"} t))))
                         (el/p {:class "nokey-nested"} (ifor-each identity ts (fn [t] (el/span {:class "c"} (el/i t))))))))
           {:keys [state] :as ctl} (fx/render! env root)
           {:keys [discharge]} (:mock env)
           expected (fn [ts] [[:div {}
                               (into [:p {:class "nokey"}] (spans ts))
                               (into [:p {:class "nokey-nested"}] (map (fn [t] [:span {:class "c"} [:i {} t]])) ts)]])]
       (is (= (expected ["a"]) (mock/dom discharge :container)))
       (doseq [ts steps]
         (fx/write! env texts ts)
         (is (= (expected ts) (mock/dom discharge :container)) (str "after " ts)))
       (is (empty? (fx/violations)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env state)))))))
