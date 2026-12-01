(ns org.replikativ.spindel.tests.dom.block-editor-test
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- outline [blocks parent depth]
  (mapcat (fn [{:keys [id] :as block}]
            (cons (assoc block :depth depth) (outline blocks id (inc depth))))
          (sort-by :order (filter #(= parent (:parent %)) blocks))))

(defn- editor [source]
  (spin (el/article
         (ifor-each :id (vec (outline (iv/get-new (track source)) nil 0))
                    (fn [{:keys [id text depth]}]
                      (el/p {:id id :data-depth (str depth)} text))))))

(defn- fresh-tree [blocks]
  (fx/with-world {}
    (fn [env]
      (let [ctl (fx/render! env (editor (core/signal blocks)))
            tree (mock/dom (:discharge (:mock env)) :container)]
        (fx/unmount! env ctl)
        tree))))

(deftest incremental-editing-agrees-with-a-fresh-mount
  (fx/each-world
   (fn [env]
     (let [a {:id "a" :text "A" :order 0}
           b {:id "b" :text "B" :order 1}
           c {:id "c" :text "C" :order 2}
           nested (assoc b :parent "a")
           edited (assoc nested :text "revised")
           source (core/signal [])
           ctl (fx/render! env (editor source))
           d (:discharge (:mock env))]
       (doseq [[step blocks expected] [[:add [a b c] [["a" "0"] ["b" "0"] ["c" "0"]]]
                                       [:indent [a nested c] [["a" "0"] ["b" "1"] ["c" "0"]]]
                                       [:edit [a edited c] [["a" "0"] ["b" "1"] ["c" "0"]]]
                                       [:move [a edited (assoc c :order -1)] [["c" "0"] ["a" "0"] ["b" "1"]]]
                                       [:outdent [a (dissoc edited :parent) c] [["a" "0"] ["b" "0"] ["c" "0"]]]
                                       [:delete [a c] [["a" "0"] ["c" "0"]]]
                                       [:empty [] []]]]
         (testing (name step)
           (fx/write! env source blocks)
           (let [tree (mock/dom d :container)
                 rows (drop 2 (first tree))]
             (is (= expected (mapv #(mapv (second %) [:id :data-depth]) rows)))
             (is (= tree (fresh-tree blocks)))
             (when (= step :edit) (is (= "revised" (last (second rows))))))))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))
