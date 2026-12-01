(ns org.replikativ.spindel.tests.dom.consistency-test
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.core :as core :refer [spin await track]]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- list-view [rows]
  (spin
   (el/main
    (el/h1 "Items")
    (el/ul
     (ifor-each :id (track rows)
                (fn [{:keys [title active?]}]
                  (el/li {:class (if active? "active" "idle")}
                         (el/span title)
                         (when active? (el/b "selected")))))))))

(defn- dom [env]
  (mock/dom (:discharge (:mock env)) :container))

(deftest incremental-commits-agree-with-fresh-mounts
  (fx/each-world
   (fn [env]
     (let [rows (core/signal [])
           ctl (fx/render! env (list-view rows))
           a {:id 1 :title "A"}
           b {:id 2 :title "B" :active? true}
           c {:id 3 :title "C"}
           many (mapv (fn [id] {:id id :title (str id)}) (range 100))]
       (doseq [xs [[a] [a b c] [c a b] [c (assoc a :active? true) b]
                   [(assoc b :title "B2" :active? false) c] [] many [] [a]]]
         (fx/write! env rows xs)
         (let [fresh (assoc env :mock (mock/make-mock))
               fresh-root (list-view (core/signal xs))
               fresh-ctl (fx/render! fresh fresh-root)]
           (fx/read! fresh fresh-root)
           (fx/settle! fresh)
           (is (pos? (render/revision (:state fresh-ctl))) (str (render/error (:state fresh-ctl))))
           (is (= (dom fresh) (dom env)))
           (fx/unmount! fresh fresh-ctl)
           (is (empty? (fx/leftovers fresh (:state fresh-ctl))))))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))

(deftest superseded-child-cannot-overwrite-a-newer-commit
  (fx/each-world
   (fn [env]
     (let [version (core/signal 0)
           pending (core/deferred)
           child (fn []
                   (el/component
                    (let [n (iv/get-new (track version))]
                      (el/p {:class (str n)} (if (= 1 n) (await pending) (str n))))))
           root (spin (el/main (el/header "stable") (await (child))))
           ctl (fx/render! env root)
           d (:discharge (:mock env))
           parent (first (mock/children d :container))
           children (mock/children d parent)
           frame (fn [n] [[:main {} [:header {} "stable"] [:p {:class (str n)} (str n)]]])]
       (is (= (frame 0) (dom env)))
       (fx/write! env version 1)
       (is (= (frame 0) (dom env)))
       (fx/write! env version 2)
       (is (= (frame 2) (dom env)))
       (core/deliver! pending "obsolete")
       (fx/settle! env)
       (is (= (frame 2) (dom env)))
       (is (= children (mock/children d parent)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))

(deftest repeatedly-removing-a-keyed-list-retires-its-cache
  (fx/each-world
   (fn [env]
     (let [visible (core/signal true)
           rows (core/signal [{:id 1 :title "one"}])
           root (spin (if (iv/get-new (track visible))
                        (await (list-view rows))
                        (el/aside "hidden")))
           ctl (fx/render! env root)
           store (render/store (:state ctl))
           sizes (fn [] (into {} (map (fn [[k entries]] [k (count entries)])) @store))
           initial (sizes)]
       (is (pos? (:keyed initial)))
       (dotimes [i 8]
         (fx/write! env visible false)
         (is (empty? (:keyed @store)))
         (is (= [[:aside {} "hidden"]] (dom env)))
         (fx/write! env rows [{:id (+ 2 i) :title (str i)}])
         (fx/write! env visible true)
         (is (= [[:main {} [:h1 {} "Items"] [:ul {} [:li {:class "idle"} [:span {} (str i)]]]]] (dom env)))
         (is (= initial (sizes))))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))

(deftest independently-awaited-siblings-keep-their-order-and-identity
  (fx/each-world
   (fn [env]
     (let [tick (core/signal 0)
           nav-runs (atom 0)
           nav (fn [] (el/component (do (swap! nav-runs inc) (el/nav "menu"))))
           column (fn [] (el/component (el/p (str (iv/get-new (track tick))))))
           shell (fn [] (el/component (el/main (await (nav)) (await (column)))))
           root (spin (el/div (await (shell))))
           ctl (fx/render! env root)
           d (:discharge (:mock env))
           div (first (mock/children d :container))
           main (first (mock/children d div))
           ids (mock/children d main)]
       (doseq [n (range 1 5)]
         (fx/write! env tick n)
         (is (= [[:div {} [:main {} [:nav {} "menu"] [:p {} (str n)]]]] (dom env)))
         (is (= ids (mock/children d main)))
         (is (= 1 @nav-runs)))
       (fx/unmount! env ctl)
       (is (empty? (fx/leftovers env (:state ctl))))))))
