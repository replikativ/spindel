(ns abi-consumer.fixture
  "An external consumer of every public spindel macro, compiled from a
   namespace outside the library (design rev 3 §2, internal ABI): body forms,
   regions, keys, conveyance, custom effects, keyed comprehension and the DOM
   element, list, component, foreign-node and batch macros. The ABI test
   macroexpands it (JVM), AOT-compiles and runs it; the CLJS build compiles
   it with advanced optimization and runs `run-all` on Node."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core
             :refer [spin task task-with aseq await track with-scope with-path with-key
                     convey defeffect]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.foreign :refer [foreign-node]]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.dom.ssr :as ssr]
            [org.replikativ.spindel.incremental :as ic :refer [for-keyed]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.dom :as tdom]))

(def ^:dynamic *label* :root)
(convey *label*)

(defeffect echo [[x] _ctx]
  [:value [:echo x]])

(defn bodies
  "Handles built with the body macros in world `w`; their expected values."
  [w]
  (binding [core/*world* w]
    (let [s (core/signal w 2)
          sq (spin (* (iv/get-new (track s)) (iv/get-new (track s))))
          t (task (+ (await sq) (await (task-with {} 1))))
          xs (aseq [n 0] (when (< n 3) [n (inc n)]))
          walk (task (loop [p xs acc []]
                       (if-let [[x nx] (await p)] (recur nx (conj acc x)) acc)))
          scoped (task (with-scope (with-path [:p] (await (task :scoped)))))
          keyed (spin (let [h (with-key :k (spin 7))] (await h)))
          items (core/signal w [{:id 1 :v :a} {:id 2 :v :b}])
          comp (spin (for-keyed [x (track items) :key :id] [(:id x) (:v x)]))
          custom (task (echo 5))
          conveyed (binding [*label* :conveyed] (task *label*))
          timer (comb/timer 1 :timer)
          m (core/mailbox w)
          _ (core/post! m :m)
          effects (task [(core/take! m) (core/await-any [(task :any)]) (do (core/sleep 1) :slept)
                         (core/offload (fn [] :off)) (core/await-op (fn [res _] (res :op)))])]
      [[t 5] [walk [0 1 2]] [scoped :scoped] [keyed 7] [comp [[1 :a] [2 :b]]]
       [custom [:echo 5]] [conveyed :conveyed] [timer :timer]
       [effects [:m :any :slept :off :op]]])))

(defn view
  "A root using the DOM macros, rendered in world `w` through the headless
   adapter; returns `[mock signal ctl]`."
  [w]
  (binding [core/*world* w]
    (let [rows (core/signal w [{:id 1 :t "a"} {:id 2 :t "b"}])
          root (spin (el/div {:class "app"}
                             (el/element :h1 "title")
                             (el/ul (ifor-each :id (track rows) (fn [r] (el/li (:t r)))))
                             (el/component (el/span "c"))
                             (el/in-context (el/p "in"))
                             (foreign-node {:tag :pre :on-mount (fn [_] nil) :on-unmount (fn [_] nil)})))
          mock (tdom/make-mock)
          ctl (render/render! :container root (:discharge mock) {:world w})]
      [mock rows ctl])))

(defn batched!
  "Two writes in one render batch of world `w`."
  [w rows]
  (binding [core/*world* w]
    (render/batch (core/write! rows [{:id 2 :t "b"}]) (core/write! rows [{:id 2 :t "b2"}]))))

(defn static-html [] (ssr/render-to-string (el/div {:id "x"} (el/b "static"))))
