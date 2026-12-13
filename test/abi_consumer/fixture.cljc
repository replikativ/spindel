(ns abi-consumer.fixture
  "An external consumer of every public spindel macro, compiled from a
   namespace outside the library (design rev 3 §2, internal ABI): body forms,
   regions, keys, conveyance, custom effects, keyed comprehension, the
   control forms inside bodies (try/catch/finally, binding, fork, savepoint,
   the library savepoint effect, external, await-finalization) and the DOM
   element, list, component, foreign-node, router link and batch macros. The ABI test
   macroexpands it (JVM), AOT-compiles and runs it; the CLJS build compiles
   it with advanced optimization and runs `run-all` on Node."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core
             :refer [spin task task-with aseq await track with-scope with-path with-key
                     convey defeffect]]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.foreign :refer [foreign-node]]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.dom.router :as router]
            [org.replikativ.spindel.dom.ssr :as ssr]
            [org.replikativ.spindel.incremental :as ic :refer [for-keyed]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.savepoint :as savepoint]
            [abi-consumer.fixture-setup :as setup #?@(:clj [:refer [prepare-echo]])])
  #?(:cljs (:require-macros [abi-consumer.fixture-setup :refer [prepare-echo]])))

(def ^:dynamic *label* :root)
(convey *label*)

(defeffect echo [[x] _ctx]
  [:value [:echo x]])

(prepare-echo)

(defn bodies
  "Handles built with the body macros in world `w`; their expected values."
  [w]
  (core/with-world w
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
          custom (task (echo :discarded) (echo 5))
          conveyed (binding [*label* :conveyed] (task *label*))
          timer (core/timer 1 :timer)
          m (core/mailbox w {:capacity 1})
          _ (core/post! m :m)
          effects (task [(core/take! m) (core/await-any [(task :any)]) (do (core/sleep 1) :slept)
                         (core/offload (fn [] :off)) (core/await-op (fn [res _] (res :op)))])]
      [[t 5] [walk [0 1 2]] [scoped :scoped] [keyed 7] [comp [[1 :a] [2 :b]]]
       [custom [:echo 5]] [conveyed :conveyed] [timer :timer]
       [effects [:m :any :slept :off :op]]])))

(defn control-bodies
  "Handles built with control forms inside bodies in world `w`: try/catch/
   finally, binding, a fork, a savepoint with no handler (the built-in
   effect and the library's registered one, which evaluates to its
   payload), an external completion; their expected values."
  [w]
  (core/with-world w
    (let [caught (task (try (throw (ex-info "boom" {}))
                            (catch #?(:clj Exception :cljs :default) _ :caught)
                            (finally nil)))
          bound (task (binding [*label* :inner] (await (task 1)) *label*))
          forked (task (let [[side _] (core/fork)] side))
          saved (task (inc (core/savepoint :site 41)))
          library-saved (task (inc (savepoint/savepoint :site 41 {:id :x})))
          external (task (inc (core/external (fn [complete!] (complete! 41) nil))))
          inline #?(:clj (core/without-inline-turns (fn [] (task 7))) :cljs (task 7))
          ;; a binding with an effect inside a region (an effect inside a
          ;; finally clause is await-finalization only: finalization-body)
          scoped (task (with-scope (binding [*label* :scoped] (await (task 1)) *label*)))]
      [[caught :caught] [bound :inner] [forked :parent] [saved 42] [library-saved 42] [external 42] [inline 7]
       [scoped :scoped]])))

(defn finalization-body
  "A task that waits in its finally region for cleanup operation `op`
   (compiled for its expansion; the ABI test does not run it)."
  [op]
  (task (try :body (finally (core/await-finalization op)))))

(defn view
  "A root using the DOM macros, rendered in world `w` through the headless
   adapter; returns `[mock signal mount]`."
  [w]
  (core/with-world w
    (let [rows (core/signal w [{:id 1 :t "a"} {:id 2 :t "b"}])
          r (setup/router w)
          root (spin (el/div {:class "app"}
                             (el/element :h1 "title")
                             (el/ul (ifor-each :id (track rows) (fn [r] (el/li (:t r)))))
                             (el/component (el/span "c"))
                             (el/in-context (el/p "in"))
                             (foreign-node {:tag :pre :on-mount (fn [_] nil) :on-unmount (fn [_] nil)})
                             (router/link r :about {} "About")))
          mock (setup/mock)
          mount (render/render! :container root (:discharge mock) {:world w})]
      [mock rows mount])))

(defn batched!
  "Two writes in one render batch of world `w`."
  [w rows]
  (core/with-world w
    (render/batch (core/write! rows [{:id 2 :t "b"}]) (core/write! rows [{:id 2 :t "b2"}]))))

(defn static-html [] (ssr/render-to-string (el/div {:id "x"} (el/b "static"))))
