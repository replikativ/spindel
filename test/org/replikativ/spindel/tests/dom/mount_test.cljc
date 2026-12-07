(ns org.replikativ.spindel.tests.dom.mount-test
  "The opaque mount (0.2 API cut §2.3, §3): `render!` observes the root's
   alias in the render world, the mount holds that alias until its
   observation is withdrawn, and `on-revision` registrations end once or
   are withdrawn."
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as mock]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

(defn- dom [env] (mock/dom (:discharge (:mock env)) :container))

(deftest render-into-a-fork-observes-the-forks-alias
  (fx/with-world
    {:verify-rows? true}
    (fn [env]
      (let [p (:w env)
            s (core/signal 1)
            root (spin (el/div (str (iv/get-new (track s)))))
            c (core/fork! p)
            m (render/render! :container root (:discharge (:mock env)) {:world c})]
        (fx/settle! env)
        (core/write! (core/in-world c s) 2)
        (fx/settle! env)
        (is (= [[:div {} "2"]] (dom env)) "the mount commits the fork's value")
        (is (= [1 nil] ((juxt :computation :edge) (:rows-by-kind (diag/census p))))
            "the parent's computation gains no demand")
        (is (pos? (:edge (:rows-by-kind (diag/census c)) 0)) "the fork's alias is observed")
        (fx/unmount! env m)
        (core/release-world! c)))))

(deftest render-of-another-family-is-refused
  (fx/each-world
   (fn [env]
     (let [other (core/world)
           root (core/with-world other (spin (el/div "x")))
           thrown (try (render/render! :container root (:discharge (:mock env)) {:world (:w env)}) nil
                       (catch #?(:clj Exception :cljs :default) e (ex-data e)))]
       (is (= [::core/invalid :lineage] [(:type thrown) (:reason thrown)]))
       (is (empty? (dom env)) "nothing is mounted")
       (core/release-world! other)))))

(deftest on-revision-ends-once-or-is-withdrawn
  (fx/each-world
   (fn [env]
     (let [s (core/signal 1)
           m (fx/render! env (spin (el/div (str (iv/get-new (track s))))))
           seen (atom [])
           note (fn [k] #(swap! seen conj [k %]))
           _ (render/on-revision m 2 (note :committed))
           withdraw-committed (render/on-revision m 2 (note :withdrawn-before-commit))
           _ (render/on-revision m 9 (note :pending))
           withdraw-pending (render/on-revision m 9 (note :withdrawn-before-teardown))]
       (is (nil? (withdraw-committed)))
       (is (nil? (withdraw-committed)) "withdrawing again does nothing")
       (fx/write! env s 2)
       (withdraw-pending)
       (fx/unmount! env m)
       (fx/unmount! env m)
       (render/on-revision m 1 (note :after-teardown))
       (is (= [[:committed :ok] [:pending ::render/unmounted] [:after-teardown ::render/unmounted]] @seen))))))

#?(:clj
   (defn- weak-root
     "A weak reference to the alias the mount observes, with no strong
      reference left in the caller's frame."
     [m]
     (java.lang.ref.WeakReference. (:root @(.-state ^org.replikativ.spindel.dom.render.Mount m)))))

#?(:clj
   (deftest the-mount-drops-the-alias-when-withdrawn
     (doseq [withdraw [render/stop! render/unmount!]]
       (let [p (core/world)
             root (core/with-world p (spin (el/div "x")))
             c (core/fork! p)
             m (render/render! :container root (:discharge (mock/make-mock)) {:world c})
             alias (weak-root m)]
         (try
           (is (some? (.get alias)) "held while the mount observes")
           (withdraw m)
           (is (loop [n 0]
                 (cond (nil? (.get alias)) true
                       (= n 200) false
                       :else (do (System/gc) (Thread/sleep 25) (recur (inc n)))))
               "collectable while the mount is still held")
           (java.lang.ref.Reference/reachabilityFence m)
           (finally
             (render/unmount! m)
             (core/release-world! c)
             (core/release-world! p)))))))
