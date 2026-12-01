(ns legacy-dom-bench.paired
  "P11 paired DOM harness (campaign 2026-11-27), compiled only against the
  pinned pre-cut tree by dev/scripts/legacy-dom-bench/run.sh."
  (:require [org.replikativ.spindel.dom.elements :as e1]
            [org.replikativ.spindel.dom.addressing :as a1]
            [org.replikativ.spindel.dom.foreach :as f1]
            [org.replikativ.spindel.dom.render :as r1]
            [org.replikativ.spindel.dom.commit :as c1]
            [org.replikativ.spindel.dom.browser :as b1]
            [org.replikativ.spindel.effects.track :as t1]
            [org.replikativ.spindel.signal :as sig]
            [org.replikativ.spindel.engine.core :as ec]
            [org.replikativ.spindel.engine.context :as ctx]
            [org.replikativ.spindel.engine.hash :as hash]
            [org.replikativ.spindel.engine.addressing]
            [org.replikativ.spindel.spin.core]
            [org.replikativ.spindel.v2.core :as v2]
            [org.replikativ.spindel.v2.dom.elements :as e2]
            [org.replikativ.spindel.v2.dom.addressing :as a2]
            [org.replikativ.spindel.v2.dom.foreach :as f2]
            [org.replikativ.spindel.v2.dom.commit :as c2]
            [org.replikativ.spindel.v2.dom.browser :as b2]
            [org.replikativ.spindel.v2.dom.render :as r2]
            [taoensso.trove :as trove]
            [taoensso.trove.console :as console])
  (:require-macros [org.replikativ.spindel.spin.cps :refer [spin]]
                   [org.replikativ.spindel.dom.foreach :as f1]
                   [org.replikativ.spindel.dom.elements :as e1]
                   [org.replikativ.spindel.signal :as sig]))

(defn row1 [{:keys [id done]}]
  (e1/li {:key id :data-id id :class (if done "done" "open")}
         (e1/span (str id))))
(defn row2 [{:keys [id done]}]
  (e2/li {:data-id id :class (if done "done" "open")}
         (e2/span (str id))))

(defn mount [version workload container]
  (let [reverse? (= workload "reverse")
        n (if reverse? 1000 100)
        a (mapv (fn [i] {:id i :done false}) (range 1 (inc n)))
        b (if reverse? (vec (rseq a)) (assoc-in a [49 :done] true))
        states [a b]]
    (if (= version "v1")
      (let [w (ctx/create-execution-context)
            s (sig/signal w a)
            ctl (binding [ec/*execution-context* w]
                  (r1/render-spin! container (spin (e1/ul (f1/ifor-each :id (t1/track s) row1)))
                                   (b1/make-dom-discharge (.-ownerDocument container))))]
        #js {:update (fn [i] (binding [ec/*execution-context* w] (reset! s (nth states i))))
             :stop (:stop! ctl)})
      (let [w (v2/world)
            s (v2/signal w a)
            ctl (binding [v2/*world* w]
                  (r2/render! container (v2/spin (e2/ul (f2/ifor-each :id (v2/track s) row2)))
                              (b2/make-dom-discharge (.-ownerDocument container))))]
        #js {:update (fn [i] (reset! s (nth states i)))
             :stop (fn [] ((:unmount! ctl)) (v2/release-world! w))}))))

(defonce profiling (js-obj))
(defn- timed [k f]
  (fn [& args]
    (let [t (.now js/performance)]
      (try (apply f args)
           (finally (aset profiling k (+ (or (aget profiling k) 0) (- (.now js/performance) t))))))))
(defn- address-hashes [f]
  (fn [& args]
    (with-redefs [hash/content-hash (timed "hashMs" hash/content-hash)]
      (aset profiling "addresses" (inc (or (aget profiling "addresses") 0)))
      (apply f args))))
(defn profile! []
  (set! a1/compute-tree-address (address-hashes a1/compute-tree-address))
  (set! a1/keyed-child-address (address-hashes a1/keyed-child-address))
  (set! a2/element-address (address-hashes a2/element-address))
  (set! a2/keyed-child-address (address-hashes a2/keyed-child-address))
  (set! c1/commit-update! (timed "commitMs" c1/commit-update!))
  (set! c2/commit-update! (timed "commitMs" c2/commit-update!)))
(trove/set-log-fn! (console/get-log-fn {:min-level :warn}))
(set! (.-exports js/module) #js {:mount mount :profile profile! :counters profiling})
