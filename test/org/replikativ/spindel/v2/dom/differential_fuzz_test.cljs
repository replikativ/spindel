(ns org.replikativ.spindel.v2.dom.differential-fuzz-test
  (:refer-clojure :exclude [await])
  (:require [cljs.test :refer-macros [deftest is async]]
            [org.replikativ.spindel.dom.differential-fuzz :as model]
            [org.replikativ.spindel.dom.differential-fuzz-harness :as h]
            [org.replikativ.spindel.dom.differential-fuzz-cases :as cases]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin track await]]
            [org.replikativ.spindel.v2.dom.addressing :as addr]
            [org.replikativ.spindel.v2.dom.browser :as browser]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.v2.dom.render :as render]))

(declare evaluate-node)

(defn- list-region [node env xs fa]
  (el/component
   (ifor-each :id xs
              (fn [item]
                (evaluate-node (:item node)
                               (assoc (select-keys env [:sigs :dfrs :ref])
                                      :item item :for-id (:id node)
                                      :kpath (conj (:kpath env []) (:id item)))
                               (addr/keyed-child-address fa (:id item)) 0)))))

(defn- evaluate-node [node env parent slot]
  (spin
   (case (:op node)
     :text (model/text-of node env)
     :if (when-let [child (if (get-in env [:vals (:sig node) :b]) (:then node) (:else node))]
           (await (evaluate-node child env parent slot)))
     :spin (let [values (loop [indices (:tracks node) values (:vals env)]
                          (if (seq indices)
                            (let [i (first indices)
                                  value (iv/get-new (track (nth (:sigs env) i)))]
                              (recur (next indices) (assoc values i value)))
                            values))
                 d (:dfr node)
                 env (assoc env :vals values)
                 env (if (some? d) (assoc-in env [:dvals d] (await (nth (:dfrs env) d))) env)]
             (await (evaluate-node (:body node) env parent slot)))
     :for (let [xs (get-in env [:vals (:sig node) :xs])
                fa (addr/element-address {:file "differential-fuzz" :line (:id node) :column 0} parent slot)
                region (addr/call-with-context fa 0 #(list-region node env xs fa))]
            (await region))
     :el (let [address (addr/element-address {:file "differential-fuzz" :line (:id node) :column 0} parent slot)
               attrs (model/attrs-of node env)
               child-parent (if-let [k (:key attrs)] (addr/keyed-child-address address k) address)
               children (loop [i 0 out []]
                          (if (< i (count (:children node)))
                            (let [v (await (evaluate-node (nth (:children node) i) env child-parent i))]
                              (recur (inc i) (conj out v)))
                            out))]
           (el/build-element (:tag node) address attrs children)))))

(defn- mount! [w program {:keys [vals delivered]}]
  (binding [v2/*world* w]
    (let [sigs (mapv v2/signal vals)
          dfrs (mapv (fn [_] (v2/deferred)) (range model/n-deferreds))
          body (h/fresh-body)
          root (evaluate-node program {:sigs sigs :dfrs dfrs :ref h/ref-probe} nil 0)]
      (doseq [[d v] delivered] (v2/deliver! (nth dfrs d) v))
      (render/render! body root (browser/make-dom-discharge (.-ownerDocument body)))
      {:body body :sigs sigs :dfrs dfrs})))

(defn- settle! [w]
  (letfn [(step [n]
            (.then (h/next-task)
                   (fn []
                     (cond (v2/idle? w) nil
                           (>= n h/max-settle-tasks) (throw (ex-info "world did not quiesce" {:tasks n}))
                           :else (step (inc n))))))]
    (step 0)))

(def runtime {:world #(v2/world {:budget 8 :slice-ms nil}) :mount! mount!
              :settle! settle! :deliver! v2/deliver! :close! v2/release-world!
              :activate! (constantly nil)})

(deftest inherited-regressions-and-seeded-programs
  (async done
         (-> (reduce (fn [p [label fuzz-case]]
                       (.then p (fn [_]
                                  (.then (h/run-case runtime fuzz-case)
                                         (fn [r] (is (:pass? r) (str label " " (pr-str r))))))))
                     (js/Promise.resolve nil) cases/regressions)
             (.then (fn [_]
                      (reduce (fn [p seed]
                                (.then p (fn [_]
                                           (.then (h/quick-check-async runtime {:trials 40 :seed seed :max-size 30 :max-shrinks 100})
                                                  (fn [r] (is (:pass? r) (when-not (:pass? r) (h/report r))))))))
                              (js/Promise.resolve nil) [20261015 20261127])))
             (.then done (fn [e] (is false (str e)) (done))))))
