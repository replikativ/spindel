(ns org.replikativ.spindel.tests.dom.differential-fuzz-test
  (:refer-clojure :exclude [await])
  (:require [cljs.test :refer-macros [deftest is async]]
            [org.replikativ.spindel.tests.dom.differential-fuzz :as model]
            [org.replikativ.spindel.tests.dom.differential-fuzz-harness :as h]
            [org.replikativ.spindel.tests.dom.differential-fuzz-cases :as cases]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.core :as core :refer [spin track await]]
            [org.replikativ.spindel.impl.dom.addressing :as addr]
            [org.replikativ.spindel.dom.browser :as browser]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.render :as render]))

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
  (binding [core/*world* w]
    (let [sigs (mapv core/signal vals)
          dfrs (mapv (fn [_] (core/deferred)) (range model/n-deferreds))
          body (h/fresh-body)
          root (evaluate-node program {:sigs sigs :dfrs dfrs :ref h/ref-probe} nil 0)]
      (doseq [[d v] delivered] (core/deliver! (nth dfrs d) v))
      (render/render! body root (browser/make-dom-discharge (.-ownerDocument body)))
      {:body body :sigs sigs :dfrs dfrs})))

(defn- settle! [w]
  (letfn [(step [n]
            (.then (h/next-task)
                   (fn []
                     (cond (core/idle? w) nil
                           (>= n h/max-settle-tasks) (throw (ex-info "world did not quiesce" {:tasks n}))
                           :else (step (inc n))))))]
    (step 0)))

(def runtime {:world #(core/world {:budget 8 :slice-ms nil}) :mount! mount!
              :settle! settle! :deliver! core/deliver! :close! core/release-world!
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

;; ---------------------------------------------------------------------------
;; The hand-written repros of the fuzzer's defects (the legacy engine's
;; dom/differential_fuzz_regressions_test.cljs, kept on branch
;; archive/legacy-runtime), on the retained renderer and browser adapter. Each mounts a root on a fresh jsdom body, runs its steps
;; to quiescence and compares the body's HTML.

(defn- scenario
  "Mounts `(make-root)` in a fresh world; runs each step (a fn of no args)
   to quiescence. Resolves to the body's innerHTML."
  [make-root steps]
  (let [restore-logs! (h/quiet-logs!)
        w (core/world {:budget 8 :slice-ms nil})
        body (h/fresh-body)
        in-w (fn [f] (binding [core/*world* w] (f)))]
    (in-w #(render/render! body (make-root) (browser/make-dom-discharge (.-ownerDocument body))))
    (-> (reduce (fn [p step] (.then p (fn [_] (in-w step) (settle! w))))
                (settle! w)
                steps)
        (.then (fn [_] (.-innerHTML body)))
        (.finally (fn []
                    (core/release-world! w)
                    (h/release-containers!)
                    (restore-logs!))))))

(defn- html-test [make-root steps expected note done]
  (-> (scenario make-root steps)
      (.then (fn [html] (is (= expected html) note) (done))
             (fn [e] (is false (str note ": " e)) (done)))))

;; Defect 1: a parent tracks A and renders a list whose items also track A
;; and then await a deferred. A change of A while the items wait, then the
;; delivery: every item must render the A current at quiescence.

(defn- defect-1-root [a d]
  (spin (let [v (iv/get-new (track a))]
          (el/ul {:class "root"}
                 (ifor-each :id (:xs v)
                            (fn [item]
                              (let [s (iv/get-new (track a))
                                    _ (await d)]
                                (el/li (str (:id item) ":" (count (:xs s)))))))))))

(deftest defect-1-superseded-slice-not-served-from-cache
  (async done
         (let [a (atom nil) d (atom nil)]
           (html-test (fn []
                        (reset! a (core/signal {:xs [{:id 0}]}))
                        (reset! d (core/deferred))
                        (defect-1-root @a @d))
                      [#(swap! @a update :xs (fn [xs] (into [{:id 1}] xs)))
                       #(core/deliver! @d :go)]
                      "<ul class=\"root\"><li>1:2</li><li>0:2</li></ul>"
                      "item 0 renders the A value current at quiescence"
                      done))))

(defn- defect-1-nested-root [a d]
  (spin (let [v (iv/get-new (track a))]
          (el/div {:class "root"}
                  (ifor-each :id (:groups v)
                             (fn [g]
                               (let [_ (track a)]
                                 (el/section
                                  (ifor-each :id (:items g)
                                             (fn [item]
                                               (let [s (iv/get-new (track a))
                                                     _ (await d)]
                                                 (el/i (str (:id g) "." (:id item) ":"
                                                            (count (:groups s)))))))))))))))

(deftest defect-1-nested-prepend-at-both-levels
  (async done
         (let [a (atom nil) d (atom nil)]
           (html-test (fn []
                        (reset! a (core/signal {:groups [{:id 0 :items [{:id 0}]}]}))
                        (reset! d (core/deferred))
                        (defect-1-nested-root @a @d))
                      [#(reset! @a {:groups [{:id 1 :items [{:id 0}]}
                                             {:id 0 :items [{:id 1} {:id 0}]}]})
                       #(core/deliver! @d :go)]
                      (str "<div class=\"root\">"
                           "<section><i>1.0:2</i></section>"
                           "<section><i>0.1:2</i><i>0.0:2</i></section>"
                           "</div>")
                      "every item renders the A current at quiescence"
                      done))))

(defn- removal-test [steps expected note done]
  (let [a (atom nil) d (atom nil)]
    (html-test (fn []
                 (reset! a (core/signal {:xs [{:id 0} {:id 1}]}))
                 (reset! d (core/deferred))
                 (defect-1-root @a @d))
               (mapv (fn [step] #(step @a @d)) steps)
               expected note done)))

(deftest defect-1-removal-in-the-change
  (async done
         (removal-test [(fn [a _] (swap! a assoc :xs [{:id 1}]))
                        (fn [_ d] (core/deliver! d :go))]
                       "<ul class=\"root\"><li>1:1</li></ul>"
                       "the removed item is gone, the kept one is current"
                       done)))

(deftest defect-1-removal-then-re-add
  (async done
         (removal-test [(fn [a _] (swap! a assoc :xs [{:id 1}]))
                        (fn [_ d] (core/deliver! d :go))
                        (fn [a _] (swap! a assoc :xs [{:id 0} {:id 1}]))]
                       "<ul class=\"root\"><li>0:2</li><li>1:2</li></ul>"
                       "the re-added item re-runs against the current A"
                       done)))

;; Defect 2: item roots without :key follow the ifor-each key-fn.

(deftest defect-2-unkeyed-items-prepend
  (async done
         (let [xs (atom nil)]
           (html-test (fn []
                        (reset! xs (core/signal [{:id 0}]))
                        (spin (let [v (iv/get-new (track @xs))]
                                (el/div {:class "root"}
                                        (ifor-each :id v (fn [item] (el/div {:class "item"} (str "k" (:id item)))))))))
                      [#(reset! @xs [{:id 1} {:id 0}])]
                      "<div class=\"root\"><div class=\"item\">k1</div><div class=\"item\">k0</div></div>"
                      "an unkeyed item root follows the ifor-each key-fn"
                      done))))

;; Defect 3: a fragment beside a preceding sibling grows from empty after it.

(deftest defect-3-empty-fragment-beside-sibling-grows-after-it
  (async done
         (let [xs (atom nil)]
           (html-test (fn []
                        (reset! xs (core/signal []))
                        (spin (let [v (iv/get-new (track @xs))]
                                (el/div {:class "root"}
                                        "head"
                                        (ifor-each :id v (fn [item]
                                                           (el/div {:class "item"} (str "k" (:id item)))))))))
                      [#(reset! @xs [{:id 0}])]
                      "<div class=\"root\">head<div class=\"item\">k0</div></div>"
                      "grown items belong after the sibling that precedes the fragment"
                      done))))
