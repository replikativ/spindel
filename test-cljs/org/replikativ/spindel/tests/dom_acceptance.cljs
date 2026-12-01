(ns org.replikativ.spindel.tests.dom-acceptance
  (:require [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.dom.browser :as browser]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.foreign :refer [foreign-node]]
            [org.replikativ.spindel.dom.render :as render :refer [batch]]
            [org.replikativ.spindel.dom.router :as router :refer [link]]))

(defn- container [] (.getElementById js/document "app"))

(defn- mount! [root]
  (render/render! (container) root (browser/make-dom-discharge js/document)))

(defn- rotate [rows n] (into (subvec rows n) (subvec rows 0 n)))

(defn- mount-rows []
  (let [w (core/world)
        rows (core/signal w (mapv (fn [i] {:id i :label (str "row " i)}) (range 1000)))
        text (core/signal w "12345")
        runs (atom {})
        handle-input (fn [e]
                       (let [value (.. e -target -value)]
                         (when (re-matches #"\d+" value)
                           (batch (reset! text value)
                                  (swap! rows rotate 5)))))
        {:keys [state unmount!]}
        (binding [core/*world* w]
          (mount! (spin
                   (el/main (el/header (el/h1 "Rows"))
                            (el/input {:id "edit" :value (iv/get-new (track text))
                                       :on-input handle-input})
                            (el/ul (ifor-each :id (track rows)
                                              (fn [{:keys [id label]}]
                                                (swap! runs update id (fnil inc 0))
                                                (el/li {:data-id id}
                                                       (el/b {:aria-hidden true}) label))))))))]
    #js {:reverse (fn [] (swap! rows #(into [] (rseq %))))
         :rotate (fn [n] (swap! rows rotate n))
         :replace (fn [i] (swap! rows assoc-in [i :label] "replaced record"))
         :runs (fn [] (clj->js (mapv #(get @runs % 0) (range 1000))))
         :revision (fn [] (render/revision state))
         :close (fn [] (unmount!) (core/release-world! w))}))

(defn- widget [{:keys [id branch]} destroyed deferred-setup]
  (let [key (str id ":" branch)]
    (cond-> (foreign-node
             {:class "widget" :data-instance key
              :on-mount (fn [node]
                          (let [editor (.createElement js/document "textarea")]
                            (set! (.-value editor) (str "instance " key))
                            (.appendChild node editor)))
              :on-unmount (fn [_] (swap! destroyed update key (fnil inc 0)))})
      deferred-setup (assoc :on-commit-deferred deferred-setup))))

(defn- mount-widgets []
  (let [w (core/world)
        widgets (core/signal w [{:id "left" :branch "a"} {:id "right" :branch "a"}])
        closing (core/signal w false)
        destroyed (atom {})
        events (atom [])
        ctl (volatile! nil)
        resolve-setup (volatile! nil)
        gate (js/Promise. (fn [resolve _] (vreset! resolve-setup resolve)))
        deferred-setup (fn [node]
                         (let [active? (volatile! true)]
                           (swap! events conj "setup")
                           (.then gate (fn []
                                         (when @active?
                                           (.setAttribute node "data-late-write" "true"))
                                         (swap! events conj "settled")))
                           ((:unmount! @ctl))
                           (fn []
                             (vreset! active? false)
                             (swap! events conj "cleanup"))))
        mounted
        (binding [core/*world* w]
          (mount!
           (spin
            (el/main
             (ifor-each (juxt :id :branch) (track widgets)
                        (fn [item]
                          (let [setup (when (= "b" (:branch item))
                                        (let [interval (track closing)]
                                          (when (iv/get-new interval) deferred-setup)))]
                            (widget item destroyed setup))))))))]
    (vreset! ctl mounted)
    #js {:reverse (fn [] (swap! widgets #(into [] (rseq %))))
         :switch (fn [] (swap! widgets assoc-in [1 :branch] "b"))
         :closeDuringSetup (fn [] (reset! closing true))
         :releaseSetup (fn [] (@resolve-setup))
         :events (fn [] (clj->js @events))
         :destroyed (fn [] (clj->js @destroyed))
         :close (fn [] ((:unmount! mounted)) (core/release-world! w))}))

(defn- mount-router []
  (let [w (core/world)
        r (router/router [["/workspace/:id" :workspace]] {:world w})
        stop (router/start! r)
        {:keys [unmount!]}
        (binding [core/*world* w]
          (mount! (spin
                   (let [{:keys [path-params query-params]} (iv/get-new (track (:signal r)))]
                     (el/main (el/element :output {:id "route"} (str (:id path-params) ":" (:tab query-params)))
                              (link r :workspace {:id "beta"} {:id "next"} "Open beta"))))))]
    #js {:replace (fn [] (router/replace! r :workspace {:id "beta"} {:tab "settings"}))
         :close (fn [] (stop) (unmount!) (core/release-world! w))}))

(defn- mount-reload [label]
  (let [w (core/world)
        pause? (core/signal w false)
        gate (core/deferred w)
        listeners (atom 0)
        started (atom false)
        listen (fn [_]
                 (let [f (fn [_] (swap! listeners inc))]
                   (.addEventListener js/window "spindel-reload-probe" f)
                   (fn [] (.removeEventListener js/window "spindel-reload-probe" f))))
        {:keys [unmount!]}
        (binding [core/*world* w]
          (mount! (spin
                   (let [paused (iv/get-new (track pause?))]
                     (when paused
                       (reset! started true)
                       (core/await gate))
                     (el/main {:id "reload" :ref listen} (if paused "stale" label))))))]
    #js {:begin (fn [] (reset! pause? true))
         :started (fn [] @started)
         :release (fn [] (core/deliver! gate true))
         :idle (fn [] (core/idle? w))
         :calls (fn [] @listeners)
         :unmount unmount!
         :close (fn [] (unmount!) (core/release-world! w))}))

(aset js/window "spindelDomAcceptance"
      #js {:mountRows mount-rows :mountWidgets mount-widgets
           :mountRouter mount-router :mountReload mount-reload})
