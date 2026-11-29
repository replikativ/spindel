(ns org.replikativ.spindel.v2.dom.router-browser-test
  (:require [cljs.test :refer-macros [deftest is testing]]
            ["jsdom" :refer [JSDOM]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin]]
            [org.replikativ.spindel.v2.dom.browser :as browser]
            [org.replikativ.spindel.v2.dom.render :as render]
            [org.replikativ.spindel.v2.dom.router :as router :refer [link]]))

(deftest link-activation-respects-native-navigation
  (let [dom (JSDOM. "<main></main>" #js {:url "https://app.test/"})
        win (.-window dom)
        doc (.-document win)
        base (.createElement doc "base")
        el (.querySelector doc "main")
        w (v2/world {:slice-ms nil})
        old-window (.-window js/globalThis)
        MouseEvent (.-MouseEvent win)]
    (set! (.-window js/globalThis) win)
    (.appendChild (.-head doc) base)
    (try
      (binding [v2/*world* w]
        (let [r (router/router [["/" :home] ["/about" :about]])
              calls (atom [])
              veto? (atom false)
              attrs (v2/signal {})
              ctl (render/render! el
                                  (spin
                                   (let [{:keys [download target]} (iv/get-new (v2/track attrs))]
                                     (link r :about {}
                                           {:href "/ignored" :download download :target target
                                            :on-click (fn [e]
                                                        (swap! calls conj (.-pathname (.-location win)))
                                                        (when @veto? (.preventDefault e)))}
                                           "About")))
                                  (browser/make-dom-discharge doc))
              a (.querySelector el "a")
              observed (atom nil)
              history (.-history win)
              initial-length (.-length history)
              click! (fn [options]
                       (let [e (MouseEvent. "click" (clj->js (merge {:bubbles true :cancelable true} options)))]
                         (.dispatchEvent a e)
                         @observed))]
          ;; Observe defaultPrevented after the link handler, then suppress
          ;; jsdom's own navigation so a bypass stays on the test page.
          (.addEventListener el "click" (fn [e]
                                          (reset! observed (.-defaultPrevented e))
                                          (.preventDefault e)))
          (try
            (is (= "/about" (.getAttribute a "href")))
            (reset! veto? true)
            (is (true? (click! {})))
            (is (= initial-length (.-length history)))
            (reset! veto? false)
            (doseq [options [{:ctrlKey true} {:metaKey true} {:shiftKey true}
                             {:altKey true} {:button 1} {:button 2}]]
              (testing (pr-str options)
                (is (false? (click! options)))
                (is (= initial-length (.-length history)))))
            (doseq [a-attrs [{:download ""} {:target "_blank"} {:target "other"}]]
              (reset! attrs a-attrs)
              (is (false? (click! {})))
              (is (= initial-length (.-length history))))
            (reset! attrs {})
            (.setAttribute base "target" "_blank")
            (is (false? (click! {})))
            (.removeAttribute base "target")
            (.setAttribute base "href" "https://elsewhere.test/")
            (is (false? (click! {})))
            (is (= initial-length (.-length history)))
            (.removeAttribute base "href")
            (reset! attrs {:target "_SeLf"})
            (is (true? (click! {})))
            (is (= (inc initial-length) (.-length history)))
            (is (= "/about" (.-pathname (.-location win))))
            (is (= (vec (repeat 13 "/")) @calls) "caller runs first and exactly once per click")
            (finally ((:unmount! ctl))))))
      (finally
        (v2/release-world! w)
        (.close win)
        (set! (.-window js/globalThis) old-window)))))
