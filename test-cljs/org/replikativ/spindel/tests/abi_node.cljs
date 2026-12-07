(ns org.replikativ.spindel.tests.abi-node
  "Runs the external macro consumers (`abi-consumer.fixture`, and
   `abi-consumer.facade` through the facade alone) compiled with
   advanced optimization on Node: every body handle settles to its expected
   value, the DOM view renders through the headless adapter, SSR renders."
  (:require [abi-consumer.facade :as facade]
            [abi-consumer.fixture :as fixture]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as tdom]))

(def ^:private failed (atom false))

(defn- fail! [& xs]
  (apply js/console.error "ABI FAIL" xs)
  (reset! failed true)
  ;; string key: advanced compilation must not rename the property
  (aset js/process "exitCode" 1))

(defn -main []
  (let [w (core/world)
        cases (concat (fixture/bodies w) (fixture/control-bodies w) (facade/bodies w))
        left (atom (count cases))
        deadline (js/setTimeout #(fail! "timeout; pending" @left) 10000)
        done! (fn []
                (when (zero? (swap! left dec))
                  (js/clearTimeout deadline)
                  (let [[mock _rows mount] (fixture/view w)]
                    (js/setTimeout
                     (fn []
                       (let [page (tdom/dom (:discharge mock) :container)]
                         (when-not (= [:div {:class "app"} [:h1 {} "title"]] (subvec (first page) 0 3))
                           (fail! "dom" (pr-str page))))
                       (render/unmount! mount)
                       (when-not (= "<div id=\"x\"><b>static</b></div>" (fixture/static-html))
                         (fail! "ssr"))
                       (core/release-world! w)
                       (println (if @failed "ABI FAILED" "ABI OK") (count cases) "bodies"))
                     50))))]
    (doseq [[h expected] cases]
      (core/value-async h (fn [v err?]
                            (when (or err? (not= expected v)) (fail! (pr-str expected) (pr-str v)))
                            (done!))))))

(set! *main-cli-fn* -main)
