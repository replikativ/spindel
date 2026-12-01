;; Run from the engine root with src and test on the classpath.
(ns samples-rerun
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn sample! [n scenario]
  (let [errors (atom [])
        w (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook errors))})]
    (try (binding [core/*world* w] (scenario))
         (finally (core/release-world! w)))
    (assert (true? (core/await-complete w 2000 :timeout)))
    (assert (empty? @errors) @errors)
    (let [log (verify/log w)]
      (assert (= 1 (count (filter #(= :rerun (first (:item %))) log))))
      (spit (str "formal/test/spindel/core/oracle/log-sample-" n "-w.edn")
            (with-out-str (pp/pprint log))))))

;; An undemanded fresh computation has no result to reuse on first demand.
(sample! 85
         #(let [c (spin :fresh)]
            (core/rerun! c)
            (assert (= :fresh (core/value c 2000 :timeout)))))

;; A forced cut on an observed computation keeps both the keyed identity
;; for readoption and the baseline for its next track.
(sample! 86
         #(let [s (core/signal 7)
                c (spin (core/with-key :prefix (spin :child))
                        (let [i (track s)] [(:old i) (:new i)]))
                stop (core/observe! c (fn [_ _]))]
            (try
              (assert (= [nil 7] (core/value c 2000 :timeout)))
              (core/rerun! c)
              (assert (= [7 7] (core/value c 2000 :timeout)))
              (finally (stop)))))
