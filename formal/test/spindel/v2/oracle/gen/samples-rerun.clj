;; Run from the engine root with src and test on the classpath.
(ns samples-rerun
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.verify :as verify]))

(defn sample! [n scenario]
  (let [errors (atom [])
        w (v2/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook errors))})]
    (try (binding [v2/*world* w] (scenario))
         (finally (v2/release-world! w)))
    (assert (true? (v2/await-complete w 2000 :timeout)))
    (assert (empty? @errors) @errors)
    (let [log (verify/log w)]
      (assert (= 1 (count (filter #(= :rerun (first (:item %))) log))))
      (spit (str "formal/test/spindel/v2/oracle/log-sample-" n "-w.edn")
            (with-out-str (pp/pprint log))))))

;; An undemanded fresh computation has no result to reuse on first demand.
(sample! 85
         #(let [c (spin :fresh)]
            (v2/rerun! c)
            (assert (= :fresh (v2/value c 2000 :timeout)))))

;; A forced cut on an observed computation keeps both the keyed identity
;; for readoption and the baseline for its next track.
(sample! 86
         #(let [s (v2/signal 7)
                c (spin (v2/with-key :prefix (spin :child))
                        (let [i (track s)] [(:old i) (:new i)]))
                stop (v2/observe! c (fn [_ _]))]
            (try
              (assert (= [nil 7] (v2/value c 2000 :timeout)))
              (v2/rerun! c)
              (assert (= [7 7] (v2/value c 2000 :timeout)))
              (finally (stop)))))
