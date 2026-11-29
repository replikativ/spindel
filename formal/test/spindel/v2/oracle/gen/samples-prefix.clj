;; Run from the repository root with src and test on the classpath.
(ns samples-prefix
  (:require [clojure.pprint :as pp]
            [clojure.string :as str]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]))

(defn record! [scenario run]
  (let [issues (atom [])
        w (v2/world {:verify? true :slice-ms nil :budget 4096
                     :hook (verify/projecting-hook (verify/checking-hook issues))})]
    (try
      (binding [v2/*world* w] (run))
      (finally (v2/release-world! w)))
    (assert (true? (v2/await-complete w 2000 ::timeout)))
    (assert (empty? @issues) (pr-str @issues))
    (spit (str "formal/test/spindel/v2/oracle/prefix-" scenario ".edn")
          (str "[" (str/join "\n " (map pr-str (verify/log w))) "]\n"))))

(record! "vanished-key"
         (fn []
           (let [key-input (atom :old)
                 trigger (v2/signal 0)
                 c (spin (v2/with-key (deref key-input) (spin :child))
                         (try (iv/get-new (track trigger)) (finally nil)))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (assert (= 0 (v2/value c 2000 ::timeout)))
               (reset! key-input :new)
               (v2/write! trigger 1)
               (assert (= 1 (v2/value c 2000 ::timeout)))
               (finally (stop))))))

(record! "reshaped-reads"
         (fn []
           (let [left (v2/signal 10) right (v2/signal 20) trigger (v2/signal 0)
                 left? (atom true)
                 c (spin (try (let [v (iv/get-new (track (if (deref left?) left right)))
                                   tick (track trigger)]
                               [v (:old tick) (:new tick)])
                             (finally nil)))
                 stop (v2/observe! c (fn [_ _]))]
             (try
               (assert (= 10 (first (v2/value c 2000 ::timeout))))
               (reset! left? false)
               (v2/write! trigger 1)
               (assert (= [20 0 1] (v2/value c 2000 ::timeout)))
               (finally (stop))))))

;; Sample 13 keeps both fires in one turn, followed by the skipped group
;; and the original two host reads. Its historical trace ends at unobserve.
(let [w (v2/world {:verify? true :slice-ms nil :budget 4096 :hook (verify/projecting-hook)})]
  (binding [v2/*world* w]
    (let [a (v2/signal 1) b (v2/signal 2) runs (atom 0)
          c (spin (if (= 1 (swap! runs inc)) (v2/await-all [a b]) :no-await))
          d (spin [:saw (v2/await c)]) stop (v2/observe! d (fn [_ _]))]
      (v2/call-in! w #(do (v2/write! a 10) (v2/write! b 20)))
      (assert (= [:saw :no-await] (v2/value d 2000 ::timeout)))
      (v2/write! b 30)
      (assert (= [:saw :no-await] (v2/value d 2000 ::timeout)))
      (stop)))
  (spit "formal/test/spindel/v2/oracle/log-sample-13.edn"
        (with-out-str (pp/pprint (verify/log w)))))

(shutdown-agents)
