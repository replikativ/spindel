;; Run from the engine root with src and test on the classpath.
(ns sample-pending-ack
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.v2.core :as v2 :refer [task]]
            [org.replikativ.spindel.v2.verify :as verify]))

(let [q (java.util.concurrent.LinkedBlockingQueue.)
      divergences (atom [])
      w (v2/world {:executor (reify java.util.concurrent.Executor
                               (execute [_ r] (.add q r)))
                   :verify? true
                   :hook (verify/projecting-hook (verify/checking-hook divergences))})
      child (binding [v2/*world* w]
              (let [t (task (v2/sleep 60000))]
                (v2/host-call! w #(do (v2/cancel-task! t) (v2/fork! w)))))
      grandchild (v2/fork! child)]
  (try
    (doseq [world [w child grandchild]] (v2/host! world (fn [] nil)))
    (loop [] (when-let [r (.poll q)] (.run ^Runnable r) (recur)))
    (assert (empty? @divergences) @divergences)
    (doseq [[label world] [["root" w] ["child" child] ["grandchild" grandchild]]]
      (let [log (verify/log world)]
        (assert (= 1 (count (filter #(= :resource-ack (first (:item %))) log))))
        (spit (str "formal/test/spindel/v2/oracle/log-sample-84-" label ".edn")
              (with-out-str (pp/pprint log)))))
    (finally (doseq [world [grandchild child w]] (v2/release-world! world)))))
