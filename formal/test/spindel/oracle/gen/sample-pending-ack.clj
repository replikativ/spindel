;; Run from the engine root with src and test on the classpath.
;; Recorded from the repository root: clojure -M:oracle-gen formal/test/spindel/oracle/gen/sample-pending-ack.clj
(ns sample-pending-ack
  (:require [clojure.pprint :as pp]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.testing.verify :as verify]))

(let [q (java.util.concurrent.LinkedBlockingQueue.)
      divergences (atom [])
      w (core/world {:executor (reify java.util.concurrent.Executor
                               (execute [_ r] (.add q r)))
                   :verify? true
                   :hook (verify/projecting-hook (verify/checking-hook divergences))})
      child (core/with-world w
              (let [t (task (core/sleep 60000))]
                (core/host-call! w #(do (core/cancel-task! t) (core/fork! w)))))
      grandchild (core/fork! child)]
  (try
    (doseq [world [w child grandchild]] (impl/host! world (fn [] nil)))
    (loop [] (when-let [r (.poll q)] (.run ^Runnable r) (recur)))
    (assert (empty? @divergences) @divergences)
    (doseq [[label world] [["root" w] ["child" child] ["grandchild" grandchild]]]
      (let [log (verify/log world)]
        (assert (= 1 (count (filter #(= :resource-ack (first (:item %))) log))))
        (spit (str "formal/test/spindel/oracle/log-sample-84-" label ".edn")
              (verify/recording-edn log))))
    (finally (doseq [world [grandchild child w]] (core/release-world! world)))))
