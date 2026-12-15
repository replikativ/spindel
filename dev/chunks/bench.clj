;; clojure -M:chunk-experiment dev/chunks/bench.clj
;; Median ms and JVM allocations in bytes. Includes no storage IO.
(require '[org.replikativ.spindel.experiment.workload :as workload]
         '[org.replikativ.spindel.core :as sp])
(load-file "dev/scripts/weekly-perf/common.clj")
(doseq [[k kind f] workload/cases]
  (let [m (weekly-perf.common/measure
           {:operations 5000 :warmup 25 :repeats 15
            :setup #(sp/world {:slice-ms 0 :budget 1000000})
            :validate (fn [_ r] (assert (= r workload/expected)))
            :cleanup (fn [w] (sp/release-world! w) (assert (true? (sp/await-complete w 5000 :timeout))))}
           (fn [w] (sp/with-world w (if (= kind :handle) (sp/value (f) 10000 :timeout) (f)))))]
    (prn k (/ (:median-elapsed-ns m) 1e6) (:allocation-scope m) (:median-jvm-thread-allocated-bytes m))))
