;; clojure -M:chunk-experiment dev/chunks/bench.clj
;; Median ms and JVM allocations in bytes. Includes no storage IO.
(require '[org.replikativ.spindel.experiment.chunks :as c]
         '[org.replikativ.spindel.core :as sp])
(load-file "dev/scripts/weekly-perf/common.clj")
(def xs (vec (range 5000)))
(defn step [acc x] (if (odd? x) (conj acc (inc x)) acc))
(def expected (reduce step [] xs))
(doseq [[k f] [[:core #(reduce step [] xs)]
               [:sp-single #(sp/value (sp/reduce step [] xs) 10000 :timeout)]
               [:sp-32 #(sp/value (c/fold-pages step [] (c/vector-pages xs 32)) 10000 :timeout)]
               [:sp-128 #(sp/value (c/fold-pages step [] (c/vector-pages xs 128)) 10000 :timeout)]
               [:positions-128 #(sp/value (sp/reduce step [] (c/elements (c/vector-pages xs 128))) 10000 :timeout)]
               [:external-32 #(sp/value (c/fold-pages step [] (c/external-pages xs)) 10000 :timeout)]]]
 (let [m (weekly-perf.common/measure
          {:operations 5000 :warmup 25 :repeats 15
           :setup #(sp/world {:slice-ms 0 :budget 1000000})
           :validate (fn [_ r] (assert (= r expected)))
           :cleanup (fn [w] (sp/release-world! w) (assert (true? (sp/await-complete w 5000 :timeout))))}
          (fn [w] (sp/with-world w (f))))]
   (prn k (/ (:median-elapsed-ns m) 1e6) (:allocation-scope m) (:median-jvm-thread-allocated-bytes m))))
