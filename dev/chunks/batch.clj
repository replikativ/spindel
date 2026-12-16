;; clojure -M dev/chunks/batch.clj
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.experimental :refer [fuse]])
(load-file "dev/scripts/weekly-perf/common.clj")
(def n 5000)
(def xs (vec (range n)))
(defn source [] (sp/aseq [i 0] (when (< i n) [i (inc i)])))
(def expected (into [] (comp (filter odd?) (map inc)) (range n)))
(def cases
  [[:core #(into [] (map inc (filter odd? (range n))))]
   [:ordinary #(sp/into [] (sp/map inc (sp/filter odd? (source))))]
   [:existing-position-fallback #(fuse (sp/into [] (sp/map inc (sp/filter odd? (source)))))]
   [:stages #(sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) (source))]
   [:batched #(fuse (sp/into [] (sp/map inc (sp/filter odd? (sp/aseq [i 0] (when (< i n) [i (inc i)]))))))]
   [:vector #(fuse (sp/into [] (sp/map inc (sp/filter odd? xs))))]])
(defn trial [[k f] warm reps]
  (let [m (weekly-perf.common/measure
           {:operations n :warmup warm :repeats reps
            :setup #(sp/world {:slice-ms 0 :budget 1000000})
            :validate (fn [_ r] (assert (= r expected)))
            :cleanup (fn [w] (sp/release-world! w) (assert (true? (sp/await-complete w 5000 :timeout))))}
           (fn [w] (sp/with-world w (let [out (f)] (if (vector? out) out (sp/value out 10000 :timeout))))))]
    (when (> reps 1) (prn k (/ (:median-elapsed-ns m) 1e6) (:median-jvm-thread-allocated-bytes m)))))
(doseq [c cases] (trial c 100 1))
(doseq [cs [cases (reverse cases) cases] c cs] (trial c 10 25))
(shutdown-agents)
