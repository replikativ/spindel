;; clojure -M dev/chunks/fuse.clj
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.experimental :refer [fuse]])
(load-file "dev/scripts/weekly-perf/common.clj")
(def xs (vec (range 5000)))
(def expected (into [] (comp (filter odd?) (map inc)) xs))
(defn step [a x] (if (odd? x) (conj a (inc x)) a))
(def cases
  [[:core-for #(into [] (for [x xs :when (odd? x)] (inc x)))]
   [:core-xf #(into [] (comp (filter odd?) (map inc)) xs)]
   [:sp-xf #(sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) xs)]
   [:sp-hand-fold #(sp/reduce step [] xs)]
   [:sp-hand-pages #(org.replikativ.spindel.experimental/fold-vector step [] xs)]
   [:fused-for #(fuse (sp/into [] (sp/for [x xs :when (odd? x)] (inc x))))]
   [:fused-chain #(fuse (sp/into [] (sp/map inc (sp/filter odd? xs))))]
   [:sp-for #(sp/into [] (sp/for [x xs :when (odd? x)] (inc x)))]
   [:sp-chain #(sp/into [] (sp/map inc (sp/filter odd? xs)))]])
(doseq [[k f] cases]
  (let [m (weekly-perf.common/measure
           {:operations (count xs) :warmup 100 :repeats 31
            :setup #(sp/world {:slice-ms 0 :budget 1000000})
            :validate (fn [_ r] (assert (= r expected)))
            :cleanup (fn [w] (sp/release-world! w) (assert (true? (sp/await-complete w 5000 :timeout))))}
           (fn [w] (sp/with-world w (let [out (f)] (if (vector? out) out (sp/value out 10000 :timeout))))))]
    (prn k (/ (:median-elapsed-ns m) 1e6) (:median-jvm-thread-allocated-bytes m))))
(shutdown-agents)
