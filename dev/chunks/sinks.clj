;; clojure -J-Xmx1g -J-XX:ActiveProcessorCount=3 -M:bench dev/chunks/sinks.clj
(require '[org.replikativ.spindel.core :as sp]
         '[org.replikativ.spindel.experimental :refer [fuse]]
         '[missionary.core :as m])
(load-file "dev/scripts/weekly-perf/common.clj")
(def xs (vec (range (parse-long (or (first *command-line-args*) "5000")))))
(def xf (comp (filter odd?) (map inc)))
(def expected (into [] xf xs))
(def cases
  [[:lazy #(into [] (map inc (filter odd? xs)))]
   [:core-for #(into [] (for [x xs :when (odd? x)] (inc x)))]
   [:core-xf #(into [] xf xs)]
   [:m-xf #(m/? (m/reduce conj [] (m/eduction xf (m/seed xs))))]
   [:m-xf-transient #(persistent! (m/? (m/reduce conj! (transient []) (m/eduction xf (m/seed xs)))))]
   ;; Fuse the same stateless transforms directly into the Missionary reducer.
   [:m-direct #(persistent! (m/? (m/reduce (xf conj!) (transient []) (m/seed xs))))]
   [:m-ap #(m/? (m/reduce conj [] (m/ap (let [x (m/?> (m/seed xs))] (if (odd? x) (inc x) (m/amb))))))]
   [:sp-xf #(sp/into [] (sp/comp (sp/filter odd?) (sp/map inc)) xs)]
   [:fused-for #(fuse (sp/into [] (sp/for [x xs :when (odd? x)] (inc x))))]
   [:fused-chain #(fuse (sp/into [] (sp/map inc (sp/filter odd? xs))))]])
(defn trial [[k f] warm reps]
  (let [m (weekly-perf.common/measure
           {:operations (count xs) :warmup warm :repeats reps
            :setup #(sp/world {:slice-ms 0 :budget 1000000})
            :validate (fn [_ r] (assert (= r expected)))
            :cleanup (fn [w] (sp/release-world! w) (assert (true? (sp/await-complete w 5000 :timeout))))}
           (fn [w] (sp/with-world w (let [out (f)] (if (vector? out) out (sp/value out 10000 :timeout))))))]
    (prn k (/ (:median-elapsed-ns m) 1e6) (:median-jvm-thread-allocated-bytes m))))
(doseq [c cases] (trial c (max 120 (quot 6000000 (count xs))) 1))
(doseq [cs [cases (reverse cases) cases] c cs] (trial c 20 (max 31 (quot 755000 (count xs)))))
(shutdown-agents)
