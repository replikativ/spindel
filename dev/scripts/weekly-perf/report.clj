(require '[clojure.edn :as edn]
         '[clojure.java.io :as io]
         '[clojure.string :as str])

(defn measurements [directory]
  (let [read-result #(edn/read-string (slurp (io/file directory %)))
        engine (read-result "engine.edn")
        inference (read-result "inference.edn")]
    (into [[{:scenario (:case inference)} inference]]
          (map (fn [{:keys [measurement post-gc-jvm-heap] :as workload}]
                 [(dissoc workload :measurement :post-gc-jvm-heap)
                  (assoc measurement :heap-delta (:delta-bytes post-gc-jvm-heap))]))
          (:cases engine))))

(let [[current previous] *command-line-args*
      read-text (fn [d name] (str/trim (slurp (io/file d name))))
      comparable? (and previous (.exists (io/file previous "environment"))
                       (= (read-text previous "environment") (read-text current "environment")))
      baseline (when comparable? (into {} (measurements previous)))]
  (println "Measured revision" (read-text current "revision"))
  (if comparable?
    (println "Throughput change relative to" (read-text previous "revision"))
    (println "Initial baseline for this workload and runner configuration."))
  (doseq [[workload m] (measurements current)]
    (let [rate (:median-operations-per-second m)
          old-rate (:median-operations-per-second (get baseline workload))
          change (when old-rate (* 100.0 (dec (/ rate old-rate))))
          alloc (:median-jvm-thread-allocated-bytes m)]
      (println (pr-str workload)
               (format "%.1f ops/s (sample range %.1f .. %.1f)" rate
                       (apply min (:operations-per-second m)) (apply max (:operations-per-second m)))
               (if change (format "%+.1f%%" change) "")
               (if alloc (format "%.1f allocated bytes/op" (double (/ alloc (:operations m)))) "")
               (if-some [delta (:heap-delta m)] (str delta " post-GC heap delta bytes") "")))))
