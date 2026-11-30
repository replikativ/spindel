(ns spindel.v2.oracle.generated.node
  "Run JVM-generated EDN cases on Node. With an output path, export journals
   for strict replay on the JVM. Without one, run the D1 repeatability gate."
  (:require [cljs.reader :as edn]
            [spindel.v2.oracle.generated.driver :as driver]
            ["node:fs" :as fs]))

(defn- run [{:keys [program schedule]}]
  (driver/run-program program schedule (+ (driver/now-ns) 30000000000)))

(defn -main [cases-path & [journals-path]]
  (let [cases (edn/read-string (.readFileSync fs cases-path "utf8"))]
    (if journals-path
      (let [runs (mapv run cases)]
        (.writeFileSync fs journals-path (pr-str runs))
        (println (pr-str {:cases (count runs) :failures (vec (mapcat :failures runs))}))
        (when (some (comp seq :failures) runs) (set! (.-exitCode js/process) 1)))
      (let [failure (some (fn [[i input]]
                            (let [a (run input) b (run input)]
                              (cond
                                (seq (:failures a)) {:index i :failures (:failures a)}
                                (seq (:failures b)) {:index i :failures (:failures b)}
                                (not= a b) {:index i :failure :determinism :program (:program input)
                                            :schedule (:schedule input)})))
                          (map-indexed vector cases))]
        (println (pr-str (if failure
                           (assoc failure :status :divergence)
                           {:status :pass :schedules (count cases) :determinism? true})))
        (when failure (set! (.-exitCode js/process) 1))))))

(set! *main-cli-fn* -main)
