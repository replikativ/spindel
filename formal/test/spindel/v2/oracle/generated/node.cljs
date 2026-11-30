(ns spindel.v2.oracle.generated.node
  "Run JVM-generated EDN cases on Node. With an output path, export journals
   for strict replay on the JVM. Without one, run the D1 repeatability gate."
  (:require [cljs.reader :as edn]
            [spindel.v2.oracle.generated.driver :as driver]
            ["fs" :as fs]))

(defn- run [{:keys [program schedule]}]
  (driver/run-program program schedule (+ (driver/now-ns) 30000000000)))

(defn- divergence [i input]
  (let [a (run input) b (run input)]
    (cond
      (seq (:failures a)) {:index i :failures (:failures a)}
      (seq (:failures b)) {:index i :failures (:failures b)}
      (not= a b) {:index i :failure :determinism :program (:program input)
                  :schedule (:schedule input)})))

(defn- determinism!
  "One case per macrotask. Engine timers of finished runs (slices, metadata
   retries) fire between cases instead of accumulating behind one long turn."
  [cases]
  (let [n (count cases)]
    ((fn step [i]
       (if (= i n)
         (println (pr-str {:status :pass :schedules n :determinism? true}))
         (if-let [failure (divergence i (nth cases i))]
           (do (println (pr-str (assoc failure :status :divergence)))
               (set! (.-exitCode js/process) 1))
           (js/setImmediate #(step (inc i))))))
     0)))

(defn -main [cases-path & [journals-path]]
  (let [cases (vec (edn/read-string (.readFileSync fs cases-path "utf8")))]
    (if journals-path
      (let [runs (mapv run cases)]
        (.writeFileSync fs journals-path (pr-str runs))
        (println (pr-str {:cases (count runs) :failures (vec (mapcat :failures runs))}))
        (when (some (comp seq :failures) runs) (set! (.-exitCode js/process) 1)))
      (determinism! cases))))

(set! *main-cli-fn* -main)
