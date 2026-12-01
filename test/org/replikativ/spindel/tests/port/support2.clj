(ns org.replikativ.spindel.tests.port.support2
  (:require [clojure.test :refer [is]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn fixture [f]
  (let [divergences (atom [])
        w (core/world {:verify? true :hook (verify/checking-hook divergences)})]
    (binding [core/*world* w]
      (try (f)
           (finally
             (core/release-world! w)
             (is (empty? @divergences)
                 (str "Rule R divergences: " (vec (take 3 @divergences)))))))))

(defn outcome [h]
  (try [:ok (core/value h 2000 ::timeout)]
       (catch Exception e [:err e])))

(defn result [h] (second (outcome h)))

(defn wait-until [f]
  (let [deadline (+ (System/nanoTime) 2000000000)]
    (loop []
      (cond (f) true
            (> (System/nanoTime) deadline) false
            :else (do (Thread/sleep 5) (recur))))))
