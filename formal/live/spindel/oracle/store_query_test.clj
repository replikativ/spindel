(ns spindel.oracle.store-query-test
  "V3 creates ordinary T1/T20/T7/T2 events. Check the runtime projection
   through the engine model, including the operation boundary."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.fake-store :as fake]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle :as oracle]))

(deftest a-query-across-registration-and-refresh
  (let [root (sp/world {:slice-ms 0 :verify? true :hook (verify/projecting-hook)})
        s (fake/fake-store :s)
        report (sp/with-world root
                 (sp/spin
                  (if (contains? (stores/track-ids) :s)
                    (stores/query :s identity)
                    :absent)))]
    (try
      (is (= :absent (sp/value report 5000 ::timeout)))
      (stores/register! root :s s)
      (is (= #{} (sp/value report 5000 ::timeout)))
      (fake/app-write! s :canonical)
      (stores/refresh! root)
      (is (= #{:canonical} (sp/value report 5000 ::timeout)))
      (finally
        (is (= :deleted (:status (stores/await-closed (stores/close! root) 5000))))))
    (let [log (verify/log root)
          ops (frequencies (map (comp first :item) log))
          res (oracle/replay log :strict? true :logged-only? true)]
      (is (= 2 (:pin ops) (:write ops)))
      (is (pos? (:track ops)))
      (is (empty? (:skipped res)))
      (is (zero? (:resyncs res)))
      (is (empty? (:divergences res)) (pr-str (take 1 (:divergences res)))))))

(defn check []
  (let [{:keys [fail error] :as result} (clojure.test/run-tests 'spindel.oracle.store-query-test)]
    (assoc result :status (if (zero? (+ fail error)) :pass :divergence))))
