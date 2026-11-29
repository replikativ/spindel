(ns spindel.v2.oracle.i15-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is]]
            [spindel.v2.oracle.i15 :as i15]))

(defn- sample [suffix]
  (edn/read-string (slurp (io/resource (str "spindel/v2/oracle/i15-" suffix ".edn")))))

(deftest check-fixed-logs
  (let [parent (sample "parent")
        cut (:proj (first (filter #(= :fork-host (first (:item %))) parent)))]
    (is (some? cut))
    (is (empty? (i15/check-log parent nil)))
    (is (empty? (i15/check-log (sample "nested") nil)))
    (is (empty? (i15/check-log (sample "child") cut)))
    (is (empty? (i15/check-log (sample "stale") nil))))
  (let [log (sample "writes")
        stale (i15/check-log log nil)
        first-bad (first stale)
        c (:comp first-bad)
        entry (nth log (:commit first-bad))]
    ;; T12 retains the previous equal object, including its older read tape.
    (is (= :complete (first (:item first-bad))))
    (is (= #{:epoch :reads} (set (map :reason stale))))
    (is (= (get-in entry [:proj :comps c :result]) (get-in entry [:witnesses c :result])))
    (is (= [2] (mapv :version (get-in entry [:witnesses c :reads]))))
    (is (some #(and (= :reads (:reason %)) (= [3] (mapv second (:saved %)))) stale))))

(deftest stale-nested-validation
  (let [cache {:idle true :pending 0 :version 1 :epoch 1 :done-epoch 1 :result [:ok 9]}
        prev {:sources {1 {:state 9 :version 2}}
              :comps {2 (assoc cache :validity [[1 1]]) 3 (assoc cache :validity [[2 1]])}}
        post (-> prev (assoc-in [:comps 3 :idle] false)
                 (assoc-in [:comps 3 :validity] nil)
                 (assoc :edges {4 {:kind :dep :creditor 3 :debtor 2 :seen 1}}))
        evidence (into {} (for [[c d] [[2 1] [3 2]]]
                            [c {:creditor c :epoch 1 :result [:ok 9]
                                :reads [{:debtor d :version 1 :epoch 1 :value 9}]}]))]
    (is (= [{:reason :reactivation :comp 3}] (i15/violations prev post evidence)))
    (is (empty? (i15/violations nil prev evidence)) "idle keeps the historical version")
    (is (= :reads (:reason (first (i15/violations nil prev (update-in evidence [2 :reads] into (:reads (evidence 2)))))))
        "a duplicated read cannot match one saved entry")))

(deftest equal-value-stale-witness
  (let [p {:sources {3 {:state 22 :version 2}}
           :comps {4 {:result [:ok 11] :version 1 :idle true :done-epoch 3 :epoch 3
                      :validity [[3 2]]}}}
        body {4 {:creditor 4 :epoch 3 :result [:ok 11]
                 :reads [{:debtor 3 :version 2 :epoch 3 :value 22}]}}
        stale (assoc-in body [4 :reads 0 :version] 1)]
    (is (empty? (i15/violations nil p body)))
    (is (= [{:reason :reads :comp 4 :saved [[3 2]] :body [[3 1]]}]
           (i15/violations nil p stale)))))
