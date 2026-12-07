(ns spindel.oracle.i15-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is]]
            [spindel.oracle :as o]
            [spindel.oracle.i15 :as i15]))

(defn- sample [suffix]
  (let [r (io/resource (str "spindel/oracle/i15-" suffix ".edn"))] (o/recorded-log (io/file r) (edn/read-string (slurp r)))))

(deftest check-fixed-logs
  (let [parent (sample "parent")
        cut (:proj (first (filter #(= :fork-host (first (:item %))) parent)))]
    (is (some? cut))
    (is (empty? (i15/check-log parent nil)))
    (is (empty? (i15/check-log (sample "nested") nil)))
    (let [child (sample "child")]
      (is (= 1 (get-in (first child) [:witnesses 4 :reads 0 :version])))
      (is (empty? (i15/check-log child cut))))
    (is (empty? (i15/check-log (sample "stale") nil))))
  (let [log (sample "writes")
        completions (filter #(= :complete (first (:item %))) log)
        [older newer] (take-last 2 completions)
        evidence #(get-in % [:witnesses 4])]
    (is (empty? (i15/check-log log nil)))
    (is (= (:result (evidence older)) (:result (evidence newer))))
    (is (= (get-in older [:proj :comps 4 :version]) (get-in newer [:proj :comps 4 :version])))
    (is (true? (:result-equal? (evidence newer))))
    (is (= [2 3] (mapv #(get-in (evidence %) [:reads 0 :version]) [older newer])))
    (is (= :reads (:reason (first (i15/violations nil (:proj newer)
                                   (assoc-in (:witnesses newer) [4 :reads] (:reads (evidence older))))))))))

(deftest unfilled-any-loser
  (let [log (sample "await-any")
        {:keys [proj witnesses]} (first (filter #(= :complete (first (:item %))) log))
        stale (assoc-in proj [:sources 3 :version] 1)]
    (is (empty? (i15/check-log log nil)))
    (is (= [{:reason :current-version :debtor 3 :seen 0 :current 1 :comp 5}]
           (i15/violations nil stale witnesses)))))

(deftest restarted-body-skips-old-read
  (let [log (sample "restart-skips-read")
        post (last (filter #(= :complete (first (:item %))) log))]
    (is (empty? (i15/check-log log nil)))
    (is (= [] (get-in post [:witnesses 5 :reads])))
    (is (nil? (get-in post [:proj :edges 10])))))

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
    (is (empty? (i15/violations nil p (assoc-in body [4 :result-equal?] false))) "the witness is the projected cache")
    (is (= :result (:reason (first (i15/violations nil p (assoc-in body [4 :result] [:ok 12]))))))
    (is (= [{:reason :reads :comp 4 :saved [[3 2]] :body [[3 1]]}]
           (i15/violations nil p stale)))))

;; `:result-equal?` (verify, §11.4) marks an :equal outcome that kept the earlier cache; a :changed
;; completion has it false. Either way the witness's result is the one the projection holds.
(deftest witness-result-is-the-projected-cache
  (let [p {:comps {4 {:idle true :pending 0 :epoch 1 :done-epoch 1 :result [:ok 7] :validity []}}}
        w (fn [equal? result] {4 {:creditor 4 :epoch 1 :reads [] :result-equal? equal? :result result}})]
    (is (= [] (i15/violations nil p (w false [:ok 7]))) "a changed completion publishes its own value")
    (is (= [] (i15/violations nil p (w true [:ok 7]))) "an equal outcome keeps the cache")
    (is (= [{:reason :result :comp 4}] (i15/violations nil p (w true [:ok 9])))
        "a kept cache that is not the projected one")
    (is (= [{:reason :result :comp 4}] (i15/violations nil p (w false [:ok 9])))
        "a produced value that is not the projected one")))
