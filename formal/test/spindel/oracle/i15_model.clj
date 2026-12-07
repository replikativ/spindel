(ns spindel.oracle.i15-model
  (:require [spindel.inv.i15 :as i15]
            [spindel.inv.i15-witness :as witness]
            [spindel.state :as s]))

(defn coherent?
  "Check replay's model worlds against the evidence on actual engine results.
   The EDN uses the ordinary projection's [:ok|:err opaque-id] format."
  [before after witnesses]
  (let [evidence (mapv (fn [[_ {:keys [creditor epoch result reads]}]]
                         (let [[tag v] result
                               res (s/->RunResult (case tag :ok s/res-ok :err s/res-err) v)]
                           (witness/->I15Result creditor epoch res (mapv (fn [r] (witness/map->I15Read
                                   (assoc r :immutable (true? (:immutable r))
                                            :tag (if (= :err (:tag r)) s/res-err s/res-ok)))) reads))))
                       witnesses)]
    ;; i15-row compares each witness's result with the cache (`res-same`): the kept cache of an :equal
    ;; outcome, else the produced value
    (i15/i15-after before after evidence)))
