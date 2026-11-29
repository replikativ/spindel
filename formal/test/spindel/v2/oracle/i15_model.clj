(ns spindel.v2.oracle.i15-model
  (:require [spindel.v2.inv.i15 :as i15]
            [spindel.v2.inv.i15-witness :as witness]
            [spindel.v2.state :as s]))

(defn coherent?
  "Check replay's model worlds against the evidence on actual engine results.
   The EDN uses the ordinary projection's [:ok|:err opaque-id] format."
  [before after witnesses]
  (let [evidence (mapv (fn [[_ {:keys [creditor epoch result reads]}]]
                         (let [[tag v] result
                               res (s/->RunResult (case tag :ok s/res-ok :err s/res-err) v)]
                           (witness/->I15Result creditor epoch res (mapv witness/map->I15Read reads))))
                       witnesses)]
    (i15/i15-after before after evidence)))
