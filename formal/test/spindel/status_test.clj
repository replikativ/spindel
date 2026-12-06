(ns spindel.status-test
  "STATUS.md holds what it says. Every theorem a row names is looked up in the kernel (a source
  regex alone would also count a form inside `(comment ...)`) and audited like the headlines
  (spindel.trust/audit: no `sorryAx`, only Lean's standard axioms, no foreign or opaque function).
  And STATUS.md is what dev/status/status.edn renders to (dev/status/status.clj), so its file:line
  columns and its counts per status are current."
  (:require [clojure.test :refer [deftest is]]
            [spindel.trust :as trust]
            [spindel.top]
            [spindel.proof.top]
            [spindel.layer2.top]
            [spindel.proof.layer2.top]
            [spindel.layer2.mvcc]
            [spindel.proof.layer2.mvcc]
            [spindel.local]
            [spindel.proof.local]
            [spindel.inv.i15]
            [spindel.proof.inv.i15]))

(load-file "dev/status/status.clj")

(deftest status-theorems-hold
  (let [data ((resolve 'status/read-data))]
    (doseq [{:keys [id theorems]} (:rows data), t theorems]
      (is (= [] (trust/audit t)) (str id ": " t)))
    (doseq [g (:generated data)]
      (is (some? (trust/lookup g)) (str g ": declared :generated but not a kernel constant")))))

(deftest status-current
  (let [data ((resolve 'status/read-data)) defs ((resolve 'status/definitions))]
    (is (empty? ((resolve 'status/missing) data defs)) "a row names a theorem with no defining form")
    (is (= ((resolve 'status/render) data defs) (slurp "STATUS.md"))
        "STATUS.md is stale: run bb dev/status/status.clj")))
