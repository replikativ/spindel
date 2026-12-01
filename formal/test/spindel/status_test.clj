(ns spindel.status-test
  "STATUS.md is what dev/status/status.edn renders to (dev/status/status.clj): every theorem a row
  names exists, its file:line is current, and the counts per status are computed."
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]
            [spindel.top]))

(load-file "dev/status/status.clj")

(deftest status-current
  (let [data ((resolve 'status/read-data)) defs ((resolve 'status/definitions))]
    (is (empty? ((resolve 'status/missing) data defs)) "a row names a theorem with no defining form")
    (is (= ((resolve 'status/render) data defs) (slurp "STATUS.md"))
        "STATUS.md is stale: run bb dev/status/status.clj")
    (doseq [g (:generated data)]
      (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str g))))
          (str g ": declared :generated but not a kernel constant")))))
