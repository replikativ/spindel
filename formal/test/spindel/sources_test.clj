(ns spindel.sources-test
  "spindel.sources reads what an `ns` form loads as Clojure does (`clojure.core/load-libs`): a
  vector whose second element is a libspec is a prefix group, not one lib."
  (:require [clojure.test :refer [deftest is]]
            [spindel.sources :as sources]))

(deftest ns-requires-reads-prefix-groups
  (is (= '#{spindel.proof.inv.rank spindel.proof.inv.i10 spindel.proof.state a.b c.d p.q}
         (sources/ns-requires
          '(ns x
             (:require [spindel.proof.inv [rank :refer :all] i10]
                       (spindel.proof state)
                       [a.b :as ab]
                       [c.d]
                       :reload)
             (:use (p q)))))))
