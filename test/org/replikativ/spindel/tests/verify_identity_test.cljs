(ns org.replikativ.spindel.tests.verify-identity-test
  (:require [cljs.test :refer-macros [deftest is]]
            [org.replikativ.spindel.core :as core]))

(deftest opaque-identity-in-verification-journals
  (let [w (core/world {:verify? true :inline? true})
        child (core/fork! w)
        k (fn [value] value)
        ek (fn [value] value)
        a (core/cleanup-operation w child k)
        b (core/cleanup-operation w child k)
        intern #(core/intern-opaque! w %)
        ids (mapv intern [k ek a b])]
    (try
      (is (every? pos-int? ids))
      (is (= 4 (count (distinct ids))))
      (is (= ids (mapv intern [k ek a b])))
      (is (= (intern [k {:operation a}]) (intern (list k {:operation a}))))
      (is (not= (intern [k a]) (intern [k b])))
      (finally (core/release-world! w)))))
