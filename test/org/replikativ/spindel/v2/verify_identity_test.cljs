(ns org.replikativ.spindel.v2.verify-identity-test
  (:require [cljs.test :refer-macros [deftest is]]
            [org.replikativ.spindel.v2.core :as v2]))

(deftest opaque-identity-in-verification-journals
  (let [w (v2/world {:verify? true :inline? true})
        child (v2/fork! w)
        k (fn [value] value)
        ek (fn [value] value)
        a (v2/cleanup-operation w child k)
        b (v2/cleanup-operation w child k)
        intern #(v2/intern-opaque! w %)
        ids (mapv intern [k ek a b])]
    (try
      (is (every? pos-int? ids))
      (is (= 4 (count (distinct ids))))
      (is (= ids (mapv intern [k ek a b])))
      (is (= (intern [k {:operation a}]) (intern (list k {:operation a}))))
      (is (not= (intern [k a]) (intern [k b])))
      (finally (v2/release-world! w)))))
