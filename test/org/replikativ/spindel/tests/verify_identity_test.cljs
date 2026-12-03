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
        ids (mapv intern [k ek a b])
        v [k {:operation a}]]
    (try
      (is (every? pos-int? ids))
      (is (= 4 (count (distinct ids))))
      (is (= ids (mapv intern [k ek a b])))
      (is (= (intern v) (intern v)) "the same object")
      (is (not= (intern v) (intern [k {:operation a}])) "an equal but distinct object (§11.4)")
      (is (= (intern "s") (intern (str "s" ""))) "a primitive keys by its value")
      (is (= 1 (intern (core/cancelled-ex :x))))
      (is (= 2 (intern (core/closed-ex))))
      (is (< 2 (intern :org.replikativ.spindel.core/closed)) "no user value reaches the control channel")
      (is (< 2 (intern (ex-info "user" {:spindel/cancelled true}))))
      (finally (core/release-world! w)))))
