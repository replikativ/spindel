(ns org.replikativ.spindel.tests.verify-identity-test
  (:require [cljs.test :refer-macros [deftest is]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core]))

(deftest opaque-identity-in-verification-journals
  (let [w (core/world {:verify? true :inline? true})
        child (core/fork! w)
        k (fn [value] value)
        ek (fn [value] value)
        a (engine/cleanup-operation w child k)
        b (engine/cleanup-operation w child k)
        intern #(engine/intern-opaque! w %)
        ids (mapv intern [k ek a b])
        v [k {:operation a}]]
    (try
      (is (every? pos-int? ids))
      (is (= 4 (count (distinct ids))))
      (is (= ids (mapv intern [k ek a b])))
      (is (= (intern v) (intern v)) "the same object")
      (is (not= (intern v) (intern [k {:operation a}])) "an equal but distinct object (§11.4)")
      (is (= (intern "s") (intern (str "s" ""))) "a primitive keys by its value")
      (is (= 1 (intern (engine/cancelled-ex :x))))
      (is (= 2 (intern (engine/closed-ex))))
      (is (< 2 (intern :org.replikativ.spindel.core/closed)) "no user value reaches the control channel")
      (is (< 2 (intern (ex-info "user" {:type ::core/cancelled :reason ::core/cancelled}))))
      (let [identity #(engine/intern-identity! w %)
            c1 (engine/closed-ex) c2 (engine/closed-ex)]
        (is (not= (identity c1) (identity c2)) "fresh control objects keep their own identity IDs")
        (is (< 2 (identity c1)))
        ;; primitives key by SameValue (Object.is), the capture comparison's
        (is (= (identity js/NaN) (identity (/ 0 0))))
        (let [neg-zero (js/Number "-0")]
          (is (js/Object.is neg-zero (- 0)))
          (is (not= (identity 0) (identity neg-zero)))
          (is (= (identity neg-zero) (identity (* -1 0))))
          (is (= (intern neg-zero) (identity neg-zero)))))
      (finally (core/release-world! w)))))
