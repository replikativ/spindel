(ns ^:ansatz/lean exists-intro-regression
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/theorem gap-exists-intro [n :- Nat]
  (Exists (fn [m :- Nat] (= m n)))
  (exact (Exists.intro n (Eq.refl n))))
