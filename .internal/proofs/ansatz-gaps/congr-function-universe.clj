(ns ^:ansatz/lean congr-function-universe
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/theorem congr-function-universe [a :- Bool, b :- Bool, c :- Bool, d :- Bool]
  (=> (= a b) (= c d) (= (Bool.and a c) (Bool.and b d)))
  (intros h1 h2)
  (exact (congr (congrArg Bool.and h1) h2)))
