(ns ^:ansatz/lean spindel.util
  "Small generic definitions shared by layer 2 (kernel-checked, Init only).

    fupd f k v    function update at a Nat key: (fupd f k v) x = v if x = k, else f x
    fupd-same     (fupd f k v) k = v
    fupd-other    x /= k -> (fupd f k v) x = f x
    nbeq-ne       a /= b -> Nat.beq a b = false

  Used by spindel.layer2.sys (a system's cells and publications are functions Nat -> Cell / Pub). These
  were part of spindel.cow, the forward-map physical model that spindel.layer2.mvcc superseded; cow is
  retired (see git history before this namespace) and only these four are kept, with unchanged names
  and statements. spindel.layer2.mvcc has its own copies (`mv-upd`, `mv-nbeq-ne`) and needs nothing here."
  (:require [ansatz.core :as a]))

(a/load-init!)

;; function update at a Nat key
(a/defn fupd [A :- Type :implicit, f :- (=> Nat A), k :- Nat, v :- A] (=> Nat A)
  (fn [x :- Nat] (if (Nat.beq x k) v (f x))))
