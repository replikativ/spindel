(ns ^:ansatz/lean spindel.layer2.fork-signal
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.layer2.fork-signal."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.step]
            [spindel.engine :refer [world-step]]
            [spindel.layer2.sys :refer [derive-world sys-fork sys-step]]))

(a/defn signal-payload [w :- World, i :- Nat] (Option Nat)
  (match (source-find w i)
    none (Option.none Nat)
    (some s) (if (Nat.beq (:kind s) sk-signal) (Option.some Nat (:state s)) (Option.none Nat))))

(a/defn single-signal-world [v :- Nat] World
  (:world (world-step empty-world (Item.create-source-top root-scope-id sk-signal v 3))))
