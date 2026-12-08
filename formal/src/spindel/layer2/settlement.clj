(ns ^:ansatz/lean spindel.layer2.settlement
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.layer2.settlement."
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/inductive HolderReach [] :in Prop
  :indices [holder Nat sealed Bool worldDone Bool hostDone Bool pending (List Nat) deleted Bool hooksDone Bool]
  (start [k Nat] :where [k false false false (List.nil Nat) false false])
  (register [k Nat] [xs (List Nat)] [id Nat] [r (HolderReach k false false false xs false false)]
            :where [k false false false (List.cons id xs) false false])
  (seal [k Nat] [xs (List Nat)] [r (HolderReach k false false false xs false false)]
        :where [k true false false xs false false])
  (world [k Nat] [host Bool] [xs (List Nat)] [r (HolderReach k true false host xs false false)]
         :where [k true true host xs false false])
  (host [k Nat] [world Bool] [xs (List Nat)] [r (HolderReach k true world false xs false false)]
        :where [k true world true xs false false])
  (ack [k Nat] [sealed Bool] [world Bool] [host Bool] [prefix (List Nat)] [id Nat] [suffix (List Nat)]
       [r (HolderReach k sealed world host (List.append prefix (List.cons id suffix)) false false)]
       [child (HolderReach id true true true (List.nil Nat) true true)]
       :where [k sealed world host (List.append prefix suffix) false false])
  (delete [k Nat] [r (HolderReach k true true true (List.nil Nat) false false)]
          :where [k true true true (List.nil Nat) true false])
  (hooks [k Nat] [r (HolderReach k true true true (List.nil Nat) true false)]
         :where [k true true true (List.nil Nat) true true]))
