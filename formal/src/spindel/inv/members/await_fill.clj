(ns ^:ansatz/lean spindel.inv.members.await-fill
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.await-fill."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.inv.rank-step :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.inv.validation-root :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.inv.members.cascade :refer :all]
            [spindel.inv.members.base :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.inv.members.await-wire :refer :all]
            [spindel.progress.l5 :refer :all]))

(a/defn current-members-install [a :- Nat, ds :- (List Nat), acc :- AwAcc] World
  (act-upd (:world acc) a
    (act-set-members (mk-members (:pairs acc) 0 ds))))

(a/defn current-members-fill-prefix [a :- Nat, ds :- (List Nat), acc :- AwAcc,
                       pre :- (List Nat)] World
  (nat-fold (fast-fill (:pairs acc)) (current-members-install a ds acc) pre))

(a/defn current-members-pending-exempt [ps :- (List DE), tail :- (List Nat),
                          xm :- (List Nat)] (List Nat)
  (match tail
    nil xm
    (cons d t) (List.cons Nat (pair-edge d ps)
                        (current-members-pending-exempt ps t xm))))
