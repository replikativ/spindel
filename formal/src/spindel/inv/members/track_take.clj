(ns ^:ansatz/lean spindel.inv.members.track-take
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.track-take."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [clojure.walk :as walk]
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
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.progress.measures :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.inv.i14 :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.inv.members.fires :refer :all]))
;; ---- activation changes, generalized: a member's first activation may change when the member is exempt
;; or names no edge (then no obliged activation can hold it)
(a/defn current-members-ayg [xm :- (List Nat), es :- (List EdgeRow), as :- (List ActRow), as2 :- (List ActRow), a :- ActRow, a2 :- ActRow, y :- Nat] Bool
  (Bool.and (reach-mem y (act-contrib a))
   (Bool.or (reach-mem y xm)
    (Bool.or (Bool.not (tbl-has edge-id y es))
             (Bool.or (Bool.not (opt-test (current-members-first (:id a)) (act-with-member y as))) (opt-test (current-members-first (:id a2)) (act-with-member y as2)))))))
(a/defn current-members-akqg [xm :- (List Nat), es :- (List EdgeRow), as :- (List ActRow), as2 :- (List ActRow), a2 :- ActRow, a :- ActRow] Bool
  (Bool.and (Nat.beq (:id a) (:id a2)) (Bool.and (Nat.beq (:run a) (:run a2)) (tbl-all (current-members-ayg xm es as as2 a a2) (act-contrib a2)))))
(a/defn current-members-ridk [r :- RunRow, q :- RunRow] Bool (Bool.or (Bool.not (Nat.beq (:id q) (:id r))) (current-members-rkq r q)))
