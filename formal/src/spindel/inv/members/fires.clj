(ns ^:ansatz/lean spindel.inv.members.fires
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.fires."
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
            [spindel.inv.alive-runs :refer :all]))

;; every activation other than aid is not obliged to member x
(a/defn current-members-fb [xm :- (List Nat), w :- World, x :- Nat, aid :- Nat, b :- ActRow] Bool (Bool.or (Nat.beq (:id b) aid) (current-members-fa xm w x b)))
(a/defn current-members-freeb [xm :- (List Nat), w :- World, x :- Nat, aid :- Nat] Bool (tbl-all (current-members-fb xm w x aid) (:acts w)))
(a/defn current-members-ndx [x :- Nat, e :- EdgeRow] Bool (Bool.not (Nat.beq (:debtor e) x)))

;; ---- invalidate-dependents: the scanned ids name dep edges, and every edit keeps the edges' kinds
(a/defn current-members-kd [x :- Nat, e :- EdgeRow] Bool (Bool.or (Bool.not (Nat.beq (:id e) x)) (Nat.beq (:kind e) ek-dep)))
(a/defn current-members-kds [es :- (List EdgeRow), x :- Nat] Bool (tbl-all (current-members-kd x) es))
