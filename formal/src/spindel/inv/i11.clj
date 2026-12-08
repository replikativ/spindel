(ns ^:ansatz/lean spindel.inv.i11
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i11."
  (:require [ansatz.core :as a]
            [clojure.string :as str]
            [spindel.state :refer :all]
            [spindel.world-close :refer :all]
            [spindel.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.inv.i10 :refer :all]))

;; ===========================================================================
;; Part A. The bundle root-scope-reserved: id 2 is the root scope's (kind root -> id 2, parent 0), no run scope
;; is 2, the allocator is above 2, no fork marker owned by the root scope (C1c stage B, `fk-ok`)
;; ===========================================================================

(a/structure RootScopeReservedScopeKey [] (id Nat) (kind Nat) (parent Nat))
(a/defn root-scope-reserved-scope-key [s :- ScopeRow] RootScopeReservedScopeKey (RootScopeReservedScopeKey.mk (:id s) (:kind s) (:parent s)))
(a/defn root-scope-reserved-scope-key-id [k :- RootScopeReservedScopeKey] Nat (:id k))
(a/defn root-scope-reserved-scope-keys [ss :- (List ScopeRow)] (List RootScopeReservedScopeKey)
  (match ss nil (List.nil RootScopeReservedScopeKey) (cons h t) (List.cons RootScopeReservedScopeKey (root-scope-reserved-scope-key h) (root-scope-reserved-scope-keys t))))
(a/defn rscs [rs :- (List RunRow)] (List Nat)
  (match rs nil (List.nil Nat) (cons h t) (List.cons Nat (:scope h) (rscs t))))
(a/defn root-ok [k :- RootScopeReservedScopeKey] Bool
  (Bool.or (Bool.not (Bool.or (Nat.beq (:kind k) scope-root) (Nat.beq (:id k) 2)))
           (Bool.and (Nat.beq (:id k) 2) (Bool.and (Nat.beq (:kind k) scope-root) (Nat.beq (:parent k) 0)))))
(a/defn ne2 [x :- Nat] Bool (Bool.not (Nat.beq x 2)))
;; C1c stage B: no fork marker is owned by the root scope (the owner is the forking run's current scope)
(a/defn fk-ok [f :- ForkRow] Bool (ne2 (:owner f)))
(a/defn root-scope-reserved-keys-ok [sks :- (List RootScopeReservedScopeKey), rss :- (List Nat), fs :- (List ForkRow), n :- Nat] Bool
  (Bool.and (tbl-all root-ok sks) (Bool.and (tbl-all ne2 rss) (Bool.and (tbl-all fk-ok fs) (Nat.blt 2 n)))))
(a/defn root-scope-reserved-rest [w :- World] Bool (root-scope-reserved-keys-ok (root-scope-reserved-scope-keys (:scopes w)) (rscs (:runs w)) (:forks w) (:next-id w)))
(a/defn root-scope-reserved [w :- World] Bool (Bool.and (well-formed w) (root-scope-reserved-rest w)))

(a/structure RootScopeReservedView [] (sks (List RootScopeReservedScopeKey)) (rss (List Nat)) (fs (List ForkRow)) (n Nat))
(a/defn root-scope-reserved-view [w :- World] RootScopeReservedView (RootScopeReservedView.mk (root-scope-reserved-scope-keys (:scopes w)) (rscs (:runs w)) (:forks w) (:next-id w)))
(a/defn rsc-of [r :- RunRow] Nat (:scope r))
;; a root is the root scope or an obligation
(a/defn is2 [w :- World, y :- Nat] Prop (And (= y 2) (= (scope-has w 2) true)))

;; ---- the combined bundle and the step

(a/defn chain-to-i11a [w :- World] Bool (Bool.and (chain-to-i10-current w) (Bool.and (root-scope-reserved w) (inv-i11a w))))

;; World-close administrative state is separate from Rule R's row graph.
;; Its additional strong references are a target during a pending request
;; and children held until owner acknowledgement. The family step frames w.
(a/defn close-i11a [w :- World, c :- CloseLedger, held :- (=> Nat Bool), retains-target :- Bool] Prop
  (And (= (inv-i11a w) true)
       (And (=> (= retains-target true) (= (:requested c) true)) (holds-reachable c held))))
