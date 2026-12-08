(ns ^:ansatz/lean spindel.inv.members.step
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.step."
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
            [spindel.inv.members.bundle :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.inv.members.cascade :refer :all]
            [spindel.inv.members.base :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.inv.members.await-wire :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.inv.members.await-fill :refer :all]
            [spindel.inv.members.await-post :refer :all]
            [spindel.inv.members.dispatch :refer :all]
            [spindel.inv.members.complete :refer :all]
            [spindel.inv.members.raw :refer :all]
            [spindel.inv.tomb :refer :all]))

;; ===========================================================================
;; The frame bundle members-round-frame zl zf zd zs: facts that the frame current-members-fm transports, carried through the cascades
;; of the normalization pass (a part of the generic tree: its sites below).
;;   - every id of zf is free (current-members-free zl): the non-dep edges on the round's strays, free at the pass start
;;   - no activation holds a current run of a computation of zd (the strays demoted so far)
;;   - every edge is a dep edge, or its debtor is outside zs, or its id is in zf
;; ===========================================================================
(a/defn members-round-frame-nr [cs :- (List CompRow), d :- Nat, b :- ActRow, r :- RunRow] Bool
  (Bool.not (Bool.and (Nat.beq (:id r) (:run b)) (Bool.and (Nat.beq (:of r) d) (tbl-any (current-members-cur (current-members-run-key r)) cs)))))
(a/defn members-round-frame-nb [cs :- (List CompRow), rs :- (List RunRow), d :- Nat, b :- ActRow] Bool (tbl-all (members-round-frame-nr cs d b) rs))
(a/defn members-round-frame-nh [w :- World, d :- Nat] Bool (tbl-all (members-round-frame-nb (:comps w) (:runs w) d) (:acts w)))
(a/defn members-round-frame-e [S :- (List Nat), F :- (List Nat), e :- EdgeRow] Bool
  (Bool.or (Nat.beq (:kind e) ek-dep) (Bool.or (Bool.not (reach-mem (:debtor e) S)) (reach-mem (:id e) F))))
(a/defn members-round-frame-rest [zl :- (List Nat), zf :- (List Nat), zd :- (List Nat), zs :- (List Nat), w :- World] Bool
  (Bool.and (tbl-all (current-members-free zl w) zf) (Bool.and (tbl-all (members-round-frame-nh w) zd) (tbl-all (members-round-frame-e zs zf) (:edges w)))))
(a/defn members-round-frame [zl :- (List Nat), zf :- (List Nat), zd :- (List Nat), zs :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (members-round-frame-rest zl zf zd zs w)))

;; ---- the fold over the strays: the demoted ones are collected in the bundle's zd
(a/defn current-members-acc [R :- (List Nat), D :- (List Nat)] (List Nat) (match R nil D (cons x t) (current-members-acc t (List.cons Nat x D))))

;; ===========================================================================
;; The pass: start (the bundle at the round's world), end (the strays' exemption is undone), normalize-round
;; ===========================================================================
(a/defn members-round-frame-pick [S :- (List Nat), e :- EdgeRow] Bool (Bool.and (Bool.not (Nat.beq (:kind e) ek-dep)) (reach-mem (:debtor e) S)))
(a/defn chain [w :- World] Bool (Bool.and (chain-to-edge-kinds w) (current-members (List.nil Nat) w)))
