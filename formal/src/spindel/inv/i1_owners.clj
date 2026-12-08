(ns ^:ansatz/lean spindel.inv.i1-owners
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i1-owners."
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
            [spindel.inv.i10 :refer :all]
            [spindel.inv.i11 :refer :all]
            [spindel.inv.i1-scopes :refer :all]
            [spindel.inv.i5 :refer :all]))

;; ===========================================================================
;; Part A. The owner count never grows through normalization (bundle NZ)
;; ===========================================================================

;; ---- the owner count: rows (sources, tasks, computations) with a non-zero owner
(a/defn nzs [s :- SourceRow] Bool (Bool.not (Nat.beq (:owner s) 0)))
(a/defn nzt [t :- TaskRow] Bool (Bool.not (Nat.beq (:owner t) 0)))
(a/defn nzc [c :- CompRow] Bool (Bool.not (Nat.beq (:owner c) 0)))
(a/defn own-count [w :- World] Nat
  (+ (tbl-count nzs (:sources w)) (+ (tbl-count nzt (:tasks w)) (tbl-count nzc (:comps w)))))
(a/defn owner-count-at-most [n :- Nat, w :- World] Bool (Bool.and (well-formed w) (Nat.ble (own-count w) n)))
(a/defn owner-count-at-most-rest [n :- Nat, w :- World] Bool (Nat.ble (own-count w) n))

;; ===========================================================================
;; Part B. Detach lowers it when there is an orphan; Rule R terminates with no orphan
;; ===========================================================================

;; ---- detach strictly lowers the owner count when there is an orphan

(a/defn id-nz [A :- Type :implicit, idf :- (=> A Nat), q :- (=> A Bool), L :- (List Nat), r :- A] Bool
  (Bool.and (reach-mem (idf r) L) (q r)))

;; ---- the owner view of a world: sources, tasks, computation (id, has-owner) keys
(a/structure CK1 [] (id Nat) (nz Bool))
(a/defn ck1 [c :- CompRow] CK1 (CK1.mk (:id c) (nzc c)))
(a/defn ck1s [cs :- (List CompRow)] (List CK1) (match cs nil (List.nil CK1) (cons h t) (List.cons CK1 (ck1 h) (ck1s t))))
(a/structure OW [] (srcs (List SourceRow)) (tsks (List TaskRow)) (cks (List CK1)))
(a/defn ow [w :- World] OW (OW.mk (:sources w) (:tasks w) (ck1s (:comps w))))

;; a source without an owner scope is closed (detached), or is a running router's control or topic stream
;; (§4.3: owned by its router, whose close obligation closes it)
(a/defn src0-ok [w :- World, s :- SourceRow] Bool (Bool.or (nzs s) (Bool.or (Bool.not (:open s)) (router-holds w (:id s)))))
(a/defn rscope-nz [r :- RunRow] Bool (Bool.not (Nat.beq (:scope r) 0)))
;; a router's id is fresh (below the allocator) and no other router's: the close obligation's row update
;; names one router
(a/defn router-below [n :- Nat, x :- RouterRow] Bool (Nat.blt (:id x) n))
(a/defn routers-ok [w :- World] Bool
  (Bool.and (tbl-all (router-below (:next-id w)) (:routers w)) (nat-nodup (tbl-ids router-id (:routers w)))))
(a/defn i1-detached-closed-rest [w :- World] Bool
  (Bool.and (tbl-all (src0-ok w) (:sources w)) (Bool.and (tbl-all rscope-nz (:runs w)) (routers-ok w))))
(a/defn i1-detached-closed [w :- World] Bool (Bool.and (well-formed w) (i1-detached-closed-rest w)))

;; ---- literal I1: the owners of tasks, computations and sources
(a/defn lit-i1-own [w :- World] Bool
  (Bool.and (tbl-all (task-owner-ok w) (:tasks w))
   (Bool.and (tbl-all (comp-owner-ok w) (:comps w)) (tbl-all (source-owner-ok w) (:sources w)))))

;; the combined bundle: chain-to-i1-detached-closed = chain-to-i5-dep-final && i1-detached-closed && the owner clauses
(a/defn chain-to-i1-detached-closed [w :- World] Bool (Bool.and (chain-to-i5-dep-final w) (Bool.and (i1-detached-closed w) (lit-i1-own w))))

