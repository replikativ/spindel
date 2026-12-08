(ns ^:ansatz/lean spindel.inv.comp-facts
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.comp-facts."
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
            [spindel.inv.i8 :refer :all]))

;; ===========================================================================
;; Part A. The auxiliary facts and their transfer lemmas
;; ===========================================================================

(a/structure GDK [] (id Nat) (run Nat) (epoch Nat) (done Nat))
(a/defn gdkey [c :- CompRow] GDK (GDK.mk (:id c) (:run c) (:epoch c) (:done-epoch c)))
(a/defn gdk-id [k :- GDK] Nat (:id k))
(a/defn gdkeys [cs :- (List CompRow)] (List GDK)
  (match cs nil (List.nil GDK) (cons h t) (List.cons GDK (gdkey h) (gdkeys t))))
(a/defn comp-facts-dle [c :- GDK] Bool (Bool.and (Nat.ble (:done c) (:epoch c)) (Nat.blt 0 (:epoch c))))
(a/defn comp-facts-rof [c :- GDK, r :- RunRow] Bool (Bool.or (Bool.not (Nat.beq (:id r) (:run c))) (Nat.beq (:of r) (:id c))))
(a/defn comp-facts-ncur [c :- GDK, r :- RunRow] Bool
  (Bool.not (Bool.and (Nat.beq (:of r) (:id c)) (Bool.and (Nat.beq (:epoch r) (:epoch c)) (run-alive r)))))
(a/defn comp-facts-cde [rs :- (List RunRow), c :- GDK] Bool
  (Bool.or (Bool.not (Nat.beq (:done c) (:epoch c))) (tbl-all (comp-facts-ncur c) rs)))
(a/defn comp-facts-c [rs :- (List RunRow), n :- Nat, c :- GDK] Bool
  (Bool.and (comp-facts-dle c) (Bool.and (Nat.blt (:run c) n) (Bool.and (tbl-all (comp-facts-rof c) rs) (comp-facts-cde rs c)))))
(a/defn gdk [cs :- (List GDK), rs :- (List RunRow), n :- Nat] Bool
  (Bool.and (Nat.blt 0 n) (tbl-all (comp-facts-c rs n) cs)))
(a/defn comp-facts-rest [w :- World] Bool (gdk (gdkeys (:comps w)) (:runs w) (:next-id w)))
(a/defn comp-facts [w :- World] Bool (Bool.and (well-formed w) (comp-facts-rest w)))

;; ---- computation rows: cmono c c' (id kept, run kept or cleared, epoch not lowered, done-epoch kept or cleared)
(a/defn comp-facts-cmono [c :- GDK, d :- GDK] Bool
  (Bool.and (Nat.beq (:id d) (:id c))
   (Bool.and (Bool.or (Nat.beq (:run d) (:run c)) (Nat.beq (:run d) 0))
    (Bool.and (Nat.ble (:epoch c) (:epoch d))
              (Bool.or (Nat.beq (:done d) (:done c)) (Nat.beq (:done d) 0))))))

;; no run has id 0
(a/defn comp-facts-rnz [r :- RunRow] Bool (Bool.not (Nat.beq (:id r) 0)))

;; ---- run rows: rmono r r' (id, of, epoch kept; never revived)
(a/defn comp-facts-rmono [r :- RunRow, q :- RunRow] Bool
  (Bool.and (Nat.beq (:id q) (:id r))
   (Bool.and (Nat.beq (:of q) (:of r)) (Bool.and (Nat.beq (:epoch q) (:epoch r)) (Bool.or (Bool.not (run-alive q)) (run-alive r))))))

;; the run part of comp-facts-c, generic in the run list
(a/defn comp-facts-cr [rs :- (List RunRow), c :- GDK] Bool (Bool.and (tbl-all (comp-facts-rof c) rs) (comp-facts-cde rs c)))
;; a new run: fine for every computation it is checked against
(a/defn comp-facts-new-ok [r :- RunRow, c :- GDK] Bool
  (Bool.and (comp-facts-rof c r) (Bool.or (Bool.not (Nat.beq (:done c) (:epoch c))) (comp-facts-ncur c r))))

;; a new computation row: run 0, dle, and done-epoch /= epoch (checked by rfl at T3's `new-comp-row`)
(a/defn comp-facts-newc [k :- GDK] Bool
  (Bool.and (Nat.beq (:run k) 0) (Bool.and (comp-facts-dle k) (Bool.not (Nat.beq (:done k) (:epoch k))))))

;; ---- row functions: the computation edits that change the key (cmono) and the run edits that end a run
(a/structure GDRK [] (id Nat) (of Nat) (epoch Nat) (alive Bool))
(a/defn gdrk [r :- RunRow] GDRK (GDRK.mk (:id r) (:of r) (:epoch r) (run-alive r)))

;; ===========================================================================
;; Part D. comp-facts's own proofs: new runs, dispatch, completion, reactivation
;; ===========================================================================

;; a run edit on the rows with id x, all alive: the edit keeps id, of and epoch
(a/defn comp-facts-keeps [f :- (=> RunRow RunRow), r :- RunRow] Bool
  (Bool.and (Nat.beq (:id (f r)) (:id r)) (Bool.and (Nat.beq (:of (f r)) (:of r)) (Nat.beq (:epoch (f r)) (:epoch r)))))


;; ---- new runs (T4, T5, T11): a new run of `of` at epoch `ep` is fine for every computation
(a/defn comp-facts-ok-new [o :- Nat, e :- Nat, k :- GDK] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) o)) (Bool.or (Bool.not (Nat.beq (:epoch k) e)) (Bool.not (Nat.beq (:done k) (:epoch k))))))

;; ---- T11: the new run is at C's epoch e as read after expiry, before the suffix cut. Bundle dispatch-epoch-kept c e:
;; every row with id c has epoch >= e and done-epoch < e (cmono edits keep it: the epoch only
;; grows, done-epoch is kept or cleared, e > 0); at C's dispatch, needs-run gives it
(a/defn dispatch-epoch-kept-one [kc :- Nat, ke :- Nat, k :- GDK] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) kc)) (Bool.and (Nat.ble ke (:epoch k)) (Nat.blt (:done k) ke))))
(a/defn dispatch-epoch-kept-rest [kc :- Nat, ke :- Nat, w :- World] Bool (Bool.and (Nat.blt 0 ke) (tbl-all (dispatch-epoch-kept-one kc ke) (gdkeys (:comps w)))))
(a/defn dispatch-epoch-kept [kc :- Nat, ke :- Nat, w :- World] Bool (Bool.and (well-formed w) (dispatch-epoch-kept-rest kc ke w)))

;; ---- T12: done-epoch := epoch for the completed current run's computation; its run is done and,
;; by i10's cur-ok (a run at C's epoch is C.run, unique ids), it was C's only run at that epoch
(a/defn comp-facts-noal [o :- Nat, e :- Nat, q :- RunRow] Bool
  (Bool.not (Bool.and (Nat.beq (:of q) o) (Bool.and (Nat.beq (:epoch q) e) (run-alive q)))))
(a/defn comp-facts-u1 [r :- RunRow, q :- RunRow] Bool (Bool.or (Nat.beq (:id q) (:id r)) (comp-facts-noal (:of r) (:epoch r) q)))
(a/defn comp-facts-cce [w :- World, r :- RunRow] Bool
  (match (comp-find w (:of r)) none false (some c) (Nat.beq (:epoch r) (:epoch c))))

;; the combined bundle: chain-to-comp-facts = chain-to-i8-closed && comp-facts (no honest hypothesis)
(a/defn chain-to-comp-facts [w :- World] Bool (Bool.and (chain-to-i8-closed w) (comp-facts w)))

;; Theorem (the aux facts of the h-mark plan, PLAN z59 (0)): after every step from a chain-to-comp-facts world,
;; every computation has done-epoch <= epoch, 0 < epoch, and has no alive run at its epoch once
;; its result is set (done-epoch = epoch)
(a/defn comp-facts-fact [w :- World, c :- CompRow] Bool
  (Bool.and (Nat.ble (:done-epoch c) (:epoch c))
            (Bool.or (Bool.not (Nat.beq (:done-epoch c) (:epoch c))) (tbl-all (comp-facts-noal (:id c) (:epoch c)) (:runs w)))))

;; ===========================================================================
;; Part F. For the h-mark proof (PLAN z59 (1)): the marking's dirty set is closed backwards
;; ===========================================================================

;; every visited node of the worklist closure is a root or a successor of a visited node (no
;; convergence needed): the T2/T3 final-state argument reads a marked edge's debtor this way
(a/defn rinv-par [succ :- (=> Nat (List Nat)), z :- Nat, y :- Nat] Bool (reach-mem z (succ y)))
(a/defn rinv-q [succ :- (=> Nat (List Nat)), roots :- (List Nat), seen :- (List Nat), z :- Nat] Bool
  (Bool.or (reach-mem z roots) (tbl-any (rinv-par succ z) seen)))
