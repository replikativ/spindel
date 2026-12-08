(ns ^:ansatz/lean spindel.inv.i1-runs
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i1-runs."
  (:require [ansatz.core :as a]
            [clojure.walk]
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
            [spindel.inv.i5 :refer :all]
            [spindel.inv.i1-owners :refer :all]))

;; ---- R1: a resource's owner run exists and lists it (every run row with its id lists it)
(a/defn res-of-run [z :- ResRow, r :- RunRow] Bool (Bool.and (Nat.beq (:id r) (:owner z)) (nat-mem (:id z) (:resources r))))
(a/defn r1-ok [rs :- (List RunRow), z :- ResRow] Bool (Bool.and (tbl-any (res-of-run z) rs) (tbl-all (listed-in z) rs)))
;; ---- R2: a run's entity and scope exist
(a/defn r2-ok [w :- World, r :- RunRow] Bool
  (Bool.and (Bool.or (comp-has w (:of r)) (task-has w (:of r))) (scope-has w (:scope r))))
;; ---- R3: a run is not done, or it has a cleanup entry, or it is exempt
(a/defn r3-ok [cl :- (List CleanupRow), xr :- (List Nat), r :- RunRow] Bool
  (Bool.or (run-alive r) (Bool.or (tbl-has cleanup-id (:id r) cl) (reach-mem (:id r) xr))))
(a/defn i1-runs-keys-rest [xr :- (List Nat), w :- World] Bool
  (Bool.and (tbl-all (r1-ok (:runs w)) (:res w))
   (Bool.and (tbl-all (r2-ok w) (:runs w)) (tbl-all (r3-ok (:cleanup w) xr) (:runs w)))))
(a/defn i1-runs-exempt [xr :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (i1-runs-keys-rest xr w)))
(a/defn i1-runs [w :- World] Bool (i1-runs-exempt (List.nil Nat) w))
(a/defn i1-runs-rest [w :- World] Bool (i1-runs-keys-rest (List.nil Nat) w))

;; ---- run rows: an edit that keeps (id, entity, scope, alive, resources)
(a/structure RKR [] (id Nat) (of Nat) (scope Nat) (alive Bool) (res (List Nat)))
(a/defn rkr [r :- RunRow] RKR (RKR.mk (:id r) (:of r) (:scope r) (run-alive r) (:resources r)))

;; ---- resource rows: an edit that keeps (id, owner)
(a/structure RZK [] (id Nat) (owner Nat))
(a/defn rzk [z :- ResRow] RZK (RZK.mk (:id z) (:owner z)))

;; ---- run rows made (or kept) alive: parking (id, entity, scope, resources kept)
(a/structure RKR0 [] (id Nat) (of Nat) (scope Nat) (res (List Nat)))
(a/defn rkr0 [r :- RunRow] RKR0 (RKR0.mk (:id r) (:of r) (:scope r) (:resources r)))

(a/defn i1-runs-exempt-rest [xr :- (List Nat), w :- World] Bool (i1-runs-keys-rest xr w))

;; ---- remove-if-empty: an empty subtree holds no run scope
(a/structure SDK [] (runs (List RunRow)) (res (List ResRow)) (cl (List CleanupRow)) (comps (List CompRow)) (tasks (List TaskRow)))
(a/defn sdk [w :- World] SDK (SDK.mk (:runs w) (:res w) (:cleanup w) (:comps w) (:tasks w)))

;; ===========================================================================
;; T12's retirable run: the cascade's last job retires it (bundles run-retirable, run-gone over the cascade's jobs)
;; ===========================================================================
(a/defn kr-ok [k :- Nat, r :- RunRow] Bool (Bool.or (Bool.not (Nat.beq (:id r) k)) (retirable r)))
(a/defn run-retirable-rest [k2r :- Nat, w :- World] Bool (tbl-all (kr-ok k2r) (:runs w)))
(a/defn run-retirable [k2r :- Nat, w :- World] Bool (Bool.and (well-formed w) (run-retirable-rest k2r w)))
(a/defn ne-ok [k :- Nat, r :- RunRow] Bool (Bool.not (Nat.beq (:id r) k)))
(a/defn run-gone-rest [k3r :- Nat, w :- World] Bool (tbl-all (ne-ok k3r) (:runs w)))
(a/defn run-gone [k3r :- Nat, w :- World] Bool (Bool.and (well-formed w) (run-gone-rest k3r w)))

(a/defn is-jr [k :- Nat, j :- Job] Bool (match j (jcancel a b) false (jretire x) (Nat.beq x k) (jclose s) false))
(a/defn jr-in [k :- Nat, ks :- (List Job)] Bool (tbl-any (is-jr k) ks))

;; ---- literal I1, all clauses
(a/defn lit-i1-runs [w :- World] Bool (Bool.and (tbl-all (res-owner-ok w) (:res w)) (tbl-all (run-entity-ok w) (:runs w))))

(a/defn chain-to-i1-runs [w :- World] Bool (Bool.and (chain-to-i1-detached-closed w) (i1-runs w)))

