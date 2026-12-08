(ns ^:ansatz/lean spindel.inv.members.await-wire
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.members.await-wire."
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
            [spindel.inv.i1-runs :refer :all]))

;; Exact transparent helper meanings from the independently frozen annex.
(a/defn current-members-entry [xm :- (List Nat), w :- World, r :- RunRow,
                  ds :- (List Nat), mode :- Nat, st :- Nat, fresh :- Nat] Prop
  (And (= (chain-to-edge-kinds w) true)
   (And (= (current-members xm w) true)
    (And (= (tok-run w st) (Option.some RunRow r))
         (= (await-ok w r ds mode fresh) true)))))

(a/defn current-members-act [w :- World, r :- RunRow, ds :- (List Nat),
                mode :- Nat, k :- Nat, mine :- (List Nat)] ActRow
  (ActRow.mk (:next-id w) (:id r) mode (List.nil Member)
             (none-slots ds) (nat-len ds) k mine))

(a/defn current-members-prefix [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat,
                   k :- Nat, mine :- (List Nat), pre :- (List Nat)] AwAcc
  (await-wire r (:next-id w) mode k
    (AwAcc.mk (await-pre w r ds mode k mine) (List.nil DE) true) pre))

(a/defn current-members-debtors [ps :- (List DE)] (List Nat)
  (match ps nil (List.nil Nat)
    (cons p t) (List.cons Nat (:deb p) (current-members-debtors t))))

(a/defn current-members-pairs [pre :- (List Nat), tail :- (List Nat), ps :- (List DE)] Prop
  (And (forall [d :- Nat]
         (Iff (= (de-has d ps) true) (= (nat-mem d pre) true)))
   (And (= (nat-len (current-members-debtors ps)) (nat-len pre))
    (And (= (nat-nodup (current-members-debtors ps)) true)
     (And (forall [d :- Nat]
            (=> (= (nat-mem d tail) true) (= (de-has d ps) false)))
          (forall [p :- DE, q :- DE]
            (=> (List.Mem p ps) (List.Mem q ps) (= (:edge p) (:edge q))
                (= (:deb p) (:deb q)))))))))

(a/defn current-members-edge-fields [P :- World, r :- RunRow, a :- Nat, mode :- Nat,
                       k :- Nat, d :- Nat, e :- EdgeRow] Prop
  (And (= (:debtor e) d)
   (And (= (:at e) (:effect-index r))
    (And (= (:phase e) ph-armed)
     (And (= (:kind e) (if (as-dep P r d) ek-dep ek-wait))
      (And (= (:creditor e) (if (as-dep P r d) (:of r) a))
           (= (:cont e) (if (as-dep P r d) (await-cont r mode k) cont-restart))))))))

(a/defn current-members-support [xm :- (List Nat), W :- World, r :- RunRow, a :- Nat] Prop
  (And (= (current-members xm W) true)
   (And (= (i7-idle W) true)
    (And (= (act-runs-alive W) true)
     (And (= (comp-facts W) true)
      (And (= (alive-run-latest W) true)
       (And (= (marks-waiting (List.nil Nat) W) true)
        (And (= (edge-kinds W) true)
         (And (= (i10-task W) true)
          (And (= (awaiting-run-alive (:id r) W) true)
           (And (= (comp-awake-owns-run (:of r) (:id r) W) true)
                (= (acts-parked-exempt (Ex.mk (:id r) a) W) true))))))))))))

(a/defn current-members-shape [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat,
                  k :- Nat, mine :- (List Nat), W :- World] Prop
  (And (= (:acts W) (List.cons ActRow (current-members-act w r ds mode k mine) (:acts w)))
   (And (= (:runs W) (:runs (run-upd w (:id r) run-tick)))
    (And (= (:tasks W) (:tasks w))
     (And (= (:sources W) (:sources w))
      (And (= (:res W) (:res w))
           (forall [x :- Nat] (= (comp-has W x) (comp-has w x)))))))))
