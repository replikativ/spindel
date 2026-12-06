(ns ^:ansatz/lean spindel.inv.marks
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.marks."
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
            [spindel.progress.l5 :refer :all]))

;; ===========================================================================
;; Part A. The predicate and its transfer lemmas
;; ===========================================================================

;; strong waiting: not idle, and its result is stale (done-epoch < epoch) or a debtor is dirty
(a/defn waiting-strongly [c :- CompRow] Bool
  (Bool.and (Bool.not (:idle c)) (Bool.or (Nat.blt (:done-epoch c) (:epoch c)) (Bool.not (Nat.beq (:pending c) 0)))))
;; every row with id d is waiting
(a/defn hk-wif [d :- Nat, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) d)) (waiting-strongly c)))
;; a pending change keeps the rows with id d waiting: idle, or done-epoch < epoch
(a/defn hk-strong [c :- CompRow] Bool (Bool.or (:idle c) (Nat.blt (:done-epoch c) (:epoch c))))
(a/defn hk-sif [d :- Nat, c :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id c) d)) (hk-strong c)))
(a/defn hk-safe [hxm :- (List Nat), cs :- (List CompRow), d :- Nat] Bool (Bool.or (reach-mem d hxm) (tbl-all (hk-sif d) cs)))
(a/defn hk-e [hxm :- (List Nat), cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (:marked e))
    (Bool.and (Nat.beq (:kind e) ek-dep)
      (Bool.and (tbl-has comp-id (:debtor e) cs)
        (Bool.or (reach-mem (:debtor e) hxm) (tbl-all (hk-wif (:debtor e)) cs))))))
(a/defn marks-waiting-rest [hxm :- (List Nat), w :- World] Bool (tbl-all (hk-e hxm (:comps w)) (:edges w)))
(a/defn marks-waiting [hxm :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (marks-waiting-rest hxm w)))

;; the edge with id x, once marked, satisfies the fact
(a/defn hk-mok [hxm :- (List Nat), cs :- (List CompRow), x :- Nat, e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id e) x)) (hk-e hxm cs (edge-set-marked true e))))

;; ---- drop-edges: the dropped marked edges have safe creditors
(a/defn hk-dok [hxm :- (List Nat), cs :- (List CompRow), p :- (=> EdgeRow Bool), e :- EdgeRow] Bool
  (Bool.or (p e) (Bool.or (Bool.not (:marked e)) (hk-safe hxm cs (:creditor e)))))

(a/defn hk-noc [cs :- (List CompRow), y :- Nat] Bool (Bool.not (tbl-has comp-id y cs)))

;; ===========================================================================
;; Part E. T11: the dispatched computation C is strong (done-epoch < epoch) from the needs-run
;; guard and comp-facts's dle; watch bundle done-epoch-below c (rows with id c keep done-epoch < epoch: every comp-facts-cmono
;; edit keeps it) through the predecessor's cancel; the entry edge keeps its debtor (p3's edge-debtor-kept)
;; ===========================================================================

(a/defn done-epoch-below-one [hsc :- Nat, k :- GDK] Bool (Bool.or (Bool.not (Nat.beq (:id k) hsc)) (Nat.blt (:done k) (:epoch k))))
(a/defn done-epoch-below-rest [hsc :- Nat, w :- World] Bool (tbl-all (done-epoch-below-one hsc) (gdkeys (:comps w))))
(a/defn done-epoch-below [hsc :- Nat, w :- World] Bool (Bool.and (well-formed w) (done-epoch-below-rest hsc w)))

;; ===========================================================================
;; Part G. The mark fold (T2, T3): at the end every target id is marked, the edge keys and the
;; computations' idle/epoch/done-epoch are kept, a marked creditor is waiting
;; ===========================================================================

(a/defn hk-jm [P :- (=> Nat Bool), r :- EdgeRow] Bool (Bool.or (Bool.not (P (:id r))) (:marked r)))
(a/defn hk-or-id [y :- Nat, P :- (=> Nat Bool), z :- Nat] Bool (Bool.or (Nat.beq z y) (P z)))
(a/defn hk-in [ts :- (List Nat), P :- (=> Nat Bool), z :- Nat] Bool (Bool.or (reach-mem z ts) (P z)))
(a/defn hk-none [z :- Nat] Bool false)

;; ---- dep creditors and mark targets as rows
(a/defn hk-dcr [d :- Nat, m :- Nat, r :- EdgeRow] Bool
  (Bool.and (Nat.beq (:kind r) ek-dep) (Bool.and (Nat.beq (:creditor r) d) (Nat.beq (:debtor r) m))))
(a/defn hk-tq [S :- (List Nat), y :- Nat, r :- EdgeRow] Bool
  (Bool.and (Nat.beq (:id r) y) (Bool.and (Nat.beq (:kind r) ek-dep) (reach-mem (:debtor r) S))))
(a/defn hk-memof [xs :- (List Nat), y :- Nat] Bool (reach-mem y xs))

;; ---- the exemption fold: the targets' debtors are exempt while they are marked
(a/defn hk-tg [hxm :- (List Nat), T :- (List Nat), cs :- (List CompRow), r :- EdgeRow] Bool
  (Bool.or (Bool.not (reach-mem (:id r) T)) (hk-e hxm cs (edge-set-marked true r))))

;; ---- a creditor whose in-edge is a target is waiting after the fold
(a/defn hk-ck [d :- Nat, T :- (List Nat), r :- EdgeRow] Bool (Bool.and (Nat.beq (:creditor r) d) (reach-mem (:id r) T)))

;; ---- T3 replace: the replaced computation is strong, the cone's creditors have a marked in-edge
(a/defn hk-rc [c :- Nat, r :- CompRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id r) c)) (Bool.and (Bool.not (:idle r)) (Nat.blt (:done-epoch r) (:epoch r)))))
;; a computation in the cone is a dep creditor: of an edge on C or on a cone member
(a/defn hk-dcm [es :- (List EdgeRow), d :- Nat, m :- Nat] Bool (tbl-any (hk-dcr d m) es))

(a/defn hk-dS [S :- (List Nat), r :- EdgeRow] Bool (Bool.and (Nat.beq (:kind r) ek-dep) (reach-mem (:debtor r) S)))
