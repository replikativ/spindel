(ns ^:ansatz/lean spindel.proof.inv.i15
  "I15. Evidence belongs to the body that returned a value. Read values and
  versions come from deliveries, before consulting any edge or validity row."
  (:require [ansatz.core :as a]
            [spindel.inv.i15 :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.edits :refer [tbl-filter]]
            [spindel.proof.edits]
            [spindel.inv.i15-witness :refer :all]
            [spindel.proof.inv.i15-witness :refer :all]
            [spindel.step :refer :all]
            [spindel.proof.step :refer :all]
            [spindel.retain :refer [dep-of tbl-scan]]
            [spindel.proof.retain]
            [spindel.rule :refer :all]
            [spindel.proof.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.proof.engine :refer :all]))

(a/theorem i15-empty [] (= (i15 empty-world (List.nil I15Result)) true) (rfl))
(a/theorem i15-react-keeps-result [c :- CompRow]
  (= (:result (comp-react-row c)) (:result c)) (rfl))
(a/theorem i15-demote-keeps-result [c :- CompRow, vs :- (List Valid)]
  (forall [b :- Nat] (= (:result (comp-demote-row b vs c)) (:result c))) (intro b) (rfl))

(a/theorem i15-refusal-keeps-evidence [g :- I15Ghost, w :- World, it :- Item]
  (= (i15-track-step g w it (refuse w)) g) (rfl))

(a/theorem i15-dirty-cache-fails [w :- World, ps :- (List I15Result), c :- CompRow]
  (=> (= (i15-idle-cache c) true) (= (Nat.beq (:done-epoch c) (:epoch c)) false)
      (= (i15-row w ps c) false))
  (intros hcache hepoch)
  (cases hp (tbl-find i15-result-id (:id c) ps))
  (case [none] (simp only [i15-row hcache Bool.or_true hp]))
  (case [some p] (simp only [i15-row hcache Bool.or_true hp i15-result-epoch hepoch Bool.false_and])))


;; The unconstrained row constructor and validator explain the historical
;; regression. Dirty demotion now supplies the sentinel before making the row.
(a/theorem i15-empty-cache-validates [w :- World, c :- CompRow]
  (=> (= (Nat.beq (:done-epoch c) 0) false) (= (:validity c) (List.nil Valid))
      (= (valid-idle w c) true))
  (intros hd hv)
  (simp only [valid-idle hd hv valid-loop valid-fuel Bool.not_false Bool.and_self]))

(a/theorem i15-dirty-demotion-refutes [w :- World, ps :- (List I15Result), c :- CompRow]
  (=> (= (Nat.beq (:tag (:result c)) res-none) false)
      (= (Nat.beq (:done-epoch c) (:epoch c)) false)
      (= (i15-row w ps (comp-demote-row (:base w) (List.nil Valid) c)) false))
  (intros hresult hepoch)
  (apply (i15-dirty-cache-fails w ps (comp-demote-row (:base w) (List.nil Valid) c)))
  (simp only [i15-idle-cache comp-demote-row demote-idle hresult Bool.not_false Bool.true_or
              tbl-all Bool.and_self])
  (exact hepoch))

(a/theorem i15-dirty-demotion-invalid [w :- World, x :- Nat]
  (=> (= (dirty-cache w x) true)
      (= (validity-of w x)
         (List.cons Valid (Valid.mk 0 0 (:next-id w) (comp-rank-of w x) 0) (List.nil Valid))))
  (intro h)
  (simp only [validity-of h]))

(a/theorem i15-invalid-demotion-no-cache [w :- World, x :- Nat, c :- CompRow]
  (=> (= (dirty-cache w x) true)
      (= (i15-idle-cache (comp-demote-row (:base w) (validity-of w x) c)) false))
  (intro h)
  (cases hi (demote-idle (:base w) c))
  (all_goals (simp only [i15-idle-cache comp-demote-row hi (i15-dirty-demotion-invalid w x h)
                         tbl-all Nat.beq_refl Bool.not_true Bool.false_and Bool.and_false])))

;; T6 retains the losing subscription without delivering a read.
(a/theorem i15-unread-edge [w :- World, e :- EdgeRow]
  (=> (= (:has-seen e) false) (= (i15-current-edge w e) true))
  (intro h)
  (simp only [i15-current-edge h Bool.not_false Bool.true_or]))

(a/theorem i15-reawait-undelivered [w :- World, k :- Nat, e :- EdgeRow]
  (= (i15-current-edge w (edge-reawait k e)) true)
  (exact (i15-unread-edge w (edge-reawait k e) (rfl))))

(a/theorem i15-stale-delivered-edge [w :- World, e :- EdgeRow]
  (=> (= (:has-seen e) true) (= (Nat.beq (:seen e) (deb-version w (:debtor e))) false)
      (= (i15-current-edge w e) false))
  (intros hseen hstale)
  (simp only [i15-current-edge hseen hstale Bool.not_true Bool.false_or]))

(a/theorem i15-live-dep-seen [w :- World, ps :- (List I15Result), c :- CompRow, e :- EdgeRow]
  (=> (= (i15 w ps) true) (List.Mem c (:comps w)) (= (comp-live c) true) (= (:idle c) false)
      (List.Mem e (tbl-filter (dep-of (:id c)) (:edges w))) (= (:has-seen e) true)
      (= (:seen e) (deb-version w (:debtor e))))
  (intros hi hc hl ha he hs)
  (have row := (tbl-all-mem CompRow (i15-row w ps) c (:comps w) hi hc))
  (cases hp (tbl-find i15-result-id (:id c) ps))
  (case [none] (simp only [i15-row hl Bool.true_or hp] at row) (cases row))
  (case [some p]
    (simp only [i15-row hl Bool.true_or hp ha i15-read-coherence Bool.and_eq_true] at row)
    (have all := (And.left (And.right (And.right row))))
    (have edge := (tbl-all-mem EdgeRow (i15-current-edge w) e _ all he))
    (simp only [i15-current-edge hs Bool.not_true Bool.false_or Nat.beq_eq] at edge)
    (exact edge)))


;; A final delivery requires no subscription and no post-collection lookup.
;; Recording it preserves correspondence for every world and prior tape.
(a/theorem i15-final-delivery-preserves-mutable-reads [rd :- I15Read, rs :- (List I15Read)]
  (=> (= (:immutable rd) true)
      (= (tbl-filter i15-mutable (List.cons I15Read rd rs)) (tbl-filter i15-mutable rs)))
  (intro h) (simp only [tbl-filter i15-mutable h Bool.not_true]))

(a/theorem i15-final-delivery-coherence [w :- World, c :- CompRow, rd :- I15Read, rs :- (List I15Read)]
  (=> (= (:immutable rd) true)
      (= (i15-read-coherence w c (List.cons I15Read rd rs)) (i15-read-coherence w c rs)))
  (intro h) (simp only [i15-read-coherence (i15-final-delivery-preserves-mutable-reads rd rs h)]))
