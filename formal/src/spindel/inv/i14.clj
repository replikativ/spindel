(ns ^:ansatz/lean spindel.inv.i14
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i14."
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
            [spindel.progress.react :refer :all]
            [spindel.inv.validation-root :refer :all]
            [spindel.inv.tomb :refer :all]))

;; ===========================================================================
;; Part A. Domination: list edits that only wake rows or drop rows
;; ===========================================================================

;; a row k is dominated by c: same id and rank; if k is idle, c is idle with the same validity
(a/structure C14 [] (id Nat) (idle Bool) (rank Nat) (val (List Valid)))
(a/defn ck14 [c :- CompRow] C14 (C14.mk (:id c) (:idle c) (:rank c) (:validity c)))
(a/defn dom14 [k :- CompRow, c :- CompRow] Prop
  (And (= (:id k) (:id c))
       (And (= (:rank k) (:rank c))
            (=> (= (:idle k) true) (And (= (:idle c) true) (= (:validity k) (:validity c)))))))

;; P is closed under domination
(a/defn dcl14 [P :- (=> CompRow Bool)] Prop
  (forall [k :- CompRow, c :- CompRow] (=> (dom14 k c) (= (P c) true) (= (P k) true))))
;; cs2 keeps every dominated-closed fact of cs
(a/defn cpres [cs :- (List CompRow), cs2 :- (List CompRow)] Prop
  (forall [P :- (=> CompRow Bool)] (=> (dcl14 P) (= (tbl-all P cs) true) (= (tbl-all P cs2) true))))

;; ---- edges: same (kind, creditor, debtor)
(a/structure E14 [] (kind Nat) (cred Nat) (deb Nat))
(a/defn ek14 [e :- EdgeRow] E14 (E14.mk (:kind e) (:creditor e) (:debtor e)))
(a/defn ecl14 [P :- (=> EdgeRow Bool)] Prop
  (forall [k :- EdgeRow, e :- EdgeRow] (=> (= (ek14 k) (ek14 e)) (= (P e) true) (= (P k) true))))
(a/defn epres [es :- (List EdgeRow), es2 :- (List EdgeRow)] Prop
  (forall [P :- (=> EdgeRow Bool)] (=> (ecl14 P) (= (tbl-all P es) true) (= (tbl-all P es2) true))))

;; ===========================================================================
;; Part B. The invariant
;; ===========================================================================

;; u below v
(a/defn prec14 [v :- Valid, u :- Valid] Bool
  (Bool.or (Nat.blt (:stamp v) (:stamp u)) (Bool.and (Nat.beq (:stamp u) (:stamp v)) (Nat.blt (:crank u) (:crank v)))))
;; entry v's obligation towards the computation row k (when k has v's debtor id)
(a/defn deb14 [n :- Nat, v :- Valid, k :- CompRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) (:debtor v)))
           (Bool.and (Bool.or (Nat.blt (:stamp v) n) (Nat.blt (:rank k) (:crank v)))
                     (Bool.or (Bool.not (:idle k)) (tbl-all (prec14 v) (:validity k))))))
(a/defn ent14 [cs :- (List CompRow), n :- Nat, v :- Valid] Bool
  (Bool.and (Nat.ble (:stamp v) n) (tbl-all (deb14 n v) cs)))
(a/defn ivc14 [cs :- (List CompRow), n :- Nat, k :- CompRow] Bool
  (Bool.or (Bool.not (:idle k)) (tbl-all (ent14 cs n) (:validity k))))
(a/defn i14-idle-entries-ok [cs :- (List CompRow), n :- Nat] Bool (tbl-all (ivc14 cs n) cs))

;; a dep edge on an idle computation has its debtor in xq (raw: the reactivation queue)
(a/defn i14-idle-dep-queued [xq :- (List Nat), cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep)) (Bool.or (reach-mem (:debtor e) xq) (awake cs (:debtor e)))))
;; every entry of an idle computation is below the allocator (strict window)
(a/defn stamp-lt [n :- Nat, v :- Valid] Bool (Nat.blt (:stamp v) n))
(a/defn i14-stamps-below [n :- Nat, k :- CompRow] Bool (Bool.or (Bool.not (:idle k)) (tbl-all (stamp-lt n) (:validity k))))

;; Rule R: dep edges on idle computations only within a pass (debtor in xd, creditor in xr)
(a/defn dnb14 [xd :- (List Nat), xr :- (List Nat), cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep))
           (Bool.and (Bool.or (reach-mem (:debtor e) xd) (awake cs (:debtor e)))
                     (Bool.or (Bool.not (reach-mem (:debtor e) xd)) (reach-mem (:creditor e) xr)))))
(a/defn rgt14 [y :- Nat, r :- Nat, k :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id k) y)) (Nat.blt r (:rank k))))
(a/defn dnu14 [n :- Nat, cs :- (List CompRow), y :- Nat, u :- Valid] Bool
  (Bool.and (Nat.beq (:stamp u) n) (tbl-all (rgt14 y (:crank u)) cs)))
(a/defn dnk14 [n :- Nat, cs :- (List CompRow), y :- Nat, d :- Nat, k :- CompRow] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:id k) d) (:idle k))) (tbl-all (dnu14 n cs y) (:validity k))))
(a/defn dne14 [xd :- (List Nat), n :- Nat, cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:kind e) ek-dep) (reach-mem (:debtor e) xd)))
           (tbl-all (dnk14 n cs (:creditor e) (:debtor e)) cs)))

;; ===========================================================================
;; Part C. The two bundles: i14-validity-raw (raw part) and i14-validity-rule-r (Rule R)
;; ===========================================================================

;; i14-validity-raw xq xw xs: i14-idle-entries-ok; a dep edge on an idle computation has its debtor in xq; the computations in
;; xw are awake; when xs, every entry of an idle computation is below the allocator
(a/defn i14-validity-raw-keys-ok [xq :- (List Nat), xw :- (List Nat), xs :- Bool, cs :- (List CompRow), es :- (List EdgeRow), n :- Nat] Bool
  (Bool.and (i14-idle-entries-ok cs n)
  (Bool.and (tbl-all (i14-idle-dep-queued xq cs) es)
  (Bool.and (tbl-all (awake cs) xw) (Bool.or (Bool.not xs) (tbl-all (i14-stamps-below n) cs))))))
(a/defn i14-validity-raw-rest [xq :- (List Nat), xw :- (List Nat), xs :- Bool, w :- World] Bool (i14-validity-raw-keys-ok xq xw xs (:comps w) (:edges w) (:next-id w)))
(a/defn i14-validity-raw [xq :- (List Nat), xw :- (List Nat), xs :- Bool, w :- World] Bool (Bool.and (well-formed w) (i14-validity-raw-rest xq xw xs w)))

;; i14-validity-rule-r xd xr: i14-idle-entries-ok; a dep edge on an idle computation has its debtor in xd; a dep edge on a debtor
;; in xd has its creditor in xr and the debtor's entries (if idle) carry the allocator and a crank
;; below the creditor's rank; a dep edge's creditor is awake
(a/defn i14-validity-rule-r-keys-ok [xd :- (List Nat), xr :- (List Nat), cs :- (List CompRow), es :- (List EdgeRow), n :- Nat] Bool
  (Bool.and (i14-idle-entries-ok cs n)
  (Bool.and (tbl-all (dnb14 xd xr cs) es)
  (Bool.and (tbl-all (dne14 xd n cs) es) (tbl-all (dep-active cs) es)))))
(a/defn i14-validity-rule-r-rest [xd :- (List Nat), xr :- (List Nat), w :- World] Bool (i14-validity-rule-r-keys-ok xd xr (:comps w) (:edges w) (:next-id w)))
(a/defn i14-validity-rule-r [xd :- (List Nat), xr :- (List Nat), w :- World] Bool (Bool.and (well-formed w) (i14-validity-rule-r-rest xd xr w)))

;; ===========================================================================
;; Part D. The primitive edits: w2 dominated by w with the same allocator (wdom)
;; ===========================================================================

(a/defn wdom [w :- World, w2 :- World] Prop
  (And (cpres (:comps w) (:comps w2)) (And (epres (:edges w) (:edges w2)) (= (:next-id w2) (:next-id w)))))

;; ===========================================================================
;; Part F. Rank changes in the strict window (the I12 raise of T6 and reactivation)
;; ===========================================================================

(a/defn domr14 [k :- CompRow, c :- CompRow] Prop
  (And (= (:id k) (:id c)) (=> (= (:idle k) true) (And (= (:idle c) true) (= (:validity k) (:validity c))))))
(a/defn dclr14 [P :- (=> CompRow Bool)] Prop
  (forall [k :- CompRow, c :- CompRow] (=> (domr14 k c) (= (P c) true) (= (P k) true))))
(a/defn cpresr [cs :- (List CompRow), cs2 :- (List CompRow)] Prop
  (forall [P :- (=> CompRow Bool)] (=> (dclr14 P) (= (tbl-all P cs) true) (= (tbl-all P cs2) true))))

;; the strict invariant: every entry below the allocator, no rank condition
(a/defn debs14 [v :- Valid, k :- CompRow] Bool
  (Bool.or (Bool.not (Nat.beq (:id k) (:debtor v))) (Bool.or (Bool.not (:idle k)) (tbl-all (prec14 v) (:validity k)))))
(a/defn ents14 [cs :- (List CompRow), n :- Nat, v :- Valid] Bool (Bool.and (Nat.blt (:stamp v) n) (tbl-all (debs14 v) cs)))
(a/defn ivcs14 [cs :- (List CompRow), n :- Nat, k :- CompRow] Bool (Bool.or (Bool.not (:idle k)) (tbl-all (ents14 cs n) (:validity k))))
(a/defn ivs14 [cs :- (List CompRow), n :- Nat] Bool (tbl-all (ivcs14 cs n) cs))
(a/defn not-idle14 [c :- CompRow] Bool (Bool.not (:idle c)))
(a/defn deb-in [q :- (List Nat), v :- Valid] Bool (reach-mem (:debtor v) q))

;; Carry every watch through the edit. A temporary watch on d gives an
;; awake witness in the resulting world as well.
(a/defn keeps-watches [q :- (List Nat), w :- World, z :- World] Prop
  (forall [ws :- (List Nat)]
    (=> (= (i14-validity-raw q ws true w) true) (= (i14-validity-raw q ws true z) true))))

(a/defn entry-awake [w :- World, v :- Valid] Bool (awake (:comps w) (:debtor v)))

(a/defn rm-in [xs :- (List Nat), y :- Nat] Bool (reach-mem y xs))

;; ---- the demotion of x: comp-make-idle with entries at the pass's allocator and x's rank
(a/defn xr14 [x :- Nat, rx :- Nat, k :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id k) x)) (Nat.beq (:rank k) rx)))
(a/defn rlt14 [d :- Nat, r :- Nat, q :- CompRow] Bool (Bool.or (Bool.not (Nat.beq (:id q) d)) (Nat.blt (:rank q) r)))
(a/defn ulow14 [n :- Nat, r :- Nat, u :- Valid] Bool (Bool.and (Nat.beq (:stamp u) n) (Nat.blt (:crank u) r)))
(a/defn vdn14 [n :- Nat, d :- Nat, r :- Nat, q :- CompRow] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:id q) d) (:idle q))) (tbl-all (ulow14 n r) (:validity q))))
(a/defn vent14 [n :- Nat, rx :- Nat, cs :- (List CompRow), v :- Valid] Bool
  (Bool.and (Nat.beq (:stamp v) n) (Bool.and (Nat.beq (:crank v) rx)
    (Bool.and (tbl-all (rlt14 (:debtor v) rx) cs) (tbl-all (vdn14 n (:debtor v) rx) cs)))))
(a/defn ncd14 [x :- Nat, e :- EdgeRow] Bool (Bool.or (Bool.not (Nat.beq (:kind e) ek-dep)) (Bool.not (Nat.beq (:creditor e) x))))
(a/defn inx14 [x :- Nat, rx :- Nat, cs :- (List CompRow), e :- EdgeRow] Bool
  (Bool.or (Bool.not (Bool.and (Nat.beq (:kind e) ek-dep) (Nat.beq (:debtor e) x))) (tbl-all (rgt14 (:creditor e) rx) cs)))
(a/defn tri14 [n :- Nat, d :- Nat, rx :- Nat, x :- Nat, q :- CompRow] Bool
  (Bool.and (rlt14 d rx q) (Bool.and (vdn14 n d rx q) (xr14 x rx q))))
(a/defn rk-is [r :- Nat, k :- CompRow] Bool (Nat.beq (:rank k) r))
(a/defn rlt-q [r :- Nat, k :- CompRow] Bool (Nat.blt (:rank k) r))
(a/defn rgt-q [r :- Nat, k :- CompRow] Bool (Nat.blt r (:rank k)))
(a/defn false-q [k :- CompRow] Bool false)

;; the step invariant
(a/defn i14-ordered [w :- World] Bool (i14-validity-raw (List.nil Nat) (List.nil Nat) false w))

;; the combined bundle: chain-to-i14-ordered = chain-to-comp-facts && i14-ordered (no honest hypothesis)
(a/defn chain-to-i14-ordered [w :- World] Bool (Bool.and (chain-to-comp-facts w) (i14-ordered w)))

;; ---- I14: the validity graph over idle computations has no cycle
(a/defn idle-row [w :- World, d :- Nat] Bool (match (comp-find w d) none false (some c) (:idle c)))
(a/defn vrow [w :- World, d :- Nat] (List Valid) (match (comp-find w d) none (List.nil Valid) (some c) (:validity c)))
;; the validity graph: an idle computation's successors are its idle computation debtors
(a/defn vsucc14 [w :- World, x :- Nat] (List Nat)
  (match (comp-find w x)
    none (List.nil Nat)
    (some c) (if (:idle c) (tbl-filter (idle-row w) (valid-debtors (:validity c))) (List.nil Nat))))
(a/defn above-all [us :- (List Valid), v :- Valid] Bool (tbl-all (prec14 v) us))

(a/defn sopen-q [s :- ScopeRow] Bool (:open s))

;; the open run-scope fact (obligation P10' = (a) of the plan) and its consequence cur-open-ok
(a/defn rso [w :- World, r :- RunRow] Bool
  (Bool.or (Bool.not (Bool.and (run-alive r) (Nat.beq (:mode r) mode-normal)))
           (Bool.or (in-comp w r) (scope-open-at w (:scope r)))))
