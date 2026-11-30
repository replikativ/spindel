(ns ^:ansatz/lean spindel.v2.inv.i15
  "I15. Evidence belongs to the body that returned a value. Read values and
  versions come from deliveries, before consulting any edge or validity row."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]
            [spindel.v2.edits :refer [tbl-filter]]
            [spindel.v2.inv.i15-witness :refer :all]
            [spindel.v2.step :refer :all]
            [spindel.v2.retain :refer [dep-of]]
            [spindel.v2.rule :refer :all]
            [spindel.v2.engine :refer :all]))

(a/defn i15-current-edge [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (:has-seen e)) (Nat.beq (:seen e) (deb-version w (:debtor e)))))

(a/defn i15-delivered-dep [cid :- Nat, e :- EdgeRow] Bool
  (Bool.and (dep-of cid e) (:has-seen e)))

(a/defn i15-current-read [w :- World, r :- I15Read] Bool
  (Bool.and (Nat.beq (:version r) (deb-version w (:debtor r)))
            (Nat.beq (:value r) (deb-value w (:debtor r)))))

(a/defn i15-idle-cache [c :- CompRow] Bool
  (Bool.and (:idle c)
            (Bool.and (Bool.not (Nat.beq (:tag (:result c)) res-none))
                      (tbl-all (fn [v :- Valid] (Bool.not (Nat.beq (:debtor v) 0))) (:validity c)))))

;; RunResult values are opaque representatives of completion equality (§3.4).
;; The witness is from the producer even when T12 retains an older equal object.
(a/defn i15-row [w :- World, ps :- (List I15Result), c :- CompRow] Bool
  (if (Bool.or (comp-live c) (i15-idle-cache c))
    (match (tbl-find i15-result-id (:id c) ps)
      none false
      (some p)
      (Bool.and (i15-result-epoch c p)
          (Bool.and (res-same (:result p) (:result c))
            (if (:idle c) (i15-exact (:validity c) (:reads p))
              (Bool.and (tbl-all (i15-current-edge w) (tbl-filter (dep-of (:id c)) (:edges w)))
                        (Bool.and (tbl-all (i15-current-read w) (:reads p))
                                  (i15-exact (valid-list w (tbl-filter (i15-delivered-dep (:id c)) (:edges w)))
                                             (:reads p))))))))
    true))

(a/defn i15 [w :- World, ps :- (List I15Result)] Bool
  (tbl-all (i15-row w ps) (:comps w)))

(a/theorem i15-empty [] (= (i15 empty-world (List.nil I15Result)) true) (rfl))
(a/theorem i15-react-keeps-result [c :- CompRow]
  (= (:result (comp-react-row c)) (:result c)) (rfl))
(a/theorem i15-demote-keeps-result [c :- CompRow, vs :- (List Valid)]
  (= (:result (comp-demote-row vs c)) (:result c)) (rfl))

(a/defn i15-validated-entry [before :- World, after :- World, v :- Valid] Bool
  (Bool.and (Nat.beq (:version v) (deb-version before (:debtor v)))
    (match (comp-find before (:debtor v))
      none (Bool.or (source-has before (:debtor v)) (task-has before (:debtor v)))
      (some c)
      (Bool.and (Bool.or (:idle c) (comp-live c))
        (Bool.and (Bool.not (run-busy before c))
          (match (comp-find after (:id c)) none false (some d) (comp-live d)))))))

;; Check the entries before they are cleared. An idle computation debtor must
;; itself have become live, so quantifying over all rows checks its entries
;; too, including shared descendants. This does not invoke the validator.
(a/defn i15-reactivated [before :- World, after :- World, c :- CompRow] Bool
  (match (comp-find before (:id c))
    none true
    (some old)
    (if (Bool.and (:idle old) (comp-live c))
      (Bool.and (i15-idle-cache old)
        (Bool.and (Nat.beq (:epoch old) (:done-epoch old))
                  (tbl-all (i15-validated-entry before after) (:validity old))))
      true)))

(a/defn i15-after [before :- World, after :- World, ps :- (List I15Result)] Bool
  (Bool.and (i15 after ps) (tbl-all (i15-reactivated before after) (:comps after))))

;; These events are resolved against the input world (a completing run can
;; disappear in the output). A rejected item never delivers or publishes.
(a/defn i15-track-event [g :- I15Ghost, w :- World, st :- Nat, x :- Nat] I15Ghost
  (match (tok-run w st) none g
         (some r) (match (source-find w x) none g
                         (some s) (i15-record (i15-capture g r (track-edge-id w r x)) r (i15-track-read r s)))))

(a/defn i15-complete-event [g :- I15Ghost, w :- World, st :- Nat, res :- RunResult] I15Ghost
  (match (tok-run w st) none g
         (some r) (match (comp-find w (:of r)) none g
                         (some c) (i15-publish g r c res))))

(a/defn i15-delivered-read [w :- World, r :- RunRow, d :- Nat] I15Read
  (I15Read.mk d (deb-version w d) (:epoch r) (:val (deb-result w d))))

(a/defn i15-dispatch-event [g :- I15Ghost, w :- World, after :- World, cid :- Nat, fresh :- Nat] I15Ghost
  (match (entry-edge w cid) none g
    (some e) (if (body-entry w e) g
               (match (tbl-find i15-capture-id (:id e) (:captures g))
                 none g
                 (some p) (match (run-find after fresh) none g
                            (some r) (i15-resume g r (i15-delivered-read w r (:debtor e)) p))))))

;; Record the payload of deliver-dep. A dep fire with no waiting member
;; invalidates the computation and supplies no value to its body.
(a/defn i15-fire-event [g :- I15Ghost, w :- World, eid :- Nat] I15Ghost
  (match (edge-find w eid)
    none g
    (some e)
    (if (Bool.and (Nat.beq (:phase e) ph-armed) (Nat.beq (:kind e) ek-dep))
      (match (act-with-member eid (:acts w))
        none g
        (some a)
        (if (Bool.and (run-current-of w (:run a) (:creditor e)) (deb-avail w (:debtor e)))
          (match (run-find w (:run a))
            none g
            (some r) (i15-record g r (i15-delivered-read w r (:debtor e))))
          g))
      g)))

;; Use the same sequence of fast fills as await-post. A group's winner may
;; remove its activation before the next ready member is visited.
(a/defn i15-fast-reads [g :- I15Ghost, w :- World, ps :- (List DE), ds :- (List Nat)] I15Ghost
  (match ds nil g
    (cons d t) (i15-fast-reads
                 (if (fast-ready w d) (i15-fire-event g w (pair-edge d ps)) g)
                 (fast-fill ps w d) ps t)))

(a/defn i15-await-reads [g :- I15Ghost, r :- RunRow, a :- Nat, m :- Nat, k :- Nat,
                        acc :- AwAcc, ds :- (List Nat)] I15Ghost
  (i15-fast-reads
    (match ds nil g (cons d t) (if (Nat.beq (await-cont r m k) cont-restart) g
                                  (i15-capture g r (pair-edge d (:pairs acc)))))
    (act-upd (:world acc) a (act-set-members (mk-members (:pairs acc) 0 ds)))
    (:pairs acc) (nat-distinct ds)))

(a/defn i15-await-event [g :- I15Ghost, w :- World, st :- Nat, ds :- (List Nat), m :- Nat,
                        k :- Nat, mine :- (List Nat)] I15Ghost
  (match (tok-run w st) none g
    (some r) (i15-await-reads g r (:next-id w) m k (await-acc w r ds m k mine) ds)))

(a/defn i15-track-step [g :- I15Ghost, w :- World, it :- Item, out :- Outcome] I15Ghost
  (if (:accepted out)
    (match it
      (fire e tag val) (i15-fire-event g w e)
      (await st ds m k fresh mine) (i15-await-event g w st ds m k mine)
      (track st x k fresh) (i15-track-event g w st x)
      (dispatch-comp c fresh) (i15-dispatch-event g w (:world out) c fresh)
      (complete st tag val) (i15-complete-event g w st (RunResult.mk tag val))
      _ g)
    g))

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
      (= (i15-row w ps (comp-demote-row (List.nil Valid) c)) false))
  (intros hresult hepoch)
  (apply (i15-dirty-cache-fails w ps (comp-demote-row (List.nil Valid) c)))
  (simp only [i15-idle-cache comp-demote-row demote-idle hresult Bool.not_false Bool.true_or
              tbl-all Bool.and_self])
  (exact hepoch))

(a/theorem i15-dirty-demotion-invalid [w :- World, x :- Nat]
  (=> (= (dirty-cache w x) true)
      (= (validity-of w x)
         (List.cons Valid (Valid.mk 0 0 (:next-id w) (comp-rank-of w x)) (List.nil Valid))))
  (intro h)
  (simp only [validity-of h]))

(a/theorem i15-invalid-demotion-no-cache [w :- World, x :- Nat, c :- CompRow]
  (=> (= (dirty-cache w x) true)
      (= (i15-idle-cache (comp-demote-row (validity-of w x) c)) false))
  (intro h)
  (cases hi (demote-idle c))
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
    (simp only [i15-row hl Bool.true_or hp ha Bool.and_eq_true] at row)
    (have all := (And.left (And.right (And.right row))))
    (have edge := (tbl-all-mem EdgeRow (i15-current-edge w) e _ all he))
    (simp only [i15-current-edge hs Bool.not_true Bool.false_or Nat.beq_eq] at edge)
    (exact edge)))
