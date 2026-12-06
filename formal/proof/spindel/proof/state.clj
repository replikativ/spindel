(ns ^:ansatz/lean spindel.proof.state
  "The theorems about spindel.state, whose definitions stay in spindel.state
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.cleanup :refer :all]
            [spindel.proof.cleanup :refer :all]))

(a/theorem tbl-count-cons [A :- Type, p :- (=> A Bool), h :- A, t :- (List A)]
  (= (tbl-count p (List.cons A h t)) (+ (tbl-count p t) (b2n (p h))))
  (cases hp (p h))
  (all_goals (simp [tbl-count b2n hp])))

(a/theorem tbl-has-upd [A :- Type, idf :- (=> A Nat), x :- Nat, y :- Nat, f :- (=> A A),
                        hf :- (forall [r :- A] (= (idf (f r)) (idf r))), xs :- (List A)]
  (= (tbl-has idf y (tbl-upd idf x f xs)) (tbl-has idf y xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-has tbl-upd])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp [tbl-has tbl-upd hx hf ih])))

(a/theorem tbl-upd-absent [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), xs :- (List A)]
  (=> (= (tbl-has idf x xs) false) (= (tbl-upd idf x f xs) xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-upd])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp_all [tbl-has tbl-upd])))

(a/theorem nat-mem-ids [A :- Type, idf :- (=> A Nat), x :- Nat, xs :- (List A)]
  (= (nat-mem x (tbl-ids idf xs)) (tbl-has idf x xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [nat-mem tbl-ids tbl-has])
  (simp [nat-mem tbl-ids tbl-has ih]))

(a/theorem tbl-find-id [A :- Type, idf :- (=> A Nat), x :- Nat, e :- A, xs :- (List A)]
  (=> (= (tbl-find idf x xs) (Option.some A e)) (= (idf e) x))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hf) (simp [tbl-find] at hf)
  (intro hf)
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp_all [tbl-find])))

(a/theorem tbl-count-upd [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), p :- (=> A Bool),
                          e :- A, xs :- (List A)]
  (=> (= (tbl-find idf x xs) (Option.some A e))
      (= (nat-nodup (tbl-ids idf xs)) true)
      (= (+ (tbl-count p (tbl-upd idf x f xs)) (b2n (p e)))
         (+ (tbl-count p xs) (b2n (p (f e))))))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hf) (simp [tbl-find] at hf)
  (intros hf hn)
  (cases hx (Nat.beq (idf h) x))
  (simp only [tbl-find hx] at hf)
  (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
  (simp only [tbl-upd hx tbl-count-cons])
  (have ih2 (= (+ (tbl-count p (tbl-upd idf x f t)) (b2n (p e))) (+ (tbl-count p t) (b2n (p (f e))))))
  (exact (ih hf (And.right hn)))
  (omega)
  (simp only [tbl-find hx Option.some.injEq] at hf)
  (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
  (have hxe (= (idf h) x)) (exact (Nat.eq_of_beq_eq_true hx))
  (have hab (= (tbl-has idf x t) false))
  (rw [← hxe]) (rw [← nat-mem-ids]) (simp_all)
  (simp only [tbl-upd hx tbl-count-cons (tbl-upd-absent A idf x f t hab)])
  (rw [hf])
  (omega))

(a/theorem tbl-del-absent [A :- Type, idf :- (=> A Nat), x :- Nat, xs :- (List A)]
  (=> (= (tbl-has idf x xs) false) (= (tbl-del idf x xs) xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-del])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp_all [tbl-has tbl-del])))

(a/theorem tbl-count-del [A :- Type, idf :- (=> A Nat), x :- Nat, p :- (=> A Bool),
                          e :- A, xs :- (List A)]
  (=> (= (tbl-find idf x xs) (Option.some A e))
      (= (nat-nodup (tbl-ids idf xs)) true)
      (= (+ (tbl-count p (tbl-del idf x xs)) (b2n (p e))) (tbl-count p xs)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hf) (simp [tbl-find] at hf)
  (intros hf hn)
  (cases hx (Nat.beq (idf h) x))
  (simp only [tbl-find hx] at hf)
  (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
  (simp only [tbl-del hx tbl-count-cons])
  (have ih2 (= (+ (tbl-count p (tbl-del idf x t)) (b2n (p e))) (tbl-count p t)))
  (exact (ih hf (And.right hn)))
  (omega)
  (simp only [tbl-find hx Option.some.injEq] at hf)
  (simp only [tbl-ids nat-nodup Bool.and_eq_true] at hn)
  (have hxe (= (idf h) x)) (exact (Nat.eq_of_beq_eq_true hx))
  (have hab (= (tbl-has idf x t) false))
  (rw [← hxe]) (rw [← nat-mem-ids]) (simp_all)
  (simp only [tbl-del hx tbl-count-cons (tbl-del-absent A idf x t hab)])
  (rw [hf]))

(a/theorem tbl-all-upd [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A),
                        P :- (=> A Bool), Q :- (=> A Bool),
                        hin :- (forall [r :- A] (=> (= (P r) true) (= (Nat.beq (idf r) x) true) (= (Q (f r)) true))),
                        hout :- (forall [r :- A] (=> (= (P r) true) (= (Nat.beq (idf r) x) false) (= (Q r) true))),
                        xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all Q (tbl-upd idf x f xs)) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-all tbl-upd])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp only [tbl-upd hx tbl-all Bool.and_eq_true]))
  (exact (And.intro (hout h (And.left hp) hx) (ih (And.right hp))))
  (exact (And.intro (hin h (And.left hp) hx) (ih (And.right hp)))))

(a/theorem tbl-all-del [A :- Type, idf :- (=> A Nat), x :- Nat,
                        P :- (=> A Bool), Q :- (=> A Bool),
                        hout :- (forall [r :- A] (=> (= (P r) true) (= (Nat.beq (idf r) x) false) (= (Q r) true))),
                        xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all Q (tbl-del idf x xs)) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-all tbl-del])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp only [tbl-del hx tbl-all Bool.and_eq_true]))
  (exact (And.intro (hout h (And.left hp) hx) (ih (And.right hp))))
  (exact (ih (And.right hp))))

(a/theorem tbl-all-mono [A :- Type, P :- (=> A Bool), Q :- (=> A Bool),
                         hpq :- (forall [r :- A] (=> (= (P r) true) (= (Q r) true))), xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all Q xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-all])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (simp only [tbl-all Bool.and_eq_true])
  (exact (And.intro (hpq h (And.left hp)) (ih (And.right hp)))))

(a/theorem tbl-all-mono2 [A :- Type, P :- (=> A Bool), Q :- (=> A Bool), R :- (=> A Bool),
                          hpq :- (forall [r :- A] (=> (= (P r) true) (= (Q r) true) (= (R r) true))),
                          xs :- (List A)]
  (=> (= (tbl-all P xs) true) (= (tbl-all Q xs) true) (= (tbl-all R xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-all])
  (intros hp hq)
  (simp only [tbl-all Bool.and_eq_true] at hp)
  (simp only [tbl-all Bool.and_eq_true] at hq)
  (simp only [tbl-all Bool.and_eq_true])
  (exact (And.intro (hpq h (And.left hp) (And.left hq)) (ih (And.right hp) (And.right hq)))))

(a/theorem tbl-has-del-ne [A :- Type, idf :- (=> A Nat), x :- Nat, y :- Nat, xs :- (List A)]
  (=> (= (Nat.beq x y) false) (= (tbl-has idf y (tbl-del idf x xs)) (tbl-has idf y xs)))
  (intro hne)
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-has tbl-del])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp only [tbl-del hx tbl-has]))
  (simp [ih])
  (have hxe (= (idf h) x)) (exact (Nat.eq_of_beq_eq_true hx))
  (rw [hxe]) (simp [hne ih]))

;; ---------------------------------------------------------------------------
;; Nat-list lemmas: membership, duplicate-freedom, id ranges

(a/theorem beq-comm [a :- Nat, b :- Nat] (= (Nat.beq a b) (Nat.beq b a))
  (cases hab (Nat.beq a b))
  (all_goals (cases hba (Nat.beq b a)))
  (all_goals (try (rfl)))
  (have e (= b a)) (exact (Nat.eq_of_beq_eq_true hba)) (subst e) (simp_all)
  (have e (= a b)) (exact (Nat.eq_of_beq_eq_true hab)) (subst e) (simp_all))

(a/theorem beq-false-of-ne [a :- Nat, b :- Nat] (=> (Not (= a b)) (= (Nat.beq a b) false))
  (intro hne)
  (cases hab (Nat.beq a b))
  (rfl)
  (exact (absurd (Nat.eq_of_beq_eq_true hab) hne)))

(a/theorem nat-mem-app [x :- Nat, xs :- (List Nat), ys :- (List Nat)]
  (= (nat-mem x (nat-app xs ys)) (Bool.or (nat-mem x xs) (nat-mem x ys)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [nat-mem nat-app])
  (cases hx (Nat.beq h x))
  (all_goals (simp [nat-mem nat-app hx ih])))

(a/theorem nat-app-assoc [xs :- (List Nat), ys :- (List Nat), zs :- (List Nat)]
  (= (nat-app (nat-app xs ys) zs) (nat-app xs (nat-app ys zs)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [nat-app])
  (simp [nat-app ih]))

(a/theorem nat-nodup-mid [x :- Nat, xs :- (List Nat), ys :- (List Nat)]
  (=> (= (nat-nodup (nat-app xs ys)) true)
      (= (nat-mem x (nat-app xs ys)) false)
      (= (nat-nodup (nat-app xs (List.cons Nat x ys))) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros hn hm)
  (simp only [nat-app] at hn hm)
  (simp only [nat-app nat-nodup hn hm Bool.not_false Bool.true_and])
  (intros hn hm)
  (simp only [nat-app nat-nodup Bool.and_eq_true] at hn)
  (simp only [nat-app nat-mem] at hm)
  (cases hhx (Nat.beq h x))
  (simp only [hhx] at hm)
  (have hm2 (= (nat-mem x (nat-app t ys)) false)) (exact hm)
  (simp only [nat-app nat-nodup Bool.and_eq_true])
  (apply And.intro)
  (simp only [nat-mem-app nat-mem (beq-comm x h) hhx])
  (simp only [nat-mem-app] at hn)
  (exact (And.left hn))
  (exact (ih (And.right hn) hm2))
  (simp [hhx] at hm))

(a/theorem tbl-all-nat-app [p :- (=> Nat Bool), xs :- (List Nat), ys :- (List Nat)]
  (= (tbl-all p (nat-app xs ys)) (Bool.and (tbl-all p xs) (tbl-all p ys)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-all nat-app])
  (simp [tbl-all nat-app ih Bool.and_assoc]))

(a/theorem range-not-mem [n :- Nat, xs :- (List Nat)]
  (=> (= (tbl-all (id-in-range n) xs) true) (= (nat-mem n xs) false))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [nat-mem])
  (intro hp)
  (simp only [tbl-all Bool.and_eq_true id-in-range Nat.blt_eq] at hp)
  (have hne (= (Nat.beq h n) false))
  (apply beq-false-of-ne) (omega)
  (simp only [nat-mem hne])
  (exact (ih (And.right hp))))


;; ---------------------------------------------------------------------------
;; More table lemmas: frames for id-preserving updates, congruence, list splits

(a/theorem tbl-count-upd-same [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A), p :- (=> A Bool),
                               hf :- (forall [r :- A] (= (p (f r)) (p r))), xs :- (List A)]
  (= (tbl-count p (tbl-upd idf x f xs)) (tbl-count p xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-count tbl-upd])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp only [tbl-upd hx tbl-count-cons hf ih])))

(a/theorem tbl-all-congr [A :- Type, P :- (=> A Bool), Q :- (=> A Bool),
                          h :- (forall [r :- A] (= (P r) (Q r))), xs :- (List A)]
  (= (tbl-all P xs) (tbl-all Q xs))
  (induction xs)
  (case' [cons hd t ih])
  (case' [nil])
  (simp [tbl-all])
  (simp only [tbl-all h ih]))

(a/theorem tbl-ids-upd [A :- Type, idf :- (=> A Nat), x :- Nat, f :- (=> A A),
                        hf :- (forall [r :- A] (= (idf (f r)) (idf r))), xs :- (List A)]
  (= (tbl-ids idf (tbl-upd idf x f xs)) (tbl-ids idf xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-ids tbl-upd])
  (cases hx (Nat.beq (idf h) x))
  (all_goals (simp only [tbl-upd hx tbl-ids hf ih])))

(a/theorem nat-nodup-app-right [xs :- (List Nat), ys :- (List Nat)]
  (=> (= (nat-nodup (nat-app xs ys)) true) (= (nat-nodup ys) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hn) (simp only [nat-app] at hn) (exact hn)
  (intro hn)
  (simp only [nat-app nat-nodup Bool.and_eq_true] at hn)
  (exact (ih (And.right hn))))

;; Inserting a fresh id n (above every id, n >= 1) into any position of the id list keeps
;; it duplicate-free and in range once the allocator moves to n + 1.
(a/theorem ids-fresh-insert [n :- Nat, xs :- (List Nat), ys :- (List Nat)]
  (=> (= (nat-nodup (nat-app xs ys)) true)
      (= (Nat.blt 0 n) true)
      (= (tbl-all (id-in-range n) (nat-app xs ys)) true)
      (And (= (nat-nodup (nat-app xs (List.cons Nat n ys))) true)
           (= (tbl-all (id-in-range (+ n 1)) (nat-app xs (List.cons Nat n ys))) true)))
  (intros hn h0 hr)
  (have hm (= (nat-mem n (nat-app xs ys)) false))
  (exact (range-not-mem n (nat-app xs ys) hr))
  (have hmono (forall [i :- Nat] (=> (= (id-in-range n i) true) (= (id-in-range (+ n 1) i) true))))
  (intros i hi)
  (simp only [id-in-range Bool.and_eq_true Nat.blt_eq] at hi)
  (simp only [id-in-range Bool.and_eq_true Nat.blt_eq])
  (omega)
  (have hr2 (= (tbl-all (id-in-range (+ n 1)) (nat-app xs ys)) true))
  (exact (tbl-all-mono Nat (id-in-range n) (id-in-range (+ n 1)) hmono (nat-app xs ys) hr))
  (apply And.intro)
  (exact (nat-nodup-mid n xs ys hn hm))
  (simp only [tbl-all-nat-app Bool.and_eq_true] at hr2)
  (simp only [Nat.blt_eq] at h0)
  (simp only [tbl-all-nat-app tbl-all Bool.and_eq_true id-in-range Nat.blt_eq])
  (exact (And.intro (And.left hr2) (And.intro (And.intro h0 (Nat.lt_succ_self n)) (And.right hr2)))))

(a/theorem bnot-true [b :- Bool] (=> (= (Bool.not b) true) (= b false))
  (cases b) (all_goals (simp)))

(a/theorem nat-nodup-app-left [xs :- (List Nat), ys :- (List Nat)]
  (=> (= (nat-nodup (nat-app xs ys)) true) (= (nat-nodup xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hn) (simp [nat-nodup])
  (intro hn)
  (simp only [nat-app nat-nodup Bool.and_eq_true] at hn)
  (simp only [nat-nodup Bool.and_eq_true])
  (apply And.intro)
  (have hm (= (nat-mem h (nat-app t ys)) false))
  (exact (bnot-true (nat-mem h (nat-app t ys)) (And.left hn)))
  (simp only [nat-mem-app Bool.or_eq_false_iff] at hm)
  (rw [(And.left hm)])
  (exact (ih (And.right hn))))
