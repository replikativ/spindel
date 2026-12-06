(ns ^:ansatz/lean spindel.proof.owned
  "The theorems about spindel.owned, whose definitions stay in spindel.owned
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.owned :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.reach :refer :all]
            [spindel.proof.reach :refer :all]
            [spindel.edits :refer :all]
            [spindel.proof.edits :refer :all]
            [spindel.retain :refer :all]
            [spindel.proof.retain :refer :all]
            [spindel.rule :refer :all]
            [spindel.proof.rule :refer :all]
            [spindel.step :refer :all]
            [spindel.proof.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.proof.engine :refer :all]))

(a/theorem no-markers-nil [w :- World] (=> (= (no-markers w) true) (= (forks-nil (:forks w)) true)) (intro h) (exact h))
(a/theorem nil-no-markers [w :- World] (=> (= (forks-nil (:forks w)) true) (= (no-markers w) true)) (intro h) (exact h))

;; a refused internal item leaves the world as it is
(a/theorem internal-refused [w :- World, it :- Item]
  (=> (= (host-item it) false) (= (:accepted (transition w it)) false) (= (:world (world-step w it)) w))
  (intros hh ha)
  (have r (= (:accepted (raw w it)) false))
  (simp only [raw then-cancel-losers host-guarded-transition host-item-refused hh Bool.false_and Bool.and_false ha])
  (rw [(step-refuse w it r)]))

;; a world without markers is left as it is by owned-done and the drain; a released one by own
(a/theorem owned-done-none [w :- World, s :- Nat, c :- Nat] (=> (= (forks-nil (:forks w)) true) (= (owned-done-world w s c) w))
  (intro h)
  (have hf (= (:forks w) (List.nil ForkRow)))
  (cases e (:forks w)) (case [nil] (rfl)) (case [cons a t] (rw [e] at h) (simp [forks-nil] at h))
  (simp only [owned-done-world])
  (apply (internal-refused w (Item.owned-done s c) (rfl)))
  (simp only [transition t-owned-done hf tbl-any refuse]))
(a/theorem drain-none [w :- World, ids :- (List Nat)] (=> (= (forks-nil (:forks w)) true) (= (drain-world w ids) w))
  (intro h)
  (have hf (= (:forks w) (List.nil ForkRow)))
  (cases e (:forks w)) (case [nil] (rfl)) (case [cons a t] (rw [e] at h) (simp [forks-nil] at h))
  (simp only [drain-world])
  (apply (internal-refused w (Item.drain ids) (rfl)))
  (simp only [transition t-drain hf tbl-any refuse]))
(a/theorem own-released [w :- World, s :- Nat, m :- Nat] (=> (= (:released w) true) (= (own-world w s m) w))
  (intro h)
  (simp only [own-world])
  (apply (internal-refused w (Item.own s m) (rfl)))
  (simp only [transition t-own own-ok h Bool.not_true Bool.false_and refuse]))
