(ns ^:ansatz/lean spindel.proof.inv.members.await-post
  "Compose accepted fast-fill/park support with finalization to actual await-post H3."
  (:require [ansatz.core :as a]
            [spindel.inv.members.await-post :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]
            [spindel.edits :refer :all]
            [spindel.proof.edits :refer :all]
            [spindel.reach :refer :all]
            [spindel.proof.reach :refer :all]
            [spindel.retain :refer :all]
            [spindel.proof.retain :refer :all]
            [spindel.step :refer :all]
            [spindel.proof.step :refer :all]
            [spindel.rule :refer :all]
            [spindel.proof.rule :refer :all]
            [spindel.engine :refer :all]
            [spindel.proof.engine :refer :all]
            [spindel.inv.rank :refer :all]
            [spindel.proof.inv.rank :refer :all]
            [spindel.inv.rank-step :refer :all]
            [spindel.proof.inv.rank-step :refer :all]
            [spindel.progress.casc :refer :all]
            [spindel.proof.progress.casc :refer :all]
            [spindel.inv.acts :refer :all]
            [spindel.proof.inv.acts :refer :all]
            [spindel.inv :refer :all]
            [spindel.proof.inv :refer :all]
            [spindel.proof.pres.part :refer :all]
            [spindel.inv.copier :refer :all]
            [spindel.proof.inv.copier :refer :all]
            [spindel.inv.idle :refer :all]
            [spindel.proof.inv.idle :refer :all]
            [spindel.inv.base :refer :all]
            [spindel.proof.inv.base :refer :all]
            [spindel.inv.comp-facts :refer :all]
            [spindel.proof.inv.comp-facts :refer :all]
            [spindel.inv.i10 :refer :all]
            [spindel.proof.inv.i10 :refer :all]
            [spindel.inv.alive-runs :refer :all]
            [spindel.proof.inv.alive-runs :refer :all]
            [spindel.inv.marks-step :refer :all]
            [spindel.proof.inv.marks-step :refer :all]
            [spindel.inv.marks :refer :all]
            [spindel.proof.inv.marks :refer :all]
            [spindel.inv.members.bundle :refer :all]
            [spindel.proof.inv.members.bundle :refer :all]
            [spindel.inv.members.track-take :refer :all]
            [spindel.proof.inv.members.track-take :refer :all]
            [spindel.inv.members.cascade :refer :all]
            [spindel.proof.inv.members.cascade :refer :all]
            [spindel.inv.members.base :refer :all]
            [spindel.proof.inv.members.base :refer :all]
            [spindel.proof.inv.members.react :refer :all]
            [spindel.proof.inv.members.await-prep :refer :all]
            [spindel.inv.i5 :refer :all]
            [spindel.proof.inv.i5 :refer :all]
            [spindel.inv.i8 :refer :all]
            [spindel.proof.inv.i8 :refer :all]
            [spindel.inv.i1-runs :refer :all]
            [spindel.proof.inv.i1-runs :refer :all]
            [spindel.inv.members.fires :refer :all]
            [spindel.proof.inv.members.fires :refer :all]
            [spindel.inv.members.await-wire :refer :all]
            [spindel.proof.inv.members.await-wire :refer :all]
            [spindel.progress.l5 :refer :all]
            [spindel.proof.progress.l5 :refer :all]
            [spindel.inv.members.await-fill :refer :all]
            [spindel.proof.inv.members.await-fill :refer :all]))

(a/theorem current-members-park-marks-waiting [xm :- (List Nat), w :- World, r :- RunRow,
         ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat),
         st :- Nat, fresh :- Nat]
  (=> (current-members-entry xm w r ds mode st fresh)
      (= (marks-waiting (List.nil Nat)
           (current-members-parked (:next-id w) (:id r) ds
             (await-acc w r ds mode k mine))) true))
  (intro ent)
  (have support := (current-members-prefix-support xm w r ds mode k mine st fresh
                     (nat-distinct ds) (List.nil Nat) ent (current-members-app-nil _)))
  (have hk := (And.left (And.right (And.right (And.right (And.right (And.right support)))))))
  (have installed := (marks-waiting-act-upd (List.nil Nat) (:world (await-acc w r ds mode k mine)) (:next-id w)
                        (act-set-members (mk-members (:pairs (await-acc w r ds mode k mine)) 0 ds))
                        (act-set-members-id _) hk))
  (have filled := (marks-waiting-nat-fold (List.nil Nat) (fast-fill (:pairs (await-acc w r ds mode k mine)))
                     (marks-waiting-fast-fill (List.nil Nat) (:pairs (await-acc w r ds mode k mine)))
                     (nat-distinct ds) (current-members-install (:next-id w) ds (await-acc w r ds mode k mine)) installed))
  (exact (marks-waiting-park-if (List.nil Nat)
           (current-members-fill-prefix (:next-id w) ds (await-acc w r ds mode k mine) (nat-distinct ds))
           (:next-id w) (:id r) filled)))

;; Generalize the current world in the induction; xm and hx stay independent.
(a/theorem current-members-fin-fold-general [xm :- (List Nat), hx :- (List Nat), ds :- (List Nat)]
  (forall [w :- World]
    (=> (= (marks-waiting hx w) true) (= (current-members xm w) true)
        (And (= (marks-waiting hx (nat-fold finalize-if-final w ds)) true)
             (= (current-members xm (nat-fold finalize-if-final w ds)) true))))
  (induction ds)
  (case [nil] (intros w hk h) (simp only [nat-fold]) (exact (And.intro hk h)))
  (case [cons d tail ih]
    (intros w hk h)
    (simp only [nat-fold])
    (exact (ih (finalize-if-final w d) (marks-waiting-finalize-if-final hx w d hk) (current-members-finalize-if-final xm hx w d hk h)))))

(a/theorem current-members-fin-fold [xm :- (List Nat), hx :- (List Nat), w :- World,
         ds :- (List Nat)]
  (=> (= (marks-waiting hx w) true)
      (= (current-members xm w) true)
      (And (= (marks-waiting hx (nat-fold finalize-if-final w ds)) true)
           (= (current-members xm (nat-fold finalize-if-final w ds)) true)))
  (intros hk h)
  (exact (current-members-fin-fold-general xm hx ds w hk h)))

(a/theorem current-members-final-prefix-invariants [xm :- (List Nat), w :- World, r :- RunRow,
         ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat),
         st :- Nat, fresh :- Nat, pre :- (List Nat), tail :- (List Nat)]
  (=> (current-members-entry xm w r ds mode st fresh)
      (= (List.append Nat pre tail) (nat-distinct ds))
      (let [W (current-members-final-prefix (:next-id w) (:id r) ds
                (await-acc w r ds mode k mine) pre)]
        (And (= (marks-waiting (List.nil Nat) W) true)
             (= (current-members xm W) true))))
  (intros ent split)
  (exact (current-members-fin-fold xm (List.nil Nat)
           (current-members-parked (:next-id w) (:id r) ds (await-acc w r ds mode k mine)) pre
           (current-members-park-marks-waiting xm w r ds mode k mine st fresh ent)
           (current-members-park xm w r ds mode k mine st fresh ent))))

(a/theorem current-members-await-post [xm :- (List Nat), w :- World, r :- RunRow,
         ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat),
         st :- Nat, fresh :- Nat]
  (=> (current-members-entry xm w r ds mode st fresh)
      (= (current-members xm
           (await-post (:next-id w) (:id r) ds
             (await-acc w r ds mode k mine))) true))
  (intro ent)
  (have final := (current-members-final-prefix-invariants xm w r ds mode k mine st fresh
                   (nat-distinct ds) (List.nil Nat) ent (current-members-app-nil _)))
  (exact (And.right final)))
