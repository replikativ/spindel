(ns ^:ansatz/lean spindel.proof.traversal
  (:require [ansatz.core :as a]
            [spindel.traversal :refer :all]))

(a/theorem walk-row-fusion [keep :- (=> Nat Bool), f :- (=> Nat Nat), w :- Walk, x :- Nat]
  (= (staged-row keep f w x) (direct-row keep f w x))
  (cases h (keep x))
  (all_goals (simp only [staged-row walk-map walk-filter direct-row h])))

(a/theorem walk-split [step :- (=> Walk Walk), a :- (List Nat), b :- (List Nat)]
  (forall [w :- Walk] (= (walk-run step (List.append Nat a b) w)
                        (walk-run step b (walk-run step a w))))
  (induction a)
  (case [nil] (intro w) (rfl))
  (case [cons h t ih] (intro w) (exact (ih (step w)))))

(a/theorem walk-batching [step :- (=> Walk Walk), groups :- (List (List Nat))]
  (forall [w :- Walk] (= (walk-run step (walk-flatten groups) w)
                        (walk-groups step groups w)))
  (induction groups)
  (case [nil] (intro w) (rfl))
  (case [cons h t ih] (intro w)
    (simp only [walk-flatten walk-groups walk-split])
    (exact (ih (walk-run step h w)))))

(a/theorem walk-step-congr [pull :- (=> Nat Pull), left :- (=> Walk Nat Walk), right :- (=> Walk Nat Walk),
                            eqrow :- (forall [r :- Walk, x :- Nat] (= (left r x) (right r x))), w :- Walk]
  (= (walk-step pull left w)
     (walk-step pull right w))
  (cases hs (:stop w))
  (case [some c] (simp only [walk-step hs]))
  (case [none]
    (cases hq (Nat.beq (:quota w) 0))
    (case [true] (simp only [walk-step hs hq]))
    (case [false]
      (cases hr (:reply (pull (:cursor w))))
      (all_goals (simp only [walk-step hs hq hr eqrow])))))

(a/theorem walk-run-congr [pull :- (=> Nat Pull), left :- (=> Walk Nat Walk), right :- (=> Walk Nat Walk),
                            eqrow :- (forall [r :- Walk, x :- Nat] (= (left r x) (right r x))), fuel :- (List Nat)]
  (forall [w :- Walk]
    (= (walk-run (walk-step pull left) fuel w)
       (walk-run (walk-step pull right) fuel w)))
  (induction fuel)
  (case [nil] (intro w) (rfl))
  (case [cons h t ih] (intro w)
    (simp only [walk-run (walk-step-congr pull left right eqrow) ih])))

(a/theorem walk-congr [pull :- (=> Nat Pull), left :- (=> Walk Nat Walk), right :- (=> Walk Nat Walk),
                            eqrow :- (forall [r :- Walk, x :- Nat] (= (left r x) (right r x))),
                             groups :- (List (List Nat)), w :- Walk]
  (= (walk-run (walk-step pull left) (walk-flatten groups) w)
     (walk-groups (walk-step pull right) groups w))
  (rw [(walk-run-congr pull left right eqrow) walk-batching]))

(a/theorem walk-fixed [step :- (=> Walk Walk), fuel :- (List Nat), w :- Walk]
  (=> (= (step w) w) (= (walk-run step fuel w) w))
  (intro he)
  (induction fuel)
  (case [nil] (rfl))
  (case [cons h t ih] (simp only [walk-run he ih])))

(a/theorem walk-no-demand [pull :- (=> Nat Pull), rowfn :- (=> Walk Nat Walk), fuel :- (List Nat), w :- Walk]
  (=> (= (:quota w) 0) (= (walk-run (walk-step pull rowfn) fuel w) w))
  (intro h)
  (apply walk-fixed)
  (cases hs (:stop w))
  (all_goals (simp only [walk-step hs h]))
  (all_goals (rfl)))

(a/theorem walk-no-restart [pull :- (=> Nat Pull), rowfn :- (=> Walk Nat Walk),
                            fuel :- (List Nat), w :- Walk, cause :- PullReply]
  (=> (= (:stop w) (Option.some PullReply cause))
      (= (walk-run (walk-step pull rowfn) fuel w) w))
  (intro h)
  (apply walk-fixed)
  (simp only [walk-step h]))

(a/theorem partial-row-fusion [p :- (=> Nat Decision), f :- (=> Nat Mapped), w :- Walk, x :- Nat]
  (= (staged-partial p f w x) (direct-partial p f w x))
  (cases hp (p x))
  (case [skip] (simp only [staged-partial partial-map partial-select direct-partial hp]))
  (case [reject e] (simp only [staged-partial partial-map partial-select direct-partial hp]))
  (case [pass]
    (cases hf (f x))
    (all_goals (simp only [staged-partial partial-map partial-select direct-partial hp hf]))))

(a/theorem walk-refinement [pull :- (=> Nat Pull), p :- (=> Nat Bool), f :- (=> Nat Nat),
                             groups :- (List (List Nat)), w :- Walk]
  (= (walk-run (walk-step pull (staged-row p f)) (walk-flatten groups) w)
     (walk-groups (walk-step pull (direct-row p f)) groups w))
  (exact (walk-congr pull (staged-row p f) (direct-row p f) (walk-row-fusion p f) groups w)))

(a/theorem partial-refinement [pull :- (=> Nat Pull), p :- (=> Nat Decision), f :- (=> Nat Mapped),
                             groups :- (List (List Nat)), w :- Walk]
  (= (walk-run (walk-step pull (staged-partial p f)) (walk-flatten groups) w)
     (walk-groups (walk-step pull (direct-partial p f)) groups w))
  (exact (walk-congr pull (staged-partial p f) (direct-partial p f) (partial-row-fusion p f) groups w)))

(a/theorem private-page-refinement
  [view :- (=> Nat (List Nat)), push :- (=> Nat Nat Nat),
   append-law :- (forall [b :- Nat, y :- Nat] (= (view (push b y)) (List.cons Nat y (view b)))),
   rows :- (List Selection)]
  (forall [b :- Nat] (= (private-page view push rows b) (persistent-page rows (view b))))
  (induction rows)
  (case [nil] (intro b) (rfl))
  (case [cons h t ih]
    (intro b)
    (cases h)
    (case [miss] (exact (ih b)))
    (case [hit y] (simp only [private-page persistent-page ih append-law]))
    (case [fault e] (rfl))))

(a/theorem reducer-retry [rf :- (=> Nat Nat FoldReply), again :- (=> Nat Nat FoldReply),
                          a :- Nat, x :- Nat, tail :- Nat, failed :- (= (rf a x) FoldReply.retry)]
  (= (resume-fold again (read-link rf a x tail)) (read-link again a x tail))
  (cases h (again a x))
  (all_goals (simp only [read-link failed resume-fold h])))

(a/theorem source-retry [rf :- (=> Nat Nat FoldReply), e :- Nat]
  (= (resume-fold rf (FoldMark.sticky e)) (FoldMark.sticky e))
  (rfl))
