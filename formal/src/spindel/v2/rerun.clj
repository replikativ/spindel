(ns ^:ansatz/lean spindel.v2.rerun
  "T27, the host write to a computation's implicit rerun source (§4.1)."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]
            [spindel.v2.edits :refer :all]
            [spindel.v2.retain :refer :all]
            [spindel.v2.step :refer :all]
            [spindel.v2.rule :refer :all]
            [spindel.v2.engine :refer :all]))

(a/defn rerun-row [c :- CompRow] CompRow
  (CompRow.mk (:id c) (:owner c) (:inputs c) (:body c) (:run c)
              (if (:idle c) (:epoch c) (+ (:epoch c) 1)) (:done-epoch c)
              (:pending c) (:rank c) (:version c) (:result c) (:idle c)
              (if (:idle c) (List.cons Valid (Valid.mk 0 0 0 0) (List.nil Valid)) (:validity c))
              (:basis c) (:adopt-basis c) (:adopt-baselines c) (:handles c) (:tomb c)
              (if (:idle c) (:restart c) true)
              (:prefix-creations c) (:prefix-reads c) (:started c)))
(a/theorem rerun-row-id [c :- CompRow] (= (comp-id (rerun-row c)) (comp-id c)) (rfl))
(a/theorem rerun-row-pending [c :- CompRow] (= (:pending (rerun-row c)) (:pending c)) (rfl))

(a/defn t27-rerun [w :- World, cid :- Nat] Outcome
  (match (comp-find w cid)
    none (refuse w)
    (some c)
    (accept (if (:idle c) (comp-upd w cid rerun-row)
                (mark-from (comp-upd w cid rerun-row) cid)))))

(a/theorem well-formed-t27-rerun [w :- World, cid :- Nat]
  (=> (= (well-formed w) true) (= (well-formed (:world (t27-rerun w cid))) true))
  (intro h)
  (cases hc (comp-find w cid))
  (case [none] (simp only [t27-rerun hc refuse]) (exact h))
  (case [some c]
    (have hw := (well-formed-comp-upd w cid rerun-row rerun-row-id rerun-row-pending h))
    (cases hi (:idle c))
    (case [false] (simp only [t27-rerun hc hi accept]) (exact (well-formed-mark-from _ cid hw)))
    (case [true] (simp only [t27-rerun hc hi accept]) (exact hw))))
