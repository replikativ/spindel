(ns ^:ansatz/lean spindel.v2.inv.i15-witness
  "Run and result evidence for I15. Provenance is independent of the graph
  and validity caches that it checks."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]))

(a/structure I15Read [] (debtor Nat) (version Nat) (epoch Nat) (value Nat) (tag Nat) (immutable Bool))
(a/structure I15Result [] (creditor Nat) (epoch Nat) (result RunResult) (reads (List I15Read)))

;; T7 reads the source in the input world. The caller supplies the run and
;; source resolved for an accepted track. No edge (including seen) is an input.
(a/defn i15-track-read [r :- RunRow, s :- SourceRow] I15Read
  (I15Read.mk (:id s) (:version s) (:epoch r) (:state s) res-ok (Bool.not (:open s))))

;; Finality is witnessed at delivery, while the debtor still exists. Its
;; tagged payload remains on the tape even if Rule R later collects the row.
(a/defn i15-mutable [r :- I15Read] Bool (Bool.not (:immutable r)))

(a/defn i15-finish [r :- RunRow, res :- RunResult, reads :- (List I15Read)] I15Result
  (I15Result.mk (:of r) (:epoch r) res reads))

(a/defn i15-read-at [v :- Valid, r :- I15Read] Bool
  (Bool.and (Nat.beq (:debtor v) (:debtor r)) (Nat.beq (:version v) (:version r))))

;; Consume one occurrence. Two sites reading the same debtor remain two reads.
(a/defn i15-remove [v :- Valid, rs :- (List I15Read)] (Option (List I15Read))
  (match rs nil (Option.none (List I15Read))
         (cons r t) (if (i15-read-at v r) (Option.some (List I15Read) t)
                       (match (i15-remove v t)
                         none (Option.none (List I15Read))
                         (some u) (Option.some (List I15Read) (List.cons I15Read r u))))))

(a/defn i15-exact [vs :- (List Valid), rs :- (List I15Read)] Bool
  (match vs nil (match rs nil true (cons r t) false)
         (cons v t) (match (i15-remove v rs)
                      none false
                      (some u) (i15-exact t u))))

(a/defn i15-result-id [p :- I15Result] Nat (:creditor p))
(a/theorem i15-track-version [r :- RunRow, s :- SourceRow]
  (= (:version (i15-track-read r s)) (:version s)) (rfl))

(a/defn i15-result-epoch [c :- CompRow, p :- I15Result] Bool
  (Bool.and (Nat.beq (:done-epoch c) (:epoch c)) (Nat.beq (:epoch p) (:epoch c))))

(a/theorem i15-dirty-epoch [c :- CompRow, p :- I15Result]
  (=> (= (Nat.beq (:done-epoch c) (:epoch c)) false)
      (= (i15-result-epoch c p) false))
  (intro he) (simp only [i15-result-epoch he Bool.false_and]))

;; Run-local delivery tape and cache of the last accepted result. Hosts of
;; body continuations pass the read that was delivered (including prefix
;; reads captured by that continuation). Finishing a stale epoch is a no-op.
(a/structure I15Run [] (stamp Nat) (reads (List I15Read)))
;; A re-entrant T7 continuation closes over the reads before its own site.
(a/structure I15Capture [] (edge Nat) (prefix (List I15Read)))
(a/structure I15Ghost [] (runs (List I15Run)) (results (List I15Result)) (captures (List I15Capture)))
(a/defn i15-init [] I15Ghost (I15Ghost.mk (List.nil I15Run) (List.nil I15Result) (List.nil I15Capture)))
(a/defn i15-stamp [r :- I15Run] Nat (:stamp r))
(a/defn i15-reads [g :- I15Ghost, stamp :- Nat] (List I15Read)
  (match (tbl-find i15-stamp stamp (:runs g)) none (List.nil I15Read) (some r) (:reads r)))
(a/defn i15-record [g :- I15Ghost, r :- RunRow, rd :- I15Read] I15Ghost
  (I15Ghost.mk
    (List.cons I15Run (I15Run.mk (:stamp r) (List.cons I15Read rd (i15-reads g (:stamp r))))
               (tbl-del i15-stamp (:stamp r) (:runs g)))
    (:results g) (:captures g)))
(a/defn i15-publish [g :- I15Ghost, r :- RunRow, c :- CompRow, res :- RunResult] I15Ghost
  (I15Ghost.mk
    (tbl-del i15-stamp (:stamp r) (:runs g))
    (if (Nat.beq (:epoch r) (:epoch c))
      (List.cons I15Result (i15-finish r res (i15-reads g (:stamp r)))
                 (tbl-del i15-result-id (:of r) (:results g)))
      (:results g)) (:captures g)))

(a/theorem i15-stale-completion [g :- I15Ghost, r :- RunRow, c :- CompRow, res :- RunResult]
  (=> (= (Nat.beq (:epoch r) (:epoch c)) false)
      (= (:results (i15-publish g r c res)) (:results g)))
  (intro h) (simp only [i15-publish h]))


(a/defn i15-capture-id [p :- I15Capture] Nat (:edge p))
(a/defn i15-capture [g :- I15Ghost, r :- RunRow, edge :- Nat] I15Ghost
  (I15Ghost.mk (:runs g) (:results g)
    (List.cons I15Capture (I15Capture.mk edge (i15-reads g (:stamp r)))
               (tbl-del i15-capture-id edge (:captures g)))))

(a/defn i15-resume [g :- I15Ghost, r :- RunRow, rd :- I15Read, p :- I15Capture] I15Ghost
  (I15Ghost.mk (List.cons I15Run (I15Run.mk (:stamp r) (List.cons I15Read rd (:prefix p))) (:runs g))
               (:results g) (:captures g)))

(a/theorem i15-stale-single-read [v :- Valid, rd :- I15Read]
  (=> (= (Nat.beq (:version v) (:version rd)) false)
      (= (i15-exact (List.cons Valid v (List.nil Valid))
                    (List.cons I15Read rd (List.nil I15Read))) false))
  (intro hv)
  (simp only [i15-exact i15-remove i15-read-at hv Bool.and_false]))
