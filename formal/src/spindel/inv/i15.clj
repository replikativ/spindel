(ns ^:ansatz/lean spindel.inv.i15
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.inv.i15."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.edits :refer [tbl-filter]]
            [spindel.inv.i15-witness :refer :all]
            [spindel.step :refer :all]
            [spindel.retain :refer [dep-of tbl-scan]]
            [spindel.rule :refer :all]
            [spindel.engine :refer :all]))

(a/defn i15-current-edge [w :- World, e :- EdgeRow] Bool
  (Bool.or (Bool.not (:has-seen e)) (Nat.beq (:seen e) (deb-version w (:debtor e)))))

(a/defn i15-delivered-dep [cid :- Nat, e :- EdgeRow] Bool
  (Bool.and (dep-of cid e) (:has-seen e)))

(a/defn i15-current-read [w :- World, r :- I15Read] Bool
  (Bool.and (Nat.beq (:version r) (deb-version w (:debtor r)))
            (Bool.and (Nat.beq (:value r) (:val (deb-result w (:debtor r))))
                      (Nat.beq (:tag r) (:tag (deb-result w (:debtor r)))))))

(a/defn i15-idle-cache [c :- CompRow] Bool
  (Bool.and (:idle c)
            (Bool.and (Bool.not (Nat.beq (:tag (:result c)) res-none))
                      (tbl-all (fn [v :- Valid] (Bool.not (Nat.beq (:debtor v) 0))) (:validity c)))))

(a/defn i15-read-coherence [w :- World, c :- CompRow, tape :- (List I15Read)] Bool
  (let [rs (tbl-filter i15-mutable tape)]
    (if (:idle c) (i15-exact (:validity c) rs)
      (Bool.and (tbl-all (i15-current-edge w) (tbl-filter (dep-of (:id c)) (:edges w)))
                (Bool.and (tbl-all (i15-current-read w) rs)
                          (i15-exact (valid-list w (tbl-filter (i15-delivered-dep (:id c)) (:edges w))) rs))))))

;; RunResult values are opaque representatives of completion equality (§3.4).
;; The witness is from the producer even when T12 retains an older equal object.
(a/defn i15-row [w :- World, ps :- (List I15Result), c :- CompRow] Bool
  (if (Bool.or (comp-live c) (i15-idle-cache c))
    (match (tbl-find i15-result-id (:id c) ps)
      none false
      (some p)
      (Bool.and (i15-result-epoch c p)
          (Bool.and (res-same (:result p) (:result c))
            (i15-read-coherence w c (:reads p)))))
    true))

(a/defn i15 [w :- World, ps :- (List I15Result)] Bool
  (tbl-all (i15-row w ps) (:comps w)))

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

(a/defn i15-delivered-read [w :- World, r :- RunRow, d :- Nat] I15Read
  (let [res (deb-result w d)
        ;; Task rows encode the single version step in their terminal result.
        ver (if (task-has w d) (if (deb-final w d) 1 0) (deb-version w d))]
    (I15Read.mk d ver (:epoch r) (:val res) (:tag res) (deb-final w d))))

(a/defn i15-selected-event [g :- I15Ghost, w :- World, after :- World, cid :- Nat, fresh :- Nat] I15Ghost
  (match (entry-edge w cid) none g
    (some e) (if (body-entry w e) g
               (match (tbl-find i15-capture-id (:id e) (:captures g))
                 none g
                 (some p) (match (run-find after fresh) none g
                            (some r) (i15-resume g r (i15-delivered-read w r (:debtor e)) p))))))

(a/defn i15-dispatch-event [g :- I15Ghost, w :- World, after :- World, cid :- Nat, fresh :- Nat] I15Ghost
  (match (comp-find w cid) none g
    (some c) (i15-selected-event g (cancel-pred w c) after cid fresh)))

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

(a/defn i15-ordered-deliveries [step :- (=> World Nat World), g :- I15Ghost, w :- World, ids :- (List Nat)] I15Ghost
  (match ids nil g
    (cons e t) (i15-ordered-deliveries step (i15-fire-event g w e) (step w e) t)))

(a/defn i15-settle-one [g :- I15Ghost, w :- World, d :- Nat, changed :- Bool] I15Ghost
  (i15-ordered-deliveries (settle-edge changed (deb-version w d)) g w
                          (tbl-scan edge-id (out-dep d) (:edges w))))

;; Each settle can wake another creditor. Advance the real transition before
;; observing the next one; it can remove a whole await-any activation.
(a/defn i15-settle-loop [fuel :- (List Nat), g :- I15Ghost, w :- World, q :- (List Nat)] I15Ghost
  (match fuel nil g
    (cons h f) (match q nil g
      (cons d t) (let [next (settle-one w d false)]
                   (i15-settle-loop f (i15-settle-one g w d false) next
                                    (List.append Nat t (settle-next w next d)))))))

(a/defn i15-settle-event [g :- I15Ghost, w :- World, d :- Nat, changed :- Bool] I15Ghost
  (if (ready-id w d)
    (let [next (settle-one w d changed)]
      (i15-settle-loop (settle-fuel w) (i15-settle-one g w d changed) next (settle-next w next d)))
    g))

(a/defn i15-complete-event [g :- I15Ghost, w :- World, st :- Nat, res :- RunResult, chg :- Bool] I15Ghost
  (match (tok-run w st) none g
    (some r) (match (comp-find w (:of r))
      (some c) (if (Nat.beq (:epoch r) (:epoch c))
                 (i15-settle-event (i15-publish g r c res)
                   (drop-edges (cancel-res (comp-upd (run-upd w (:id r) run-complete-row)
                                                    (:id c) (comp-result-row res chg (:epoch r))) r)
                               (keep-completed-edge c))
                   (:id c) (Bool.not (res-keep chg res (:result c))))
                 (i15-publish g r c res))
      none (match (task-find w (:of r)) none g
             (some k) (i15-ordered-deliveries (fire-edge res) g
                        (cancel-res (task-upd (run-upd w (:id r) run-complete-row) (:id k) (task-result-row res)) r)
                        (tbl-scan edge-id (on-task (:id k)) (:edges w)))))))

;; T-deliver writes the final version before firing its creditors. Follow
;; the same ordered deliveries so an await-any loser cannot become a read.
(a/defn i15-deliver-event [g :- I15Ghost, w :- World, x :- Nat, v :- Nat] I15Ghost
  (i15-ordered-deliveries (fire-edge (RunResult.mk res-ok v)) g (source-upd w x (source-write v))
                          (edges-onto x (:edges w))))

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
      (deliver x v) (i15-deliver-event g w x v)
      (await st ds m k fresh mine) (i15-await-event g w st ds m k mine)
      (track st x k fresh) (i15-track-event g w st x)
      (dispatch-comp c fresh) (i15-dispatch-event g w (:world out) c fresh)
      (complete st tag val chg) (i15-complete-event g w st (RunResult.mk tag val) chg)
      _ g)
    g))
