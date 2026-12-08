(ns ^:ansatz/lean spindel.reach
  "Generic least fixpoints over Nat nodes, kernel-checked (Init only).

  Reach (retention, spec §3.2): `Reach succ roots x` is the least set that
  contains `roots` and is closed under `succ`. `reach-run fuel succ roots`
  is the executable worklist. It returns a `ReachResult` {visited, converged},
  where converged means the worklist emptied before fuel ran out. One unit of
  fuel is one worklist pop, so `fuel >= |roots| + (sum of |succ v| over the
  reachable v) + 1` converges (an observation, not a theorem here: the
  theorems below are conditional on `converged`).

    reach-run-sound     v in visited -> Reach succ roots v
    reach-run-roots     converged, r in roots -> r in visited
    reach-run-closed    converged, a in visited, b in succ a -> b in visited
    reach-run-complete  converged, Reach succ roots x -> x in visited
    reach-run-iff       converged -> (reach-mem x visited = true <-> Reach succ roots x)
    reach-run-mem-iff   converged -> (List.Mem x visited <-> Reach succ roots x)
    (-roots-mem / -closed-mem: the same two over List.Mem)
    reach-frame         (forall z, Reach succ roots z -> succ2 z = succ z) ->
                        (Reach succ2 roots x <-> Reach succ roots x); -roots: also roots2 = roots
    reach-run-frame     same hypothesis -> reach-run fuel succ2 roots = reach-run fuel succ roots

  The worklist invariant (every seen and every queued node is Reach; every
  seen node's successors are seen or queued) is proved once, by induction on
  fuel over arbitrary work/seen: reach-closure-sound / -seen / -work / -closed.

  Derive (blockedness, spec §4.5 item 6): `Derive base deps leaf x` is the
  least predicate such that `base x = true` and every dep y of x is a leaf or
  is itself derived. The constructor states this as `leaf y = false -> Derive y`,
  because Lean's kernel rejects the nested `leaf y = true \\/ Derive y` form
  (see notes/ansatz-gaps.md). `derive-run fuel base deps leaf nodes` runs rounds
  over the candidate list `nodes`. Each round adds every candidate whose deps
  are all leaf-or-derived. converged means some round added nothing.
  |nodes| + 1 rounds suffice (again not proved here).

    derive-run-sound     x in derived -> Derive x
    derive-run-complete  deps of nodes are in nodes or are leaves, converged,
                         Derive x, x in nodes -> x in derived
    derive-run-iff       under the same hypotheses, (x in derived <-> Derive x)

  Membership is the Bool `reach-mem`, because it runs in the oracle.
  `reach-mem-iff` bridges it to `List.Mem`."
  (:require [ansatz.core :as a]))

(a/load-init!)

;; ---------------------------------------------------------------------------
;; Reach and the executable worklist

(a/inductive Reach [succ (=> Nat (List Nat)) roots (List Nat)] :in Prop :indices [x Nat]
  (root [x Nat] [h (List.Mem Nat x roots)] :where [x])
  (step [x Nat] [y Nat] [hx (Reach succ roots x)] [hy (List.Mem Nat y (succ x))] :where [y]))

(a/defn reach-mem [x :- Nat, xs :- (List Nat)] Bool
  (match xs nil false
         (cons h t) (if (Nat.beq x h) true (reach-mem x t))))

(a/structure ReachResult [] (visited (List Nat)) (converged Bool))

(a/defn reach-closure [fuel :- Nat, succ :- (=> Nat (List Nat)), work :- (List Nat), seen :- (List Nat)] ReachResult
  (match fuel
    zero (match work nil (ReachResult.mk seen true) (cons h t) (ReachResult.mk seen false))
    (succ n) (match work
               nil (ReachResult.mk seen true)
               (cons x rest) (if (reach-mem x seen)
                               (reach-closure n succ rest seen)
                               (reach-closure n succ (List.append Nat (succ x) rest) (List.cons Nat x seen))))))

(a/defn reach-run [fuel :- Nat, succ :- (=> Nat (List Nat)), roots :- (List Nat)] ReachResult
  (reach-closure fuel succ roots (List.nil Nat)))

;; ---------------------------------------------------------------------------
;; Derive: the least fixpoint for blockedness (spec §4.5 item 6)

(a/inductive Derive [base (=> Nat Bool) deps (=> Nat (List Nat)) leaf (=> Nat Bool)] :in Prop :indices [x Nat]
  (mk [x Nat] [hb (= (base x) true)]
      [hd (forall [y :- Nat] (=> (List.Mem y (deps x)) (= (leaf y) false) (Derive base deps leaf y)))]
      :where [x]))

(a/defn derive-deps-ok [leaf :- (=> Nat Bool), derived :- (List Nat), ys :- (List Nat)] Bool
  (match ys nil true
         (cons y t) (Bool.and (Bool.or (leaf y) (reach-mem y derived)) (derive-deps-ok leaf derived t))))

(a/defn derive-ok [base :- (=> Nat Bool), deps :- (=> Nat (List Nat)), leaf :- (=> Nat Bool),
                   derived :- (List Nat), x :- Nat] Bool
  (Bool.and (base x) (derive-deps-ok leaf derived (deps x))))

(a/defn derive-fresh [base :- (=> Nat Bool), deps :- (=> Nat (List Nat)), leaf :- (=> Nat Bool),
                      derived :- (List Nat), nodes :- (List Nat)] (List Nat)
  (match nodes nil (List.nil Nat)
         (cons x t) (if (Bool.and (Bool.not (reach-mem x derived)) (derive-ok base deps leaf derived x))
                      (List.cons Nat x (derive-fresh base deps leaf derived t))
                      (derive-fresh base deps leaf derived t))))

(a/structure DeriveResult [] (derived (List Nat)) (converged Bool))

(a/defn derive-loop [fuel :- Nat, base :- (=> Nat Bool), deps :- (=> Nat (List Nat)), leaf :- (=> Nat Bool),
                     nodes :- (List Nat), derived :- (List Nat)] DeriveResult
  (match fuel
    zero (match (derive-fresh base deps leaf derived nodes)
           nil (DeriveResult.mk derived true)
           (cons h t) (DeriveResult.mk derived false))
    (succ n) (match (derive-fresh base deps leaf derived nodes)
               nil (DeriveResult.mk derived true)
               (cons h t) (derive-loop n base deps leaf nodes
                            (List.append Nat (List.cons Nat h t) derived)))))

(a/defn derive-run [fuel :- Nat, base :- (=> Nat Bool), deps :- (=> Nat (List Nat)), leaf :- (=> Nat Bool),
                    nodes :- (List Nat)] DeriveResult
  (derive-loop fuel base deps leaf nodes (List.nil Nat)))

;; ---------------------------------------------------------------------------
;; List-fuel worklist. Introduced because ansatz <= 0.2.604 compiled the Nat-fuel
;; `reach-closure` through Nat.recCompiled with an eager IH (tracker #7); since 0.2.613 both
;; compile to a direct self-call and cost the same (measured: 3001 nodes, 38 ms each). The
;; list form stays because the fuel-sufficiency theorems (`reach-run-l-conv`,
;; `live-converged-all`, ...) count list cells; `reach-closure-l` is the same worklist with one
;; cell per unit of fuel and equals reach-closure at the list's length (reach-run-l-eq), so
;; every reach-run theorem applies to it. `dirty-run` (step.clj) uses the Nat form.

(a/defn reach-closure-l [fuel :- (List Nat), succ :- (=> Nat (List Nat)), work :- (List Nat), seen :- (List Nat)] ReachResult
  (match fuel
    nil (match work nil (ReachResult.mk seen true) (cons h t) (ReachResult.mk seen false))
    (cons u n) (match work
                 nil (ReachResult.mk seen true)
                 (cons x rest) (if (reach-mem x seen)
                                 (reach-closure-l n succ rest seen)
                                 (reach-closure-l n succ (List.append Nat (succ x) rest) (List.cons Nat x seen))))))

(a/defn reach-run-l [fuel :- (List Nat), succ :- (=> Nat (List Nat)), roots :- (List Nat)] ReachResult
  (reach-closure-l fuel succ roots (List.nil Nat)))

;; ---------------------------------------------------------------------------
;; List-fuel Derive rounds (runtime; same reason as reach-closure-l): `derive-run-l` is
;; `derive-run` at the list's length (`derive-run-l-eq`), so derive-run-sound/-complete apply.

(a/defn derive-loop-l [fuel :- (List Nat), base :- (=> Nat Bool), deps :- (=> Nat (List Nat)), leaf :- (=> Nat Bool),
                       nodes :- (List Nat), derived :- (List Nat)] DeriveResult
  (match fuel
    nil (match (derive-fresh base deps leaf derived nodes)
          nil (DeriveResult.mk derived true)
          (cons h t) (DeriveResult.mk derived false))
    (cons u n) (match (derive-fresh base deps leaf derived nodes)
                 nil (DeriveResult.mk derived true)
                 (cons h t) (derive-loop-l n base deps leaf nodes
                              (List.append Nat (List.cons Nat h t) derived)))))

(a/defn derive-run-l [fuel :- (List Nat), base :- (=> Nat Bool), deps :- (=> Nat (List Nat)), leaf :- (=> Nat Bool),
                      nodes :- (List Nat)] DeriveResult
  (derive-loop-l fuel base deps leaf nodes (List.nil Nat)))

;; ---------------------------------------------------------------------------
;; Fuel sufficiency of the list-fuel worklist (obligation P1). Potential argument: with a
;; node universe `us` outside of which every node has no successors, the potential
;; |work| + (sum over u in us, u unseen, of |succ u|) (`unseen-cost`, counted with the
;; multiplicity of u in us, so no duplicate-freedom is needed) drops by at least one per pop:
;; a seen node leaves the worklist; an unseen node x pushes |succ x| and its own term
;; (>= |succ x| when x is in us, and succ x = [] otherwise) leaves the sum.
;;   reach-closure-l-conv   potential <= |fuel| -> converged
;;   reach-run-l-conv       |roots| + unseen-cost succ [] us <= |fuel| -> converged

(a/defn unseen-cost [succ :- (=> Nat (List Nat)), seen :- (List Nat), us :- (List Nat)] Nat
  (match us nil 0
         (cons u t) (+ (if (reach-mem u seen) 0 (List.length (succ u))) (unseen-cost succ seen t))))

(a/defn one-successor [x :- Nat] (List Nat) (List.cons Nat x (List.nil Nat)))
