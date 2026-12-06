(ns ^:ansatz/lean spindel.layer2.mvcc
  "Layer 2, physical, MVCC representation (spec §8.1 \"Representation (MVCC, 2026-11-15)\",
  `v2-fork-memory-design` §2, §7; engine `impl/engine.cljc` `preserve!`, `version-of`, `view`, `resolve-row`,
  `peek-row`, `own-copy!`, `fork-world*`, `instance-world*`, `register-token!`, `prune-cell!`,
  `finish-token!`/`maybe-finish-token!`), kernel-checked (Init only). It replaced the model of the
  engine's earlier forward-map representation (`spindel.cow`, retired: in git history); the
  semantic layer (`spindel.layer2.sys`: a fork is a value copy) is unchanged. See notes/LAYER2.md §9.

  State (`MSt`): a heap `h : address -> MRow` (id, owner world `ow`, stamp ordinal `so`, value,
  versions `[k m img]`), the next free address `n`, `home : id -> address` (the row its creator made),
  per world an `MW` (ordinal, copy map `fwd : id -> address`, lineage `[own f tok mp]` nearest first,
  the owner's token cells `[o tok]`), token states `ts` (0 live, 1 shared, 2 dead), the active worlds,
  the savepoint bases, and as ghost state the semantic tables `dom`/`tab` (the value-copy model).
  Values are opaque Nats; references abstract to ids, so path compression is invisible;
  the lineage cut is the domain (`inherited?` is not modelled here).

  Reading (`mv-res`): an owned row, else the world's own copy, else the lineage nearest first: an
  ancestor's copy as it was at the fork, or the ancestor's own row, at the fork's ordinal (`mv-vat`:
  the live row if its stamp is not newer, else the version whose range holds the ordinal).

  Operations: `mv-write` (the `rv` barrier `mv-pres` then the change), `mv-copy` (own-copy!),
  `mv-create`, `mv-fork` (ordinal advances, token registered, the parent's own token shared),
  `mv-inst` (S3: the basis's lineage, its token shared), `mv-prune`, `mv-finish` (the world's own token
  ends unless shared), `mv-drop` (a world is collected), `mv-collect` (an unreachable token ends)."
  (:require [ansatz.core :as a]))

(a/load-init!)

;; ---------------------------------------------------------------------------
;; Rows, versions, worlds

;; a saved version: the state forks with ordinal in [k, m] read
(a/structure MVer [] (k Nat) (m Nat) (img Nat))
;; a row object: logical id, owner world, stamp ordinal, current value, saved versions
(a/structure MRow [] (id Nat) (ow Nat) (so Nat) (val Nat) (vers (List MVer)))
;; an owner's token cell: the fork's ordinal and its token
(a/structure MCell [] (o Nat) (tok Nat))
;; a lineage entry: ancestor, ordinal of the fork, token, the ancestor's copy map at the fork
(a/structure MEnt [] (own Nat) (f Nat) (tok Nat) (mp (=> Nat Nat)))
;; a world: ordinal, copy map (0 = none), lineage (nearest first), token cells of its forks
(a/structure MW [] (ord Nat) (fwd (=> Nat Nat)) (lin (List MEnt)) (cells (List MCell)))

(a/defn mv-upd [A :- Type :implicit, f :- (=> Nat A), k :- Nat, v :- A] (=> Nat A)
  (fn [x :- Nat] (if (Nat.beq x k) v (f x))))

;; ---------------------------------------------------------------------------
;; Reading

;; the first version whose range holds ordinal f
(a/defn mv-look [vs :- (List MVer), f :- Nat] (Option Nat)
  (match vs
    nil (Option.none Nat)
    (cons v t) (if (Bool.and (Nat.ble (:k v) f) (Nat.ble f (:m v)))
                 (Option.some Nat (:img v))
                 (mv-look t f))))

;; `version-of`: row x as forks at ordinal f see it
(a/defn mv-vat [x :- MRow, f :- Nat] (Option Nat)
  (if (Nat.ble (:so x) f) (Option.some Nat (:val x)) (mv-look (:vers x) f)))

;; `view`: the lineage, nearest first, for id i whose reference is the row at address r
(a/defn mv-scan [h :- (=> Nat MRow), r :- Nat, i :- Nat, l :- (List MEnt)] (Option Nat)
  (match l
    nil (Option.none Nat)
    (cons e t) (if (Nat.beq (MEnt.mp e i) 0)
                 (if (Nat.beq (:ow (h r)) (:own e)) (mv-vat (h r) (:f e)) (mv-scan h r i t))
                 (mv-vat (h (MEnt.mp e i)) (:f e)))))

;; `peek-row`/`resolve-row` read side: world w (state W) reads id i
(a/defn mv-res [h :- (=> Nat MRow), home :- (=> Nat Nat), w :- Nat, W :- MW, i :- Nat] (Option Nat)
  (if (Nat.beq (:ow (h (home i))) w)
    (Option.some Nat (:val (h (home i))))
    (if (Nat.beq (MW.fwd W i) 0)
      (mv-scan h (home i) i (:lin W))
      (Option.some Nat (:val (h (MW.fwd W i)))))))

;; ---------------------------------------------------------------------------
;; Owner side: the barrier (`preserve!`) and pruning

;; a fork with ordinal in [k, m] whose token has not ended (`live-token-in?`)
(a/defn mv-live-in [cs :- (List MCell), ts :- (=> Nat Nat), k :- Nat, m :- Nat] Bool
  (match cs
    nil false
    (cons c t) (Bool.or (Bool.and (Nat.ble k (:o c))
                                  (Bool.and (Nat.ble (:o c) m) (Bool.not (Nat.beq (ts (:tok c)) 2))))
                        (mv-live-in t ts k m))))

;; `prune-versions`: the versions some live fork can still read
(a/defn mv-prune-vs [cs :- (List MCell), ts :- (=> Nat Nat), vs :- (List MVer)] (List MVer)
  (match vs
    nil (List.nil MVer)
    (cons v t) (if (mv-live-in cs ts (:k v) (:m v))
                 (List.cons MVer v (mv-prune-vs cs ts t))
                 (mv-prune-vs cs ts t))))

;; `preserve!` on a row stamped before the owner's ordinal o: save its state for the forks
;; [so, o-1] if one of them is live, prune, restamp
(a/defn mv-pres [cs :- (List MCell), ts :- (=> Nat Nat), o :- Nat, x :- MRow] MRow
  (if (Nat.blt (:so x) o)
    (MRow.mk (:id x) (:ow x) o (:val x)
             (if (mv-live-in cs ts (:so x) (- o 1))
               (List.append (mv-prune-vs cs ts (:vers x))
                            (List.cons MVer (MVer.mk (:so x) (- o 1) (:val x)) (List.nil MVer)))
               (mv-prune-vs cs ts (:vers x))))
    x))

;; a change of the (restamped) row's value
(a/defn mv-setv [x :- MRow, y :- Nat] MRow
  (MRow.mk (:id x) (:ow x) (:so x) y (:vers x)))

;; ---------------------------------------------------------------------------
;; The family state and its operations

(a/structure MSt []
  (h (=> Nat MRow)) (n Nat) (home (=> Nat Nat)) (fam (=> Nat MW))
  (act (=> Nat Bool)) (bas (=> Nat Bool)) (ts (=> Nat Nat))
  (dom (=> Nat (=> Nat Bool))) (tab (=> Nat (=> Nat Nat))))

;; the address world w writes for id i: its own row, else its copy (`resolve-row` after own-copy!)
(a/defn mv-tgt [s :- MSt, w :- Nat, i :- Nat] Nat
  (if (Nat.beq (:ow ((:h s) ((:home s) i))) w) ((:home s) i) (MW.fwd ((:fam s) w) i)))

;; `own-copy!`: world w copies the version v it reads of the inherited id i to the fresh address n
(a/defn mv-copy [s :- MSt, w :- Nat, i :- Nat, v :- Nat] MSt
  (MSt.mk (mv-upd (:h s) (:n s) (MRow.mk i w (:ord ((:fam s) w)) v (List.nil MVer)))
          (+ (:n s) 1) (:home s)
          (mv-upd (:fam s) w (MW.mk (:ord ((:fam s) w)) (mv-upd (MW.fwd ((:fam s) w)) i (:n s))
                                    (:lin ((:fam s) w)) (:cells ((:fam s) w))))
          (:act s) (:bas s) (:ts s) (:dom s) (:tab s)))

;; a write of y to id i by world w: the barrier, then the change; the table changes at (w, i)
(a/defn mv-write [s :- MSt, w :- Nat, i :- Nat, y :- Nat] MSt
  (MSt.mk (mv-upd (:h s) (mv-tgt s w i)
                  (mv-setv (mv-pres (:cells ((:fam s) w)) (:ts s) (:ord ((:fam s) w)) ((:h s) (mv-tgt s w i))) y))
          (:n s) (:home s) (:fam s) (:act s) (:bas s) (:ts s) (:dom s)
          (mv-upd (:tab s) w (mv-upd ((:tab s) w) i y))))

;; a new row i created by world w with value y
(a/defn mv-create [s :- MSt, w :- Nat, i :- Nat, y :- Nat] MSt
  (MSt.mk (mv-upd (:h s) (:n s) (MRow.mk i w (:ord ((:fam s) w)) y (List.nil MVer)))
          (+ (:n s) 1) (mv-upd (:home s) i (:n s)) (:fam s) (:act s) (:bas s) (:ts s)
          (mv-upd (:dom s) w (mv-upd ((:dom s) w) i true))
          (mv-upd (:tab s) w (mv-upd ((:tab s) w) i y))))

;; a token state after `token-share!`: an ended token stays ended, otherwise it is shared (sticky)
(a/defn mv-shr [v :- Nat] Nat (if (Nat.beq v 2) 2 1))

;; `share-token!`: the token a world got at its fork (the head of its lineage) is shared (sticky)
(a/defn mv-share [ts :- (=> Nat Nat), l :- (List MEnt)] (=> Nat Nat)
  (match l
    nil ts
    (cons e t) (mv-upd ts (:tok e) (mv-shr (ts (:tok e))))))

;; `finish-token!`: it ends unless shared
(a/defn mv-fin [ts :- (=> Nat Nat), l :- (List MEnt)] (=> Nat Nat)
  (match l
    nil ts
    (cons e t) (mv-upd ts (:tok e) (if (Nat.beq (ts (:tok e)) 0) 2 (ts (:tok e))))))

;; `fork-world*` of w: child c (a savepoint basis when b), token t at w's ordinal o; w advances
(a/defn mv-fork [s :- MSt, w :- Nat, c :- Nat, t :- Nat, b :- Bool] MSt
  (MSt.mk (:h s) (:n s) (:home s)
          (mv-upd (mv-upd (:fam s) w
                          (MW.mk (+ (:ord ((:fam s) w)) 1) (MW.fwd ((:fam s) w)) (:lin ((:fam s) w))
                                 (List.append (:cells ((:fam s) w))
                                              (List.cons MCell (MCell.mk (:ord ((:fam s) w)) t) (List.nil MCell)))))
                  c (MW.mk 0 (fn [x :- Nat] 0)
                           (List.cons MEnt (MEnt.mk w (:ord ((:fam s) w)) t (MW.fwd ((:fam s) w))) (:lin ((:fam s) w)))
                           (List.nil MCell)))
          (mv-upd (:act s) c true) (mv-upd (:bas s) c b)
          (mv-upd (mv-share (:ts s) (:lin ((:fam s) w))) t 0)
          (mv-upd (:dom s) c ((:dom s) w)) (mv-upd (:tab s) c ((:tab s) w))))

;; `instance-world*` (S3): an instance c of the basis b takes b's lineage; b's token is shared
(a/defn mv-inst [s :- MSt, b :- Nat, c :- Nat] MSt
  (MSt.mk (:h s) (:n s) (:home s)
          (mv-upd (:fam s) c (MW.mk 0 (fn [x :- Nat] 0) (:lin ((:fam s) b)) (List.nil MCell)))
          (mv-upd (:act s) c true) (mv-upd (:bas s) c false)
          (mv-share (:ts s) (:lin ((:fam s) b)))
          (mv-upd (:dom s) c ((:dom s) b)) (mv-upd (:tab s) c ((:tab s) b))))

;; `prune-cell!` / the sweep: the row at address a keeps the versions a live fork of its owner reads
(a/defn mv-prune [s :- MSt, a :- Nat] MSt
  (MSt.mk (mv-upd (:h s) a
                  (MRow.mk (:id ((:h s) a)) (:ow ((:h s) a)) (:so ((:h s) a)) (:val ((:h s) a))
                           (mv-prune-vs (:cells ((:fam s) (:ow ((:h s) a)))) (:ts s) (:vers ((:h s) a)))))
          (:n s) (:home s) (:fam s) (:act s) (:bas s) (:ts s) (:dom s) (:tab s)))

;; `maybe-finish-token!`: world w finished (released, no work, cleanup or armed resource)
(a/defn mv-finish [s :- MSt, w :- Nat] MSt
  (MSt.mk (:h s) (:n s) (:home s) (:fam s) (mv-upd (:act s) w false) (:bas s)
          (mv-fin (:ts s) (:lin ((:fam s) w))) (:dom s) (:tab s)))

;; world w is collected (or a publication disposed): it reads nothing any more
(a/defn mv-drop [s :- MSt, w :- Nat] MSt
  (MSt.mk (:h s) (:n s) (:home s) (:fam s) (mv-upd (:act s) w false) (:bas s) (:ts s) (:dom s) (:tab s)))

;; an unreachable token ends (the Cleaner)
(a/defn mv-collect [s :- MSt, t :- Nat] MSt
  (MSt.mk (:h s) (:n s) (:home s) (:fam s) (:act s) (:bas s) (mv-upd (:ts s) t 2) (:dom s) (:tab s)))

;; ---------------------------------------------------------------------------
;; Versions: lookup, pruning, the barrier

;; every saved range ends before s (versions are older than the stamp)
(a/defn mv-vlt [s :- Nat, vs :- (List MVer)] Bool
  (match vs nil true (cons v t) (Bool.and (Nat.blt (:m v) s) (mv-vlt s t))))

;; a token cell at ordinal o with token t
(a/defn mv-has-cell [cs :- (List MCell), o :- Nat, t :- Nat] Bool
  (match cs nil false (cons c r) (Bool.or (Bool.and (Nat.beq (:o c) o) (Nat.beq (:tok c) t)) (mv-has-cell r o t))))

;; ---------------------------------------------------------------------------
;; Reading is local: frame lemmas

;; every lineage entry satisfies P
(a/defn mv-allE [P :- (=> MEnt Prop), l :- (List MEnt)] Prop
  (match l nil True (cons e t) (And (P e) (mv-allE P t))))

;; what entry e makes a reader of id i (reference r) read is the same under h and h2
(a/defn mv-same-at [h :- (=> Nat MRow), h2 :- (=> Nat MRow), r :- Nat, i :- Nat, e :- MEnt] Prop
  (And (=> (Not (= (MEnt.mp e i) 0)) (= (mv-vat (h2 (MEnt.mp e i)) (:f e)) (mv-vat (h (MEnt.mp e i)) (:f e))))
       (=> (= (:ow (h r)) (:own e)) (= (mv-vat (h2 r) (:f e)) (mv-vat (h r) (:f e))))))

;; ---------------------------------------------------------------------------
;; The invariant

;; rows: a stamp is never ahead of its owner's ordinal; saved ranges end before the stamp
(a/defn mv-k-row [s :- MSt] Prop
  (forall [a :- Nat] (=> (< a (:n s))
    (And (<= (:so ((:h s) a)) (:ord ((:fam s) (:ow ((:h s) a)))))
         (= (mv-vlt (:so ((:h s) a)) (:vers ((:h s) a))) true)))))

;; copy maps: a copy is a row of that id, owned by the world
(a/defn mv-k-fwd [s :- MSt] Prop
  (forall [u :- Nat, i :- Nat] (=> (Not (= (MW.fwd ((:fam s) u) i) 0))
    (And (< (MW.fwd ((:fam s) u) i) (:n s))
         (And (= (:id ((:h s) (MW.fwd ((:fam s) u) i))) i)
              (= (:ow ((:h s) (MW.fwd ((:fam s) u) i))) u))))))

;; a lineage entry: the fork is older than its owner's ordinal, its token has not ended and is
;; registered with the owner, and the copy map it carries names the owner's rows of each id
(a/defn mv-ent-ok [s :- MSt, e :- MEnt] Prop
  (And (< (:f e) (:ord ((:fam s) (:own e))))
       (And (Not (= ((:ts s) (:tok e)) 2))
            (And (= (mv-has-cell (:cells ((:fam s) (:own e))) (:f e) (:tok e)) true)
                 (forall [i :- Nat] (=> (Not (= (MEnt.mp e i) 0))
                   (And (< (MEnt.mp e i) (:n s))
                        (And (= (:id ((:h s) (MEnt.mp e i))) i)
                             (= (:ow ((:h s) (MEnt.mp e i))) (:own e))))))))))

(a/defn mv-k-lin [s :- MSt] Prop
  (forall [u :- Nat] (=> (= ((:act s) u) true) (mv-allE (mv-ent-ok s) (:lin ((:fam s) u))))))

;; the creator's row of every id an active world has
(a/defn mv-k-home [s :- MSt] Prop
  (forall [u :- Nat, i :- Nat] (=> (= ((:act s) u) true) (= (((:dom s) u) i) true)
    (And (< ((:home s) i) (:n s)) (= (:id ((:h s) ((:home s) i))) i)))))

(a/defn mv-tl [l :- (List MEnt)] (List MEnt) (match l nil (List.nil MEnt) (cons e t) t))
(a/defn mv-ht [l :- (List MEnt)] (Option Nat) (match l nil (Option.none Nat) (cons e t) (Option.some Nat (:tok e))))

;; sharing: a token below the head of a lineage is shared (something was derived from its fork);
;; two active worlds with the same head token (instances of one basis) share it
(a/defn mv-shared-tok [ts :- (=> Nat Nat), e :- MEnt] Prop (= (ts (:tok e)) 1))
(a/defn mv-k-share [s :- MSt] Prop
  (And (forall [u :- Nat] (=> (= ((:act s) u) true) (mv-allE (mv-shared-tok (:ts s)) (mv-tl (:lin ((:fam s) u))))))
       (forall [u :- Nat, v :- Nat, t :- Nat]
         (=> (= ((:act s) u) true) (= ((:act s) v) true) (Not (= u v))
             (= (mv-ht (:lin ((:fam s) u))) (Option.some Nat t)) (= (mv-ht (:lin ((:fam s) v))) (Option.some Nat t))
             (= ((:ts s) t) 1)))))

;; a savepoint basis never runs: it owns no row and has no copy
(a/defn mv-k-bas [s :- MSt] Prop
  (forall [u :- Nat] (=> (= ((:act s) u) true) (= ((:bas s) u) true)
    (And (forall [i :- Nat] (= (MW.fwd ((:fam s) u) i) 0))
         (forall [a :- Nat] (=> (< a (:n s)) (Not (= (:ow ((:h s) a)) u))))))))

;; REFINEMENT: every active world reads exactly its table (the value-copy model)
(a/defn mv-ref [s :- MSt] Prop
  (forall [u :- Nat, i :- Nat] (=> (= ((:act s) u) true) (= (((:dom s) u) i) true)
    (= (mv-res (:h s) (:home s) u ((:fam s) u) i) (Option.some Nat (((:tab s) u) i))))))

(a/defn mv-inv [s :- MSt] Prop
  (And (mv-k-row s) (And (mv-k-fwd s) (And (mv-k-lin s) (And (mv-k-home s)
    (And (mv-k-share s) (And (mv-k-bas s) (mv-ref s))))))))

;; ---------------------------------------------------------------------------
;; Heap variants: a state whose heap keeps every row's id and owner keeps the structural parts

(a/defn mv-same-idow [h :- (=> Nat MRow), h2 :- (=> Nat MRow)] Prop
  (forall [b :- Nat] (And (= (:id (h2 b)) (:id (h b))) (= (:ow (h2 b)) (:ow (h b))))))

;; ---------------------------------------------------------------------------
;; Pruning keeps the invariant (reclamation is safe)

;; RECLAMATION, safety form: after pruning, every version left on a row is covered by a live
;; fork of the row's owner
(a/defn mv-covered [cs :- (List MCell), ts :- (=> Nat Nat), vs :- (List MVer)] Bool
  (match vs nil true (cons v t) (Bool.and (mv-live-in cs ts (:k v) (:m v)) (mv-covered cs ts t))))

(a/defn mv-pruned [s :- MSt, a :- Nat] MRow
  (MRow.mk (:id ((:h s) a)) (:ow ((:h s) a)) (:so ((:h s) a)) (:val ((:h s) a))
           (mv-prune-vs (:cells ((:fam s) (:ow ((:h s) a)))) (:ts s) (:vers ((:h s) a)))))

;; ---------------------------------------------------------------------------
;; A world copies only rows it does not own (a fork reads a parent's copy map before its rows)

(a/defn mv-k-ownfwd [s :- MSt] Prop
  (forall [u :- Nat, j :- Nat] (=> (= ((:act s) u) true) (= (((:dom s) u) j) true) (Not (= (MW.fwd ((:fam s) u) j) 0))
    (Not (= (:ow ((:h s) ((:home s) j))) u)))))

;; ---------------------------------------------------------------------------
;; Fork (`fork-world*`) keeps the invariant

;; the fork's child id and token are fresh: no active lineage names them
(a/defn mv-fresh-for [c :- Nat, t :- Nat, e :- MEnt] Prop
  (And (Not (= (:own e) c)) (Not (= (:tok e) t))))

(a/defn mv-fork-W [s :- MSt, w :- Nat, t :- Nat] MW
  (MW.mk (+ (:ord ((:fam s) w)) 1) (MW.fwd ((:fam s) w)) (:lin ((:fam s) w))
         (List.append (:cells ((:fam s) w)) (List.cons MCell (MCell.mk (:ord ((:fam s) w)) t) (List.nil MCell)))))

(a/defn mv-fork-C [s :- MSt, w :- Nat, t :- Nat] MW
  (MW.mk 0 (fn [x :- Nat] 0)
         (List.cons MEnt (MEnt.mk w (:ord ((:fam s) w)) t (MW.fwd ((:fam s) w))) (:lin ((:fam s) w)))
         (List.nil MCell)))

;; the fork's preconditions: the parent is an active non-basis world, the child id and the token
;; are fresh (no row is owned by the child; no active lineage names the child or the token)
(a/defn mv-fork-pre [s :- MSt, w :- Nat, c :- Nat, t :- Nat] Prop
  (And (= ((:act s) w) true)
       (And (= ((:bas s) w) false)
            (And (= ((:act s) c) false)
                 (And (forall [a :- Nat] (=> (< a (:n s)) (Not (= (:ow ((:h s) a)) c))))
                      (forall [u :- Nat] (=> (= ((:act s) u) true) (mv-allE (mv-fresh-for c t) (:lin ((:fam s) u))))))))))

;; the parent's lineage, read below the child's new entry, is shared after the fork
(a/defn mv-notdead [ts :- (=> Nat Nat), e :- MEnt] Prop (Not (= (ts (:tok e)) 2)))

;; entry e of another active world: if it names the head token of lineage lw, that token is shared
(a/defn mv-wtok-shared [ts :- (=> Nat Nat), lw :- (List MEnt), e :- MEnt] Prop
  (forall [y :- Nat] (=> (= (mv-ht lw) (Option.some Nat y)) (= (:tok e) y) (= (ts y) 1))))

;; ---------------------------------------------------------------------------
;; Savepoint instances (`instance-world*`, S3) keep the invariant

(a/defn mv-notown [c :- Nat, e :- MEnt] Prop (Not (= (:own e) c)))

(a/defn mv-inst-pre [s :- MSt, b :- Nat, c :- Nat] Prop
  (And (= ((:act s) b) true)
       (And (= ((:bas s) b) true)
            (And (= ((:act s) c) false)
                 (And (forall [a :- Nat] (=> (< a (:n s)) (Not (= (:ow ((:h s) a)) c))))
                      (forall [u :- Nat] (=> (= ((:act s) u) true) (mv-allE (mv-notown c) (:lin ((:fam s) u))))))))))

;; ---------------------------------------------------------------------------
;; Every reachable family state satisfies the invariant

;; the operations of a family, each with the preconditions the engine guarantees
(a/inductive MReach [s0 MSt] :in Prop :indices [s MSt]
  (start [s MSt] [e (= s s0)] :where [s])
  (write [s MSt] [w Nat] [i Nat] [y Nat] [r (MReach s0 s)]
         [ha (= ((:act s) w) true)] [hd (= (((:dom s) w) i) true)]
         [hp (Or (= (:ow ((:h s) ((:home s) i))) w) (Not (= (MW.fwd ((:fam s) w) i) 0)))]
         :where [(mv-write s w i y)])
  (copy [s MSt] [w Nat] [i Nat] [v Nat] [r (MReach s0 s)]
        [ha (= ((:act s) w) true)] [hd (= (((:dom s) w) i) true)] [hb (= ((:bas s) w) false)]
        [hno (Not (= (:ow ((:h s) ((:home s) i))) w))] [hf (= (MW.fwd ((:fam s) w) i) 0)]
        [hv (= (mv-res (:h s) (:home s) w ((:fam s) w) i) (Option.some Nat v))]
        :where [(mv-copy s w i v)])
  (create [s MSt] [w Nat] [i Nat] [y Nat] [r (MReach s0 s)]
          [ha (= ((:act s) w) true)] [hb (= ((:bas s) w) false)] [hf (= (MW.fwd ((:fam s) w) i) 0)]
          [hfr (forall [x :- Nat] (=> (= ((:act s) x) true) (= (((:dom s) x) i) false)))]
          :where [(mv-create s w i y)])
  (fork [s MSt] [w Nat] [c Nat] [t Nat] [b Bool] [r (MReach s0 s)] [hp (mv-fork-pre s w c t)]
        :where [(mv-fork s w c t b)])
  (inst [s MSt] [b Nat] [c Nat] [r (MReach s0 s)] [hp (mv-inst-pre s b c)] :where [(mv-inst s b c)])
  (prune [s MSt] [a Nat] [r (MReach s0 s)] :where [(mv-prune s a)])
  (finish [s MSt] [w Nat] [r (MReach s0 s)] [ha (= ((:act s) w) true)] :where [(mv-finish s w)])
  (drop [s MSt] [w Nat] [r (MReach s0 s)] :where [(mv-drop s w)])
  (collect [s MSt] [t Nat] [r (MReach s0 s)]
           [hfr (forall [u :- Nat] (=> (= ((:act s) u) true) (mv-allE (mv-fresh-for u t) (:lin ((:fam s) u)))))]
           :where [(mv-collect s t)]))

(a/defn mv-good [s :- MSt] Prop (And (mv-inv s) (And (mv-k-ownfwd s) (< 0 (:n s)))))

;; the start of a family: one root world 0, no rows (address 0 is reserved: 0 means \"no copy\")
(a/defn mv-init [] MSt
  (MSt.mk (fn [a :- Nat] (MRow.mk 0 0 0 0 (List.nil MVer))) 1 (fn [i :- Nat] 0)
          (fn [w :- Nat] (MW.mk 0 (fn [i :- Nat] 0) (List.nil MEnt) (List.nil MCell)))
          (fn [w :- Nat] (Nat.beq w 0)) (fn [w :- Nat] false) (fn [t :- Nat] 0)
          (fn [w :- Nat] (fn [i :- Nat] false)) (fn [w :- Nat] (fn [i :- Nat] 0))))

;; ===========================================================================
;; OBLIGATION 4: the row monitor protocol (design §2.5, §7; spec answers A4, A5), interleaved
;;
;; One row, its owner and one fork reader at ordinal f < o (the owner's ordinal). Every step is
;; one thread's step; any interleaving is allowed.
;;   owner: o-acq (take the monitor, row stamped before o) | o-fast (row stamped o: no monitor,
;;          the `rv` fast path) | o-pres (under the monitor: `preserve!`) | o-rel | o-tear (an
;;          UNMONITORED partial change of the value: any number, any values) | o-done |
;;          o-prune (under the monitor; serialized with the owner, A4)
;;   reader (`version-of`): r-acq | r-stamp (reads the stamp) | r-copy (reads the value if the
;;          stamp is not newer than f, else the versions: a clone, never the live row) | r-rel
;; The reader's clone is not atomic: the owner may act between r-stamp and r-copy.
;; Claim: the reader's copy is the row's state at its fork, V0.

(a/structure MI [] (so Nat) (val Nat) (vers (List MVer)) (m Nat) (opc Nat) (rpc Nat) (ls Nat) (res (Option Nat)))

(a/defn mi-row [x :- MI] MRow (MRow.mk 0 0 (:so x) (:val x) (:vers x)))

(a/inductive MIReach [cs (List MCell) ts (=> Nat Nat) o Nat f Nat x0 MI] :in Prop :indices [x MI]
  (init [x MI] [e (= x x0)] :where [x])
  (oacq [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 0)] [h2 (= (:m x) 0)] [h3 (< (:so x) o)]
        :where [(MI.mk (:so x) (:val x) (:vers x) 1 1 (:rpc x) (:ls x) (:res x))])
  (ofast [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 0)] [h3 (= (:so x) o)]
         :where [(MI.mk (:so x) (:val x) (:vers x) (:m x) 3 (:rpc x) (:ls x) (:res x))])
  (opres [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 1)]
         :where [(MI.mk o (:val x) (:vers (mv-pres cs ts o (mi-row x))) (:m x) 2 (:rpc x) (:ls x) (:res x))])
  (orel [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 2)]
        :where [(MI.mk (:so x) (:val x) (:vers x) 0 3 (:rpc x) (:ls x) (:res x))])
  (otear [x MI] [z Nat] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 3)]
         :where [(MI.mk (:so x) z (:vers x) (:m x) 3 (:rpc x) (:ls x) (:res x))])
  (odone [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 3)]
         :where [(MI.mk (:so x) (:val x) (:vers x) (:m x) 0 (:rpc x) (:ls x) (:res x))])
  (oprune [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:opc x) 0)] [h2 (= (:m x) 0)]
          :where [(MI.mk (:so x) (:val x) (mv-prune-vs cs ts (:vers x)) (:m x) (:opc x) (:rpc x) (:ls x) (:res x))])
  (racq [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:rpc x) 0)] [h2 (= (:m x) 0)]
        :where [(MI.mk (:so x) (:val x) (:vers x) 2 (:opc x) 1 (:ls x) (:res x))])
  (rstamp [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:rpc x) 1)]
          :where [(MI.mk (:so x) (:val x) (:vers x) (:m x) (:opc x) 2 (:so x) (:res x))])
  (rcopy [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:rpc x) 2)]
         :where [(MI.mk (:so x) (:val x) (:vers x) (:m x) (:opc x) 3 (:ls x)
                        (if (Nat.ble (:ls x) f) (Option.some Nat (:val x)) (mv-look (:vers x) f)))])
  (rrel [x MI] [r (MIReach cs ts o f x0 x)] [h1 (= (:rpc x) 3)]
        :where [(MI.mk (:so x) (:val x) (:vers x) 0 (:opc x) 4 (:ls x) (:res x))]))

;; the protocol invariant over the fields of the state
(a/defn mi-inv-f [o :- Nat, f :- Nat, V0 :- Nat, so :- Nat, val :- Nat, vers :- (List MVer), m :- Nat, opc :- Nat,
                  rpc :- Nat, ls :- Nat, res :- (Option Nat)] Prop
  (And (=> (<= 1 opc) (<= opc 2) (= m 1))                                   ; owner in its critical section
  (And (=> (<= 1 rpc) (<= rpc 3) (= m 2))                                   ; reader in its critical section
  (And (<= so o)
  (And (= (mv-vlt so vers) true)
  (And (=> (<= so f) (And (= val V0) (<= opc 1)))                           ; not restamped: unchanged
  (And (=> (< f so) (= (mv-look vers f) (Option.some Nat V0)))              ; restamped: the version is kept
  (And (=> (<= 2 rpc) (<= rpc 3) (= ls so))                                 ; the stamp the reader saw holds
  (And (=> (<= 3 rpc) (= res (Option.some Nat V0)))                         ; the reader's copy
       (=> (<= 2 opc) (= so o)))))))))))                                     ; the owner changes only restamped rows

(a/defn mi-inv [o :- Nat, f :- Nat, V0 :- Nat, x :- MI] Prop
  (mi-inv-f o f V0 (:so x) (:val x) (:vers x) (:m x) (:opc x) (:rpc x) (:ls x) (:res x)))
