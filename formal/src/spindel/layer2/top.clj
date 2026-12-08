(ns ^:ansatz/lean spindel.layer2.top
  "Definitions only: the executable part of this namespace. Its theorems, and the
  description of what they establish, are in spindel.proof.layer2.top."
  (:require [ansatz.core :as a]
            [spindel.state :refer :all]
            [spindel.step :refer :all]
            [spindel.engine :refer :all]
            [spindel.top :refer [inv]]
            [spindel.layer2.sys :refer :all]))

;; ===========================================================================
;; Layer 2: a system of worlds (spindel.layer2.sys)
;; ===========================================================================

;; the system invariant: every live world and every live publication's basis satisfies inv; completion
;; soundness; every live world quiet-compatible (and every live basis); host joins well formed
(a/defn sysinv [cells :- (=> Nat Cell), pubs :- (=> Nat Pub)] Prop
  (And (sinv cells) (And (pinv pubs) (And (cinv cells) (And (qsinv cells) (And (qpinv pubs) (jinv cells)))))))

;; the systems reachable from an initial one (live cells are root worlds: parent 0, allocated, holding the empty
;; world, none complete, no join; no live publication; cell index 0 reserved: allocated, not live, its own parent)
;; by the operations of spindel.layer2.sys, each with the premises its theorems take: a fork, fork effect or
;; instance takes an id no cell has accepted, at a cell index never allocated (`used` false), from a live cell (a
;; live publication); a fork or fork effect is from a world that is not released (spec §8.1 F7, refusal at item
;; time; the engine refuses the host fork of a released world, and a release cancels every run, so no `(fork)`
;; effect follows it); a publication is made from a live cell, at a publication index never used; a disown is of a
;; cell that is not complete. `owner-world` of a fork or instance is the owning world's cell index (`Cell.owner`),
;; not a scope. A fork effect takes no owner: its child is owned by the forking world `k` by construction
;; (`fork-effect-cell`), as the engine's `(fork)` effect calls `own-child!` in the forking world.
;; A host item's `step` goes through `sys-item`: a `release-world` of an unborn cell is its E4 release
;; (`sys-release-unborn`), never T21 and its sweep, as the engine takes E4 while W-UNBORN; the fire of an unborn
;; cell's pending savepoint is refused there (only `activate` fires it, with the birth).
(a/inductive SysReach [] :in Prop :indices [cells (=> Nat Cell) pubs (=> Nat Pub)]
  (init [cells (=> Nat Cell)] [pubs (=> Nat Pub)]
        [h0 (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:world (cells k)) empty-world)))]
        [hc (forall [k :- Nat] (= (:complete (cells k)) false))]
        [hj (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:joins (cells k)) (List.nil Join))))]
        [hp (forall [p :- Nat] (= (:live (pubs p)) false))]
        [hr0 (forall [k :- Nat] (= (:rpend (cells k)) false))]
        [hm0 (forall [k :- Nat] (= (:mergeable (cells k)) false))]
        [hu0 (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:used (cells k)) true)))]
        [hroot (forall [k :- Nat] (=> (= (:live (cells k)) true) (= (:parent (cells k)) 0)))]
        [hz0 (= (:used (cells 0)) true)] [hl0 (= (:live (cells 0)) false)] [hp0 (= (:parent (cells 0)) 0)]
        :where [cells pubs])
  (step [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [it Item] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-item cells k it) pubs])
  (fork [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [m Nat] [owner-world Nat] [mergeable Bool] [r (SysReach cells pubs)] [hl (= (:live (cells k)) true)] [hf (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true))] [hr0 (= (:rpend (cells k)) false)] [hnr (= (:released (:world (cells k))) false)] [hn (= (:used (cells m)) false)] :where [(sys-fork cells k m owner-world mergeable) pubs])
  (wake [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-wake cells k) pubs])
  (accept [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [m Nat] [r (SysReach cells pubs)]  :where [(sys-accept cells k m) pubs])
  (complete [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)]  :where [(sys-complete cells k) pubs])
  (drop [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)]  :where [(sys-drop cells k) pubs])
  (fork-effect [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [m Nat] [st Nat] [kont Nat] [v Nat] [r (SysReach cells pubs)] [hl (= (:live (cells k)) true)] [hf (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true))] [hr0 (= (:rpend (cells k)) false)] [hnr (= (:released (:world (cells k))) false)] [hn (= (:used (cells m)) false)] :where [(sys-fork-effect-g cells k m st kont v) pubs])
  (publish [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [p Nat] [st Nat] [kont Nat] [fresh Nat] [r (SysReach cells pubs)] [hl (= (:live (cells k)) true)] [hr0 (= (:rpend (cells k)) false)] [hpu (= (:used (pubs p)) false)] :where [(sys-publish cells k st kont fresh) (pubs-publish cells pubs k p st kont fresh)])
  (resume [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [p Nat] [v Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells (:cell (pubs p)))) false)] :where [(sys-resume cells pubs p v) pubs])
  (instantiate [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [p Nat] [m Nat] [owner-world Nat] [r (SysReach cells pubs)] [hlp (= (:live (pubs p)) true)] [hf (forall [j :- Nat] (= (tbl-all (nat-ne m) (:kids (cells j))) true))] [hn (= (:used (cells m)) false)] :where [(sys-instantiate-g cells pubs p m owner-world) pubs])
  (activate [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [m Nat] [v Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells m)) false)] :where [(sys-activate cells m v) pubs])
  (abandon [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [p Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells (:cell (pubs p)))) false)] :where [(sys-abandon cells pubs p) pubs])
  (dispose [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [p Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells (:cell (pubs p)))) false)] :where [(sys-abandon cells pubs p) (pubs-dispose pubs p)])
  (merge [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [m Nat] [rv (=> Nat Nat Nat Nat (Option Nat))] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] [hr1 (= (:rpend (cells m)) false)] :where [(sys-merge cells k m rv) pubs])
  (merge-release [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [m Nat] [rv (=> Nat Nat Nat Nat (Option Nat))] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] [hr1 (= (:rpend (cells m)) false)] :where [(sys-merge-release cells k m rv) pubs])
  (seal [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-seal cells k) pubs])
  (idle-release [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [m Nat] [r (SysReach cells pubs)]  :where [(sys-idle-release cells m) pubs])
  (release-unborn [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-release-unborn cells k) pubs])
  (join [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [t TaskHandle] [r (SysReach cells pubs)]  :where [(sys-join cells k t) pubs])
  (deliver [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)]  :where [(sys-deliver cells k) pubs])
  (withdraw [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [x Nat] [r (SysReach cells pubs)]  :where [(sys-withdraw cells k x) pubs])
  (reown [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [m Nat] [k Nat] [worlds (List Nat)]
         [all (family-enumerated cells worlds)] [ok (= (owner-installable cells m k worlds) true)] [r (SysReach cells pubs)]  :where [(sys-reown cells m k) pubs])
  (xfer-reserve [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [m Nat] [k2 Nat] [n (List Nat)] [all (family-enumerated cells n)] [r (SysReach cells pubs)]  :where [(sys-xfer-reserve cells m k2 n) pubs])
  (unseal [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-unseal cells k) pubs])
  (own [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [s Nat] [m Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-own cells k s m) pubs])
  (owned-done [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [s Nat] [c Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-owned-done cells k s c) pubs])
  (drain [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)] [hr0 (= (:rpend (cells k)) false)] :where [(sys-drain cells k) pubs])
  (disown [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [m Nat] [r (SysReach cells pubs)] [hk (= (:complete (cells k)) false)] :where [(sys-disown cells k m) pubs])
  (xfer-move [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [m Nat] [k2 Nat] [worlds (List Nat)]
             [all (family-enumerated cells worlds)] [r (SysReach cells pubs)]  :where [(sys-xfer-move cells m k2 worlds) pubs])
  (retire [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [v Nat] [r (SysReach cells pubs)]  :where [(sys-retire cells k v) pubs])
  (skip [cells (=> Nat Cell)] [pubs (=> Nat Pub)] [k Nat] [r (SysReach cells pubs)]  :where [(sys-skip cells k) pubs]))
