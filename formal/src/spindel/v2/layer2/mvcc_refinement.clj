(ns ^:ansatz/lean spindel.v2.layer2.mvcc-refinement
  "Read correspondence between physical MVCC and the semantic layer-2 cells.
   The representation relates active cells and live publication bases to
   physical slots. Its preservation by pairs of semantic and physical steps
   is a separate obligation."
  (:require [ansatz.core :as a]
            [spindel.v2.state :refer :all]
            [spindel.v2.reach :refer [reach-mem]]
            [spindel.v2.util]
            [spindel.v2.layer2.sys]
            [spindel.v2.layer2.mvcc :refer :all]))

;; The physical table holds row images as opaque Nats and starts with an
;; empty domain. Logical ids reserved for administration do not name images.
(a/defn mv-row-domain [w :- World, i :- Nat] Bool
  (Bool.and (Nat.blt root-scope-id i) (reach-mem i (all-ids w))))

(a/theorem mv-empty-row-domain [i :- Nat] (= (mv-row-domain empty-world i) false)
  (have ids (= (all-ids empty-world) (List.cons Nat root-scope-id (List.nil Nat)))) (rfl)
  (cases h (Nat.beq i root-scope-id))
  (case [true] (rw [(Nat.eq_of_beq_eq_true h)]))
  (case [false]
    (have absent (= (reach-mem i (List.cons Nat root-scope-id (List.nil Nat))) false))
    (rw [reach-mem-cons h])
    (try (rfl))
    (simp only [mv-row-domain ids absent Bool.and_false])))

(a/defn mv-world-rep [s :- MSt, u :- Nat, w :- World, encode :- (=> World Nat Nat)] Prop
  (And (= ((:act s) u) true)
    (forall [i :- Nat]
      (And (= (((:dom s) u) i) (mv-row-domain w i))
           (=> (= (mv-row-domain w i) true) (= (((:tab s) u) i) (encode w i)))))))

(a/theorem mv-initial-world-rep [encode :- (=> World Nat Nat)] (mv-world-rep mv-init 0 empty-world encode)
  (apply And.intro)
  (rfl)
  (intro i)
  (apply And.intro)
  (simp only [mv-init mv-empty-row-domain])
  (intro h) (rw [mv-empty-row-domain] at h) (cases h))

(a/defn mv-system-rep [s :- MSt, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                        cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat), encode :- (=> World Nat Nat)] Prop
  (And (forall [k :- Nat]
        (=> (= (:live (cells k)) true) (= (:complete (cells k)) false)
            (And (= ((:bas s) (cell-slot k)) false)
                 (mv-world-rep s (cell-slot k) (:world (cells k)) encode))))
       (forall [p :- Nat]
        (=> (= (:live (pubs p)) true)
            (And (= ((:bas s) (pub-slot p)) true)
                 (mv-world-rep s (pub-slot p) (:basis (pubs p)) encode))))))

(a/theorem mv-related-world-read [s :- MSt, u :- Nat, w :- World, encode :- (=> World Nat Nat), i :- Nat]
  (=> (MReach mv-init s) (mv-world-rep s u w encode) (= (mv-row-domain w i) true)
      (= (mv-res (:h s) (:home s) u ((:fam s) u) i) (Option.some Nat (encode w i))))
  (intros hr rep hrow)
  (have hd := (Eq.trans (And.left ((And.right rep) i)) hrow))
  (rw [(mv-refinement s u i hr (And.left rep) hd) ((And.right ((And.right rep) i)) hrow)]))

(a/theorem mv-related-cell-read [s :- MSt, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                                cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat),
                                encode :- (=> World Nat Nat), k :- Nat, i :- Nat]
  (=> (MReach mv-init s) (mv-system-rep s cells pubs cell-slot pub-slot encode)
      (= (:live (cells k)) true) (= (:complete (cells k)) false)
      (= (mv-row-domain (:world (cells k)) i) true)
      (= (mv-res (:h s) (:home s) (cell-slot k) ((:fam s) (cell-slot k)) i)
         (Option.some Nat (encode (:world (cells k)) i))))
  (intros hr rep live incomplete hrow)
  (exact (mv-related-world-read s (cell-slot k) (:world (cells k)) encode i hr
           (And.right ((And.left rep) k live incomplete)) hrow)))

(a/theorem mv-related-publication-read [s :- MSt, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                                       cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat),
                                       encode :- (=> World Nat Nat), p :- Nat, i :- Nat]
  (=> (MReach mv-init s) (mv-system-rep s cells pubs cell-slot pub-slot encode)
      (= (:live (pubs p)) true) (= (mv-row-domain (:basis (pubs p)) i) true)
      (= (mv-res (:h s) (:home s) (pub-slot p) ((:fam s) (pub-slot p)) i)
         (Option.some Nat (encode (:basis (pubs p)) i))))
  (intros hr rep live hrow)
  (exact (mv-related-world-read s (pub-slot p) (:basis (pubs p)) encode i hr
           (And.right ((And.right rep) p live)) hrow)))

(a/theorem mv-related-system-prune [s :- MSt, a :- Nat, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                                    cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat), encode :- (=> World Nat Nat)]
  (=> (mv-system-rep s cells pubs cell-slot pub-slot encode)
      (mv-system-rep (mv-prune s a) cells pubs cell-slot pub-slot encode))
  (intro rep) (exact rep))

(a/theorem mv-related-fork-copy [s :- MSt, u :- Nat, child :- Nat, token :- Nat, basis :- Bool,
                                w :- World, encode :- (=> World Nat Nat)]
  (=> (mv-world-rep s u w encode) (mv-world-rep (mv-fork s u child token basis) child w encode))
  (intro rep)
  (have copied := (mv-fork-child s u child token basis))
  (apply (And.intro (And.left copied)))
  (intro i)
  (have tables := (And.right (And.right copied)))
  (rw [(And.left tables) (And.right tables)])
  (exact ((And.right rep) i)))

(a/defn mv-cell-slot-unshared [cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                              cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat), k :- Nat] Prop
  (And (forall [j :- Nat] (=> (= (Nat.beq j k) false) (= (:live (cells j)) true) (= (:complete (cells j)) false)
                               (= (Nat.beq (cell-slot j) (cell-slot k)) false)))
       (forall [p :- Nat] (=> (= (:live (pubs p)) true) (= (Nat.beq (pub-slot p) (cell-slot k)) false)))))

(a/theorem mv-related-world-drop-other [s :- MSt, slot :- Nat, removed :- Nat,
                                        w :- World, encode :- (=> World Nat Nat)]
  (=> (= (Nat.beq slot removed) false) (mv-world-rep s slot w encode)
      (mv-world-rep (mv-drop s removed) slot w encode))
  (intros distinct rep)
  (apply And.intro)
  (change (= ((mv-upd (:act s) removed false) slot) true))
  (simp only [mv-upd distinct])
  (exact (And.left rep))
  (exact (And.right rep)))

(a/theorem mv-related-cell-deactivated [s :- MSt, cells :- (=> Nat Cell), cells2 :- (=> Nat Cell),
                                        pubs :- (=> Nat Pub), cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat),
                                        encode :- (=> World Nat Nat), k :- Nat]
  (=> (mv-system-rep s cells pubs cell-slot pub-slot encode)
      (mv-cell-slot-unshared cells pubs cell-slot pub-slot k)
      (forall [j :- Nat] (=> (= (Nat.beq j k) false) (= (cells2 j) (cells j))))
      (Or (= (:live (cells2 k)) false) (= (:complete (cells2 k)) true))
      (mv-system-rep (mv-drop s (cell-slot k)) cells2 pubs cell-slot pub-slot encode))
  (intros rep distinct same inactive)
  (apply And.intro)
  (intros j live incomplete)
  (cases eq (Nat.beq j k))
  (case [true]
    (have id := (Nat.eq_of_beq_eq_true eq))
    (rw [id] at live incomplete)
    (cases inactive)
    (case [inl gone] (rw [gone] at live) (cases live))
    (case [inr done] (rw [done] at incomplete) (cases incomplete)))
  (case [false]
    (have cell := (same j eq))
    (rw [cell] at live incomplete)
    (rw [cell])
    (have old := ((And.left rep) j live incomplete))
    (exact (And.intro (And.left old)
             (mv-related-world-drop-other s (cell-slot j) (cell-slot k) (:world (cells j)) encode
               ((And.left distinct) j eq live incomplete) (And.right old)))))
  (intros p live)
  (have old := ((And.right rep) p live))
  (exact (And.intro (And.left old)
           (mv-related-world-drop-other s (pub-slot p) (cell-slot k) (:basis (pubs p)) encode
             ((And.right distinct) p live) (And.right old)))))

(a/theorem mv-related-system-drop [s :- MSt, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                                   cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat),
                                   encode :- (=> World Nat Nat), k :- Nat]
  (=> (mv-system-rep s cells pubs cell-slot pub-slot encode)
      (mv-cell-slot-unshared cells pubs cell-slot pub-slot k)
      (mv-system-rep (mv-drop s (cell-slot k)) (sys-drop cells k) pubs cell-slot pub-slot encode))
  (intros rep separated)
  (apply (mv-related-cell-deactivated s cells (sys-drop cells k) pubs cell-slot pub-slot encode k rep separated))
  (intros j other) (simp only [sys-drop fupd other])
  (apply Or.inl)
  (simp only [sys-drop fupd-same drop-cell]))

(a/theorem mv-related-system-finish [s :- MSt, cells :- (=> Nat Cell), pubs :- (=> Nat Pub),
                                     cell-slot :- (=> Nat Nat), pub-slot :- (=> Nat Nat),
                                     encode :- (=> World Nat Nat), k :- Nat]
  (=> (mv-system-rep s cells pubs cell-slot pub-slot encode)
      (mv-cell-slot-unshared cells pubs cell-slot pub-slot k)
      (= (complete-ready cells k) true)
      (mv-system-rep (mv-finish s (cell-slot k)) (sys-complete cells k) pubs cell-slot pub-slot encode))
  (intros rep separated ready)
  (change (mv-system-rep (mv-drop s (cell-slot k)) (sys-complete cells k) pubs cell-slot pub-slot encode))
  (apply (mv-related-cell-deactivated s cells (sys-complete cells k) pubs cell-slot pub-slot encode k rep separated))
  (intros j other) (simp only [sys-complete ready fupd other])
  (apply Or.inr)
  (simp only [sys-complete ready fupd-same complete-cell]))
