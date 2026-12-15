(ns ^:ansatz/lean spindel.traversal
  "One demand episode. A cursor denotes the entire source state, including
   any world context. A reply carries its successor and an opaque observation.
   Callbacks return a value or an explicit failure. Parking ends this episode."
  (:require [ansatz.core :as a]))

(a/load-init!)

(a/inductive PullReply []
  (row [value Nat]) (parked [key Nat]) (failed [error Nat]) (ended))
(a/structure Pull [] (reply PullReply) (cursor Nat) (event Nat))
(a/structure Walk []
  (cursor Nat) (quota Nat) (stop (Option PullReply))
  (history (List Pull)) (output (List Nat)))

;; Both logs are newest first. Record rejected rows and terminal pulls too.
(a/defn walk-record [w :- Walk, p :- Pull] Walk
  (Walk.mk (:cursor p) (:quota w) (:stop w)
           (List.cons Pull p (:history w)) (:output w)))
(a/defn walk-stop [w :- Walk, cause :- PullReply] Walk
  (Walk.mk (:cursor w) (:quota w) (Option.some PullReply cause) (:history w) (:output w)))
(a/defn walk-emit [w :- Walk, x :- Nat] Walk
  (Walk.mk (:cursor w) (- (:quota w) 1) (:stop w) (:history w)
           (List.cons Nat x (:output w))))

(a/defn walk-filter [keep :- (=> Nat Bool), x :- Nat] (Option Nat)
  (if (keep x) (Option.some Nat x) (Option.none Nat)))
(a/defn walk-map [f :- (=> Nat Nat), x :- (Option Nat)] (Option Nat)
  (match x none (Option.none Nat) (some y) (Option.some Nat (f y))))
(a/defn staged-row [keep :- (=> Nat Bool), f :- (=> Nat Nat), w :- Walk, x :- Nat] Walk
  (match (walk-map f (walk-filter keep x)) none w (some y) (walk-emit w y)))
(a/defn direct-row [keep :- (=> Nat Bool), f :- (=> Nat Nat), w :- Walk, x :- Nat] Walk
  (if (keep x) (walk-emit w (f x)) w))

(a/defn walk-step [pull :- (=> Nat Pull), rowfn :- (=> Walk Nat Walk), w :- Walk] Walk
  (match (:stop w)
    (some cause) w
    none
    (if (Nat.beq (:quota w) 0) w
      (let [p (pull (:cursor w)) r (walk-record w p)]
        (match (:reply p)
          (row x) (rowfn r x)
          (parked k) (walk-stop r (PullReply.parked k))
          (failed e) (walk-stop r (PullReply.failed e))
          ended (walk-stop r PullReply.ended))))))

;; Fuel bounds attempts even for infinite, entirely rejected inputs.
(a/defn walk-run [step :- (=> Walk Walk), fuel :- (List Nat), w :- Walk] Walk
  (match fuel nil w (cons h t) (walk-run step t (step w))))
(a/defn walk-groups [step :- (=> Walk Walk), groups :- (List (List Nat)), w :- Walk] Walk
  (match groups nil w (cons h t) (walk-groups step t (walk-run step h w))))
(a/defn walk-flatten [groups :- (List (List Nat))] (List Nat)
  (match groups nil (List.nil Nat) (cons h t) (List.append Nat h (walk-flatten t))))

;; One partial predicate followed by one partial projection. The error token
;; identifies the failure. Neither stage can suspend or observe the world.
(a/inductive Decision [] (skip) (pass) (reject [err Nat]))
(a/inductive Mapped [] (value [y Nat]) (error [err Nat]))
(a/inductive Selection [] (miss) (hit [x Nat]) (fault [err Nat]))

(a/defn partial-select [p :- (=> Nat Decision), x :- Nat] Selection
  (match (p x)
    (skip) Selection.miss
    (pass) (Selection.hit x)
    (reject e) (Selection.fault e)))
(a/defn partial-map [f :- (=> Nat Mapped), s :- Selection] Selection
  (match s
    (miss) Selection.miss
    (fault e) (Selection.fault e)
    (hit x) (match (f x) (value y) (Selection.hit y) (error e) (Selection.fault e))))
(a/defn staged-partial [p :- (=> Nat Decision), f :- (=> Nat Mapped), w :- Walk, x :- Nat] Walk
  (match (partial-map f (partial-select p x))
    (miss) w
    (fault e) (walk-stop w (PullReply.failed e))
    (hit y) (walk-emit w y)))
(a/defn direct-partial [p :- (=> Nat Decision), f :- (=> Nat Mapped), w :- Walk, x :- Nat] Walk
  (match (p x)
    (skip) w
    (reject e) (walk-stop w (PullReply.failed e))
    (pass) (match (f x)
             (value y) (walk-emit w y)
             (error e) (walk-stop w (PullReply.failed e)))))

;; One page of selection outcomes. Each Nat token names a private builder
;; state. Only its immutable view can escape the page. Output is newest first,
;; like Walk.output. A fault discards the page without exposing a prefix.
(a/inductive PageResult [] (saved [xs (List Nat)]) (aborted [err Nat]))

(a/defn persistent-page [rows :- (List Selection), xs :- (List Nat)] PageResult
  (match rows
    nil (PageResult.saved xs)
    (cons h t)
    (match h
      miss (persistent-page t xs)
      (hit y) (persistent-page t (List.cons Nat y xs))
      (fault e) (PageResult.aborted e))))

(a/defn private-page [view :- (=> Nat (List Nat)), push :- (=> Nat Nat Nat),
                      rows :- (List Selection), b :- Nat] PageResult
  (match rows
    nil (PageResult.saved (view b))
    (cons h t)
    (match h
      miss (private-page view push t b)
      (hit y) (private-page view push t (push b y))
      (fault e) (PageResult.aborted e))))

;; At a failed terminal fold, the ordinary reader owns an accumulator
;; and a cached link. The batched reader saves only the failing boundary.
(a/inductive FoldReply [] (advance [a Nat]) (finish [a Nat]) (retry))
(a/inductive FoldMark []
  (ready [a Nat] [cursor Nat]) (done [a Nat])
  (pending [a Nat] [x Nat] [cursor Nat]) (sticky [err Nat]))

(a/defn read-link [rf :- (=> Nat Nat FoldReply), a :- Nat, x :- Nat, tail :- Nat] FoldMark
  (match (rf a x)
    (advance b) (FoldMark.ready b tail)
    (finish b) (FoldMark.done b)
    retry (FoldMark.pending a x tail)))

(a/defn resume-fold [rf :- (=> Nat Nat FoldReply), m :- FoldMark] FoldMark
  (match m
    (pending a x tail)
    (match (rf a x)
      (advance b) (FoldMark.ready b tail)
      (finish b) (FoldMark.done b)
      retry m)
    (sticky e) m
    (ready a cursor) m
    (done a) m))
