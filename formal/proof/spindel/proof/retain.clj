(ns ^:ansatz/lean spindel.proof.retain
  "The theorems about spindel.retain, whose definitions stay in spindel.retain
  (which loads no proof)."
  (:require [ansatz.core :as a]
            [spindel.retain :refer :all]
            [spindel.edits]
            [spindel.proof.edits]
            [spindel.reach :refer :all]
            [spindel.proof.reach :refer :all]
            [spindel.state :refer :all]
            [spindel.proof.state :refer :all]))

;; ---------------------------------------------------------------------------
;; Generic lemmas: one membership function, filtered tables (keep), gather/scan/any

(a/theorem reach-mem-nat-mem [x :- Nat, xs :- (List Nat)]
  (= (reach-mem x xs) (nat-mem x xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [reach-mem nat-mem])
  (simp only [reach-mem nat-mem (beq-comm x h) ih]))

(a/theorem keep-find-in [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), y :- Nat, xs :- (List A)]
  (=> (= (K y) true) (= (tbl-find idf y (tbl-keep K idf xs)) (tbl-find idf y xs)))
  (intro hk)
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-find tbl-keep])
  (cases hb (Nat.beq (idf h) y))
  (case [false] (cases hh (K (idf h))) (all_goals (simp [tbl-keep tbl-find hh hb ih])))
  (case [true]
    (have he (= (idf h) y)) (exact (Nat.eq_of_beq_eq_true hb))
    (have hh (= (K (idf h)) true)) (rw [he]) (exact hk)
    (simp [tbl-keep tbl-find hh hb])))

(a/theorem keep-find-out [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), y :- Nat, xs :- (List A)]
  (=> (= (K y) false) (= (tbl-find idf y (tbl-keep K idf xs)) (Option.none A)))
  (intro hk)
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-find tbl-keep])
  (cases hh (K (idf h)))
  (case [false] (simp [tbl-keep hh ih]))
  (case [true]
    (cases hb (Nat.beq (idf h) y))
    (case [false] (simp [tbl-keep tbl-find hh hb ih]))
    (case [true]
      (have he (= (idf h) y)) (exact (Nat.eq_of_beq_eq_true hb))
      (rw [he] at hh) (rw [hh] at hk) (simp at hk))))

(a/theorem guard-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), g :- (=> A Bool), y :- Nat, xs :- (List A)]
  (=> (=> (= (opt-test g (tbl-find idf y xs)) true) (= (K y) true))
      (= (opt-test g (tbl-find idf y (tbl-keep K idf xs))) (opt-test g (tbl-find idf y xs))))
  (intro h)
  (cases hk (K y))
  (case [true] (exact (congrArg (opt-test g) (keep-find-in A K idf y xs hk))))
  (case [false]
    (have he := (keep-find-out A K idf y xs hk))
    (simp only [he])
    (cases ho (opt-test g (tbl-find idf y xs)))
    (case [false] (simp [opt-test]))
    (case [true] (have hc := (h ho)) (rw [hk] at hc) (simp at hc))))

(a/theorem gather-mem [A :- Type, p :- (=> A Bool), f :- (=> A (List Nat)), r :- A, y :- Nat, xs :- (List A)]
  (=> (List.Mem r xs) (= (p r) true) (= (reach-mem y (f r)) true)
      (= (reach-mem y (tbl-gather p f xs)) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hm) (cases hm)
  (intros hm hp hy)
  (cases hm)
  (simp [tbl-gather hp reach-mem-append reach-mem-app hy])
  (rename_i hm2)
  (have ih2 := (ih hm2 hp hy))
  (cases hph (p h))
  (all_goals (simp [tbl-gather hph reach-mem-append reach-mem-app ih2])))

(a/theorem gather-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), p :- (=> A Bool), p2 :- (=> A Bool),
                        f :- (=> A (List Nat)), f2 :- (=> A (List Nat)), xs :- (List A)]
  (=> (forall [r :- A] (=> (List.Mem r xs) (= (p r) true) (= (K (idf r)) true)))
      (forall [r :- A] (=> (List.Mem r xs) (= (K (idf r)) true) (= (p2 r) (p r))))
      (forall [r :- A] (=> (List.Mem r xs) (= (p r) true) (= (f2 r) (f r))))
      (= (tbl-gather p2 f2 (tbl-keep K idf xs)) (tbl-gather p f xs)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros h1 h2 h3) (simp [tbl-keep tbl-gather])
  (intros h1 h2 h3)
  (have ih2 (= (tbl-gather p2 f2 (tbl-keep K idf t)) (tbl-gather p f t)))
  (apply ih)
  (intros r hr hp) (exact (h1 r (List.Mem.tail h hr) hp))
  (intros r hr hk) (exact (h2 r (List.Mem.tail h hr) hk))
  (intros r hr hp) (exact (h3 r (List.Mem.tail h hr) hp))
  (cases hp (p h))
  (case [false]
    (cases hk (K (idf h)))
    (case [false] (simp [tbl-keep tbl-gather hk hp ih2]))
    (case [true]
      (have hp2 (= (p2 h) (p h))) (exact (h2 h (List.Mem.head t) hk))
      (rw [hp] at hp2)
      (simp [tbl-keep tbl-gather hk hp hp2 ih2])))
  (case [true]
    (have hk (= (K (idf h)) true)) (exact (h1 h (List.Mem.head t) hp))
    (have hp2 (= (p2 h) (p h))) (exact (h2 h (List.Mem.head t) hk))
    (rw [hp] at hp2)
    (have hf (= (f2 h) (f h))) (exact (h3 h (List.Mem.head t) hp))
    (simp [tbl-keep tbl-gather hk hp hp2 hf ih2])))

(a/theorem scan-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), p :- (=> A Bool), p2 :- (=> A Bool), xs :- (List A)]
  (=> (forall [r :- A] (=> (List.Mem r xs) (= (p r) true) (= (K (idf r)) true)))
      (forall [r :- A] (=> (List.Mem r xs) (= (K (idf r)) true) (= (p2 r) (p r))))
      (= (tbl-scan idf p2 (tbl-keep K idf xs)) (tbl-scan idf p xs)))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intros h1 h2) (simp [tbl-keep tbl-scan])
  (intros h1 h2)
  (have ih2 (= (tbl-scan idf p2 (tbl-keep K idf t)) (tbl-scan idf p t)))
  (apply ih)
  (intros r hr hp) (exact (h1 r (List.Mem.tail h hr) hp))
  (intros r hr hk) (exact (h2 r (List.Mem.tail h hr) hk))
  (cases hp (p h))
  (case [false]
    (cases hk (K (idf h)))
    (case [false] (simp [tbl-keep tbl-scan hk hp ih2]))
    (case [true]
      (have hp2 (= (p2 h) (p h))) (exact (h2 h (List.Mem.head t) hk))
      (rw [hp] at hp2)
      (simp [tbl-keep tbl-scan hk hp hp2 ih2])))
  (case [true]
    (have hk (= (K (idf h)) true)) (exact (h1 h (List.Mem.head t) hp))
    (have hp2 (= (p2 h) (p h))) (exact (h2 h (List.Mem.head t) hk))
    (rw [hp] at hp2)
    (simp [tbl-keep tbl-scan hk hp hp2 ih2])))

(a/theorem scan-mem [A :- Type, idf :- (=> A Nat), p :- (=> A Bool), r :- A, xs :- (List A)]
  (=> (List.Mem r xs) (= (p r) true) (= (reach-mem (idf r) (tbl-scan idf p xs)) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hm) (cases hm)
  (intros hm hp)
  (cases hm)
  (simp [tbl-scan hp reach-mem-cons Nat.beq_refl])
  (rename_i hm2)
  (have ih2 := (ih hm2 hp))
  (cases hph (p h))
  (all_goals (simp [tbl-scan hph reach-mem-cons ih2])))

(a/theorem any-keep-id [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), p :- (=> A Bool), y :- Nat, xs :- (List A)]
  (=> (forall [r :- A] (=> (= (p r) true) (= (idf r) y)))
      (= (tbl-any p (tbl-keep K idf xs)) (Bool.and (K y) (tbl-any p xs))))
  (intro hid)
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-keep tbl-any])
  (cases hp (p h))
  (case [false] (cases hk (K (idf h))) (all_goals (simp [tbl-keep tbl-any hk hp ih])))
  (case [true]
    (have he (= (idf h) y)) (exact (hid h hp))
    (cases hk (K y))
    (case [true] (have hk2 (= (K (idf h)) true)) (rw [he]) (exact hk)
      (simp [tbl-keep tbl-any hk hk2 hp]))
    (case [false] (have hk2 (= (K (idf h)) false)) (rw [he]) (exact hk)
      (simp [tbl-keep tbl-any hk hk2 hp ih]))))

(a/theorem keep-keep [A :- Type, K :- (=> Nat Bool), K2 :- (=> Nat Bool), idf :- (=> A Nat), xs :- (List A)]
  (=> (forall [y :- Nat] (=> (= (K y) true) (= (K2 y) true)))
      (= (tbl-keep K2 idf (tbl-keep K idf xs)) (tbl-keep K idf xs)))
  (intro hk)
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-keep])
  (cases h1 (K (idf h)))
  (case [false] (simp [tbl-keep h1 ih]))
  (case [true] (simp [tbl-keep h1 (hk (idf h) h1) ih])))

(a/theorem keep-all-ids [A :- Type, K :- (=> Nat Bool), P :- (=> Nat Bool), idf :- (=> A Nat), xs :- (List A)]
  (=> (forall [y :- Nat] (=> (= (K y) true) (= (P y) true)))
      (= (tbl-all P (tbl-ids idf (tbl-keep K idf xs))) true))
  (intro hk)
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (simp [tbl-keep tbl-ids tbl-all])
  (cases h1 (K (idf h)))
  (case [false] (simp [tbl-keep h1 ih]))
  (case [true] (simp [tbl-keep tbl-ids tbl-all h1 (hk (idf h) h1) ih])))

(a/theorem gather-id-keep [A :- Type, K :- (=> Nat Bool), idf :- (=> A Nat), x :- Nat,
                           f :- (=> A (List Nat)), f2 :- (=> A (List Nat)), xs :- (List A)]
  (=> (= (K x) true)
      (forall [r :- A] (=> (List.Mem r xs) (= (idf r) x) (= (f2 r) (f r))))
      (= (tbl-gather (id-is idf x) f2 (tbl-keep K idf xs)) (tbl-gather (id-is idf x) f xs)))
  (intro hx hf)
  (apply gather-keep)
  (intro r hr hp)
  (have he (= (idf r) x)) (exact (Nat.eq_of_beq_eq_true hp))
  (rw [he]) (exact hx)
  (intro r hr hk) (rfl)
  (intro r hr hp)
  (exact (hf r hr (Nat.eq_of_beq_eq_true hp))))


;; ---------------------------------------------------------------------------
;; The filtered world: projections; membership in a row contribution

(defmacro ^:private deffw [field idf]
  `(a/theorem ~(symbol (str "fw-" field)) [~'K :- (~'=> ~'Nat ~'Bool), ~'w :- ~'World]
     (~'= (~(keyword field) (~'filter-world ~'K ~'w)) (~'tbl-keep ~'K ~idf (~(keyword field) ~'w)))
     (~'rfl)))
(deffw scopes scope-id) (deffw comps comp-id) (deffw tasks task-id) (deffw runs run-id)
(deffw sources source-id) (deffw edges edge-id) (deffw acts act-id) (deffw res resource-id)
(deffw pubs pub-id) (deffw forks fork-id)

(defmacro ^:private deffw-same [field type]
  `(a/theorem ~(symbol (str "fw-" field)) [~'K :- (~'=> ~'Nat ~'Bool), ~'w :- ~'World]
     (~'= (~(keyword field) (~'filter-world ~'K ~'w)) (~(keyword field) ~'w))
     (~'rfl)))
(deffw-same cleanup x) (deffw-same pins x) (deffw-same pending-act x) (deffw-same released x) (deffw-same next-id x)
(deffw-same base x) (deffw-same winding x) (deffw-same ev x)
;; §4.3: the filter keeps exactly the kept routers, so their contributions (roots) are the same
(a/theorem fw-routers [K :- (=> Nat Bool), w :- World]
  (= (:routers (filter-world K w)) (tbl-filter (router-kept (:base w)) (:routers w))) (rfl))
(a/theorem gather-filter-same [A :- Type, p :- (=> A Bool), f :- (=> A (List Nat)), xs :- (List A)]
  (= (tbl-gather p f (tbl-filter p xs)) (tbl-gather p f xs))
  (induction xs)
  (case [nil] (simp only [tbl-filter tbl-gather]))
  (case [cons h t ih]
    (cases hp (p h))
    (case [false] (simp only [tbl-filter tbl-gather hp]) (exact ih))
    (case [true] (simp only [tbl-filter tbl-gather hp ih]))))
(a/theorem router-roots-filter [w :- World, K :- (=> Nat Bool)]
  (= (router-roots (filter-world K w)) (router-roots w))
  (simp only [router-roots fw-routers fw-base]) (exact (gather-filter-same RouterRow _ router-contrib (:routers w))))

;; membership in a row's contribution is membership in retain-succ of its id
(defmacro ^:private defsucc-of [table row field idf contrib]
  (let [app (if (symbol? contrib) (list contrib 'r) (concat contrib ['r]))]
    `(a/theorem ~(symbol (str "succ-of-" table)) [~'w :- ~'World, ~'r :- ~row, ~'y :- ~'Nat]
       (~'=> (~'List.Mem ~'r (~(keyword field) ~'w)) (~'= (~'reach-mem ~'y ~app) ~'true)
             (~'= (~'reach-mem ~'y (~'retain-succ ~'w (~idf ~'r))) ~'true))
       (~'intro ~'hs ~'hy)
       (~'have ~'hp (~'= (~'id-is ~idf (~idf ~'r) ~'r) ~'true)) (~'exact (~'Nat.beq_refl (~idf ~'r)))
       (~'have ~'hg ~':= (~'gather-mem ~row (~'id-is ~idf (~idf ~'r)) ~contrib ~'r ~'y (~(keyword field) ~'w) ~'hs ~'hp ~'hy))
       (~'simp [~'retain-succ ~'reach-mem-append ~'reach-mem-app ~'hg]))))

(defsucc-of scope ScopeRow scopes scope-id (scope-contrib w))
(defsucc-of comp CompRow comps comp-id (comp-contrib w))
(defsucc-of task TaskRow tasks task-id task-contrib)
(defsucc-of run RunRow runs run-id (run-contrib w))
(defsucc-of act ActRow acts act-id act-contrib)
(defsucc-of edge EdgeRow edges edge-id edge-contrib)
(defsucc-of res ResRow res resource-id res-contrib)


;; ---------------------------------------------------------------------------
;; Agreement: on a node of a succ-closed L inside K, retain-succ of the filtered world
;; is retain-succ of the world. Every scan only returns successors (in L, so kept); every
;; guard that reads another row (task-running, sp-edge-of, comp-run-ok) is true only when
;; that row's id is a successor too, and a filtered-out row makes the guard false on both
;; sides (guard-keep).

(a/theorem scope-contrib-agree [w :- World, K :- (=> Nat Bool), L :- (=> Nat Prop), s :- ScopeRow]
  (=> (forall [a :- Nat] (forall [b :- Nat] (=> (L a) (= (reach-mem b (retain-succ w a)) true) (L b))))
      (forall [a :- Nat] (=> (L a) (= (K a) true)))
      (List.Mem s (:scopes w))
      (L (scope-id s))
      (= (scope-contrib (filter-world K w) s) (scope-contrib w s)))
  (intro hL hK hs hx)
  (have hf (= (tbl-scan fork-id (owned-fork (:id s)) (tbl-keep K fork-id (:forks w)))
              (tbl-scan fork-id (owned-fork (:id s)) (:forks w))))
  (apply scan-keep)
  (intro r hr hp)
  (apply hK) (apply (hL (scope-id s) (fork-id r) hx))
  (apply (succ-of-scope w s (fork-id r) hs))
  (simp [scope-contrib reach-mem-append reach-mem-app (scan-mem ForkRow fork-id (owned-fork (:id s)) r (:forks w) hr hp)])
  (intro r hr hk) (rfl)
  (have ht (= (tbl-scan task-id (owned-running-task (filter-world K w) (:id s)) (tbl-keep K task-id (:tasks w)))
              (tbl-scan task-id (owned-running-task w (:id s)) (:tasks w))))
  (apply scan-keep)
  (intro r hr hp)
  (apply hK) (apply (hL (scope-id s) (task-id r) hx))
  (apply (succ-of-scope w s (task-id r) hs))
  (simp [scope-contrib reach-mem-append reach-mem-app (scan-mem TaskRow task-id (owned-running-task w (:id s)) r (:tasks w) hr hp)])
  (intro r hr hk)
  (cases ho (Nat.beq (:owner r) (:id s)))
  (case [false] (simp [owned-running-task ho]))
  (case [true]
    (cases hz (Nat.beq (:run r) 0))
    (case [true] (simp [owned-running-task task-running ho hz]))
    (case [false]
      (have hg (= (opt-test run-alive (tbl-find run-id (:run r) (tbl-keep K run-id (:runs w))))
                  (opt-test run-alive (tbl-find run-id (:run r) (:runs w)))))
      (apply guard-keep)
      (intro hot)
      (have hp (= (owned-running-task w (:id s) r) true))
      (simp [owned-running-task task-running run-find ho hz hot])
      (have hlr (L (task-id r)))
      (apply (hL (scope-id s) (task-id r) hx))
      (apply (succ-of-scope w s (task-id r) hs))
      (simp [scope-contrib reach-mem-append reach-mem-app (scan-mem TaskRow task-id (owned-running-task w (:id s)) r (:tasks w) hr hp)])
      (have hlrun (L (:run r)))
      (apply (hL (task-id r) (:run r) hlr))
      (apply (succ-of-task w r (:run r) hr))
      (simp [task-contrib nz hz reach-mem-cons Nat.beq_refl])
      (exact (hK (:run r) hlrun))
      (simp [owned-running-task task-running run-find fw-runs ho hz hg])))
  (simp [scope-contrib fw-tasks fw-forks ht hf]))
(a/theorem tbl-find-mem [A :- Type, idf :- (=> A Nat), x :- Nat, e :- A, xs :- (List A)]
  (=> (= (tbl-find idf x xs) (Option.some A e)) (List.Mem e xs))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hf) (simp [tbl-find] at hf)
  (intro hf)
  (cases hx (Nat.beq (idf h) x))
  (case [false] (simp [tbl-find hx] at hf) (exact (List.Mem.tail h (ih hf))))
  (case [true] (simp [tbl-find hx] at hf) (rw [hf]) (exact (List.Mem.head t))))

(a/theorem run-contrib-agree [w :- World, K :- (=> Nat Bool), L :- (=> Nat Prop), q :- RunRow]
  (=> (forall [a :- Nat] (forall [b :- Nat] (=> (L a) (= (reach-mem b (retain-succ w a)) true) (L b))))
      (forall [a :- Nat] (=> (L a) (= (K a) true)))
      (List.Mem q (:runs w))
      (L (run-id q))
      (= (run-contrib (filter-world K w) q) (run-contrib w q)))
  (intro hL hK hq hx)
  (cases ha (run-alive q))
  (case [false] (simp [run-contrib ha]))
  (case [true]
    (have hin (forall [y :- Nat] (=> (= (reach-mem y (run-contrib w q)) true) (= (K y) true))))
    (intro y hy) (exact (hK y (hL (run-id q) y hx (succ-of-run w q y hq hy))))
    (have h1 (= (tbl-scan act-id (act-of-run (:id q)) (tbl-keep K act-id (:acts w)))
                (tbl-scan act-id (act-of-run (:id q)) (:acts w))))
    (apply scan-keep)
    (intro r hr hp) (apply hin)
    (simp [run-contrib ha reach-mem-append reach-mem-app (scan-mem ActRow act-id (act-of-run (:id q)) r (:acts w) hr hp)])
    (intro r hr hk) (rfl)
    (have h2 (= (tbl-scan edge-id (sp-edge-of (filter-world K w) (:id q)) (tbl-keep K edge-id (:edges w)))
                (tbl-scan edge-id (sp-edge-of w (:id q)) (:edges w))))
    (apply scan-keep)
    (intro r hr hp) (apply hin)
    (simp [run-contrib ha reach-mem-append reach-mem-app (scan-mem EdgeRow edge-id (sp-edge-of w (:id q)) r (:edges w) hr hp)])
    (intro r hr hk)
    (cases hkd (Nat.beq (:kind r) ek-savepoint))
    (case [false] (simp [sp-edge-of hkd]))
    (case [true]
      (have hg (= (opt-test (act-of-run (:id q)) (tbl-find act-id (:creditor r) (tbl-keep K act-id (:acts w))))
                  (opt-test (act-of-run (:id q)) (tbl-find act-id (:creditor r) (:acts w)))))
      (apply guard-keep)
      (intro hot)
      (cases hf (tbl-find act-id (:creditor r) (:acts w)))
      (case [none] (simp [hf opt-test] at hot))
      (case [some e]
        (have hot2 (= (act-of-run (:id q) e) true)) (rw [hf] at hot) (exact hot)
        (have hai := (tbl-find-id ActRow act-id (:creditor r) e (:acts w) hf))
        (have ham := (tbl-find-mem ActRow act-id (:creditor r) e (:acts w) hf))
        (rw [← hai])
        (apply hin)
        (simp [run-contrib ha reach-mem-append reach-mem-app (scan-mem ActRow act-id (act-of-run (:id q)) e (:acts w) ham hot2)]))
      (simp [sp-edge-of act-find fw-acts hkd hg]))
    (simp [run-contrib ha fw-acts fw-edges h1 h2])))

(a/theorem comp-contrib-agree [w :- World, K :- (=> Nat Bool), L :- (=> Nat Prop), c :- CompRow]
  (=> (forall [a :- Nat] (forall [b :- Nat] (=> (L a) (= (reach-mem b (retain-succ w a)) true) (L b))))
      (forall [a :- Nat] (=> (L a) (= (K a) true)))
      (List.Mem c (:comps w))
      (L (comp-id c))
      (= (comp-contrib (filter-world K w) c) (comp-contrib w c)))
  (intro hL hK hc hx)
  (cases hi (:idle c))
  (case [true] (simp [comp-contrib hi]))
  (case [false]
    (have hin (forall [y :- Nat] (=> (= (reach-mem y (comp-contrib w c)) true) (= (K y) true))))
    (intro y hy) (exact (hK y (hL (comp-id c) y hx (succ-of-comp w c y hc hy))))
    (have h1 (= (tbl-scan edge-id (dep-of (:id c)) (tbl-keep K edge-id (:edges w)))
                (tbl-scan edge-id (dep-of (:id c)) (:edges w))))
    (apply scan-keep)
    (intro r hr hp) (apply hin)
    (simp [comp-contrib hi reach-mem-append reach-mem-app (scan-mem EdgeRow edge-id (dep-of (:id c)) r (:edges w) hr hp)])
    (intro r hr hk) (rfl)
    (have hg (= (opt-test (comp-run-ok c) (tbl-find run-id (:run c) (tbl-keep K run-id (:runs w))))
                (opt-test (comp-run-ok c) (tbl-find run-id (:run c) (:runs w)))))
    (apply guard-keep)
    (intro hot) (apply hin)
    (have hs (= (comp-run-succ w c) (List.cons Nat (:run c) (List.nil Nat))))
    (simp [comp-run-succ run-find hot])
    (simp [comp-contrib hi hs reach-mem-append reach-mem-app reach-mem-cons Nat.beq_refl])
    (have h2 (= (comp-run-succ (filter-world K w) c) (comp-run-succ w c)))
    (simp [comp-run-succ run-find fw-runs hg])
    (simp [comp-contrib hi fw-edges h1 h2])))

(a/theorem succ-filter-agree [w :- World, K :- (=> Nat Bool), L :- (=> Nat Prop), x :- Nat]
  (=> (forall [a :- Nat] (forall [b :- Nat] (=> (L a) (= (reach-mem b (retain-succ w a)) true) (L b))))
      (forall [a :- Nat] (=> (L a) (= (K a) true)))
      (L x)
      (= (retain-succ (filter-world K w) x) (retain-succ w x)))
  (intro hL hK hx)
  (have hkx (= (K x) true)) (exact (hK x hx))
  (have g1 (= (tbl-gather (id-is scope-id x) (scope-contrib (filter-world K w)) (tbl-keep K scope-id (:scopes w)))
              (tbl-gather (id-is scope-id x) (scope-contrib w) (:scopes w))))
  (apply (gather-id-keep ScopeRow K scope-id x (scope-contrib w) (scope-contrib (filter-world K w)) (:scopes w) hkx))
  (intro r hr he) (apply (scope-contrib-agree w K L r hL hK hr)) (rw [he]) (exact hx)
  (have g2 (= (tbl-gather (id-is comp-id x) (comp-contrib (filter-world K w)) (tbl-keep K comp-id (:comps w)))
              (tbl-gather (id-is comp-id x) (comp-contrib w) (:comps w))))
  (apply (gather-id-keep CompRow K comp-id x (comp-contrib w) (comp-contrib (filter-world K w)) (:comps w) hkx))
  (intro r hr he) (apply (comp-contrib-agree w K L r hL hK hr)) (rw [he]) (exact hx)
  (have g4 (= (tbl-gather (id-is run-id x) (run-contrib (filter-world K w)) (tbl-keep K run-id (:runs w)))
              (tbl-gather (id-is run-id x) (run-contrib w) (:runs w))))
  (apply (gather-id-keep RunRow K run-id x (run-contrib w) (run-contrib (filter-world K w)) (:runs w) hkx))
  (intro r hr he) (apply (run-contrib-agree w K L r hL hK hr)) (rw [he]) (exact hx)
  (have g3 (= (tbl-gather (id-is task-id x) task-contrib (tbl-keep K task-id (:tasks w)))
              (tbl-gather (id-is task-id x) task-contrib (:tasks w))))
  (apply (gather-id-keep TaskRow K task-id x task-contrib task-contrib (:tasks w) hkx)) (intro r hr he) (rfl)
  (have g5 (= (tbl-gather (id-is act-id x) act-contrib (tbl-keep K act-id (:acts w)))
              (tbl-gather (id-is act-id x) act-contrib (:acts w))))
  (apply (gather-id-keep ActRow K act-id x act-contrib act-contrib (:acts w) hkx)) (intro r hr he) (rfl)
  (have g6 (= (tbl-gather (id-is edge-id x) edge-contrib (tbl-keep K edge-id (:edges w)))
              (tbl-gather (id-is edge-id x) edge-contrib (:edges w))))
  (apply (gather-id-keep EdgeRow K edge-id x edge-contrib edge-contrib (:edges w) hkx)) (intro r hr he) (rfl)
  (have g8 (= (tbl-gather (id-is resource-id x) res-contrib (tbl-keep K resource-id (:res w)))
              (tbl-gather (id-is resource-id x) res-contrib (:res w))))
  (apply (gather-id-keep ResRow K resource-id x res-contrib res-contrib (:res w) hkx)) (intro r hr he) (rfl)
  (simp [retain-succ fw-scopes fw-comps fw-tasks fw-runs fw-acts fw-edges fw-res g1 g2 g3 g4 g5 g6 g8]))

(a/theorem roots-filter [w :- World, K :- (=> Nat Bool)]
  (=> (forall [y :- Nat] (=> (= (reach-mem y (roots w)) true) (= (K y) true)))
      (forall [y :- Nat] (=> (= (reach-mem y (roots w)) true)
        (forall [z :- Nat] (=> (= (reach-mem z (retain-succ w y)) true) (= (K z) true)))))
      (= (roots (filter-world K w)) (roots w)))
  (intro hr hs)
  (have h2 (= (tbl-scan edge-id is-observe (tbl-keep K edge-id (:edges w))) (tbl-scan edge-id is-observe (:edges w))))
  (apply scan-keep)
  (intro r hm hp) (apply hr)
  (simp [roots reach-mem-append reach-mem-app (scan-mem EdgeRow edge-id is-observe r (:edges w) hm hp)])
  (intro r hm hk) (rfl)
  (have h3 (= (tbl-scan scope-id is-open-explicit (tbl-keep K scope-id (:scopes w))) (tbl-scan scope-id is-open-explicit (:scopes w))))
  (apply scan-keep)
  (intro r hm hp) (apply hr)
  (simp [roots reach-mem-append reach-mem-app (scan-mem ScopeRow scope-id is-open-explicit r (:scopes w) hm hp)])
  (intro r hm hk) (rfl)
  (have h4 (= (tbl-scan pub-id (armed-pub (filter-world K w)) (tbl-keep K pub-id (:pubs w))) (tbl-scan pub-id (armed-pub w) (:pubs w))))
  (apply scan-keep)
  (intro r hm hp) (apply hr)
  (simp [roots reach-mem-append reach-mem-app (scan-mem PubRow pub-id (armed-pub w) r (:pubs w) hm hp)])
  (intro r hm hk)
  (have hg (= (opt-test res-held (tbl-find resource-id (:id r) (tbl-keep K resource-id (:res w)))) (opt-test res-held (tbl-find resource-id (:id r) (:res w)))))
  (apply guard-keep) (intro hot) (exact hk)
  (simp [armed-pub resource-find fw-res hg])
  (have h1 (= (tbl-scan scope-id is-root-scope (tbl-keep K scope-id (:scopes w))) (tbl-scan scope-id is-root-scope (:scopes w))))
  (apply scan-keep)
  (intro r hm hp) (apply hr)
  (simp [roots reach-mem-append reach-mem-app (scan-mem ScopeRow scope-id is-root-scope r (:scopes w) hm hp)])
  (intro r hm hk) (rfl)
  (simp [roots fw-pins fw-edges fw-scopes fw-pubs fw-pending-act router-roots-filter h1 h2 h3 h4]))

;; ---------------------------------------------------------------------------
;; live

(a/theorem in-live-iff [w :- World, x :- Nat]
  (=> (= (live-converged w) true) (Iff (= (in-live w x) true) (Reach (retain-succ w) (roots w) x)))
  (intro hc)
  (have e := (reach-run-l-eq (live-fuel-list w) (retain-succ w) (roots w)))
  (have hc2 (= (ReachResult.converged (reach-run (List.length (live-fuel-list w)) (retain-succ w) (roots w))) true))
  (rw [← e]) (exact hc)
  (have h := (reach-run-iff (List.length (live-fuel-list w)) (retain-succ w) (roots w) x hc2))
  (rw [← e] at h)
  (exact h))

(a/theorem live-filter-reach [w :- World, K :- (=> Nat Bool), y :- Nat]
  (=> (= (live-converged w) true)
      (forall [a :- Nat] (=> (= (in-live w a) true) (= (K a) true)))
      (Iff (Reach (retain-succ (filter-world K w)) (roots (filter-world K w)) y) (Reach (retain-succ w) (roots w) y)))
  (intro hc hk)
  (have hK (forall [a :- Nat] (=> (Reach (retain-succ w) (roots w) a) (= (K a) true))))
  (intro a ha) (exact (hk a (Iff.mpr (in-live-iff w a hc) ha)))
  (have hL (forall [a :- Nat] (forall [b :- Nat] (=> (Reach (retain-succ w) (roots w) a) (= (reach-mem b (retain-succ w a)) true) (Reach (retain-succ w) (roots w) b)))))
  (intro a b ha hb) (exact (Reach.step a b ha (Iff.mp (reach-mem-iff b (retain-succ w a)) hb)))
  (have hroots (= (roots (filter-world K w)) (roots w)))
  (apply roots-filter)
  (intro z hz) (exact (hK z (Reach.root z (Iff.mp (reach-mem-iff z (roots w)) hz))))
  (intro z hz v hv)
  (exact (hK v (hL z v (Reach.root z (Iff.mp (reach-mem-iff z (roots w)) hz)) hv)))
  (apply (reach-frame-roots (retain-succ w) (retain-succ (filter-world K w)) (roots w) (roots (filter-world K w)) y hroots))
  (intro z hz)
  (exact (succ-filter-agree w K (Reach (retain-succ w) (roots w)) z hL hK hz)))

(a/theorem in-live-filter [w :- World, K :- (=> Nat Bool), y :- Nat]
  (=> (= (live-converged w) true) (= (live-converged (filter-world K w)) true)
      (forall [a :- Nat] (=> (= (in-live w a) true) (= (K a) true)))
      (= (in-live (filter-world K w) y) (in-live w y)))
  (intro hc hc2 hk)
  (have e := (live-filter-reach w K y hc hk))
  (have i1 := (in-live-iff (filter-world K w) y hc2))
  (have i2 := (in-live-iff w y hc))
  (cases h1 (in-live (filter-world K w) y))
  (case [true]
    (have r2 := (Iff.mp e (Iff.mp i1 h1)))
    (exact (Eq.symm (Iff.mpr i2 r2))))
  (case [false]
    (cases h2 (in-live w y))
    (case [false] (rfl))
    (case [true]
      (have c := (Iff.mpr i1 (Iff.mpr e (Iff.mp i2 h2))))
      (rw [h1] at c) (simp at c))))


;; ---------------------------------------------------------------------------
;; The keep set is stable under its own filter; I3; idempotence

;; Z#52: the ancestor chain is recomputed in the filtered world; it converges in every world
;; (one parent per scope, fuel 2 + #scopes), and the filter keeps the scope and its chain, so
;; the chain is the same (frame + fuel independence of a converged worklist).
(a/theorem nz-len [p :- Nat] (<= (List.length (nz p)) 1)
  (cases hz (Nat.beq p 0)) (all_goals (simp [nz hz])))
(a/theorem scope-up-len [w :- World, x :- Nat] (<= (List.length (scope-up w x)) 1)
  (cases hf (scope-find w x))
  (case [none] (simp [scope-up hf]))
  (case [some s] (simp only [scope-up hf]) (exact (nz-len (:parent s)))))
(a/theorem scope-up-absent [w :- World, x :- Nat]
  (=> (= (reach-mem x (tbl-ids scope-id (:scopes w))) false) (= (scope-up w x) (List.nil Nat)))
  (intro h)
  (cases hf (scope-find w x))
  (case [none] (simp only [scope-up hf]))
  (case [some s]
    (have a := (tbl-find-has ScopeRow scope-id x s (:scopes w) hf))
    (rw [reach-mem-nat-mem nat-mem-ids a] at h) (cases h)))
(a/theorem scope-anc-conv [w :- World, s :- Nat]
  (= (:converged (reach-run-l (scope-anc-fuel w) (scope-up w) (scope-up w s))) true)
  (apply (reach-run-l-conv (scope-anc-fuel w) (scope-up w) (scope-up w s) (tbl-ids scope-id (:scopes w)) (scope-up-absent w)))
  (have a := (scope-up-len w s))
  (have b := (unseen-cost-le1 (scope-up w) (List.nil Nat) (tbl-ids scope-id (:scopes w)) (scope-up-len w)))
  (simp only [scope-anc-fuel List.length])
  (omega))
(a/theorem scope-up-filter [w :- World, K :- (=> Nat Bool), z :- Nat]
  (=> (= (K z) true) (= (scope-up (filter-world K w) z) (scope-up w z)))
  (intro hz)
  (have e := (keep-find-in ScopeRow K scope-id z (:scopes w) hz))
  (simp only [scope-up scope-find fw-scopes e]))
(a/theorem scope-anc-filter [w :- World, K :- (=> Nat Bool), s :- Nat]
  (=> (= (K s) true) (forall [a :- Nat] (=> (= (reach-mem a (scope-ancestors w s)) true) (= (K a) true)))
      (= (scope-ancestors (filter-world K w) s) (scope-ancestors w s)))
  (intros hs hk)
  (have c1 := (scope-anc-conv (filter-world K w) s))
  (have c2 := (scope-anc-conv w s))
  (rw [reach-run-l-eq] at c1)
  (rw [reach-run-l-eq] at c2)
  (have er := (scope-up-filter w K s hs))
  (rw [er] at c1)
  (have fr (= (reach-run (List.length (scope-anc-fuel (filter-world K w))) (scope-up (filter-world K w)) (scope-up w s))
              (reach-run (List.length (scope-anc-fuel (filter-world K w))) (scope-up w) (scope-up w s))))
  (apply reach-run-frame)
  (intros z hz)
  (apply (scope-up-filter w K z))
  (apply hk)
  (simp only [scope-ancestors])
  (rw [reach-run-l-eq])
  (exact (reach-run-complete _ _ _ z c2 hz))
  (rw [fr] at c1)
  (have eq := (reach-run-conv-eq _ _ (scope-up w) (scope-up w s) c1 c2))
  (simp only [scope-ancestors])
  (rw [reach-run-l-eq reach-run-l-eq er fr eq]))

(a/theorem anc-all-filter [w :- World, K :- (=> Nat Bool), xs :- (List Nat)]
  (=> (forall [a :- Nat] (=> (= (reach-mem a xs) true) (= (K a) true)))
      (forall [a :- Nat] (=> (= (reach-mem a (anc-all w xs)) true) (= (K a) true)))
      (= (anc-all (filter-world K w) xs) (anc-all w xs)))
  (induction xs)
  (case [nil] (intros h1 h2) (simp only [anc-all]))
  (case [cons x t ih]
    (intros h1 h2)
    (have kx (= (K x) true)) (apply h1) (simp [reach-mem-cons Nat.beq_refl])
    (have ka (forall [a :- Nat] (=> (= (reach-mem a (scope-ancestors w x)) true) (= (K a) true))))
    (intros a ha) (apply h2) (simp [anc-all reach-mem-append reach-mem-app ha])
    (have e1 := (scope-anc-filter w K x kx ka))
    (have e2 (= (anc-all (filter-world K w) t) (anc-all w t)))
    (apply ih)
    (intros a ha) (apply h1) (simp [reach-mem-cons ha])
    (intros a ha) (apply h2) (simp [anc-all reach-mem-append reach-mem-app ha])
    (simp only [anc-all e1 e2])))

(a/theorem anc-close-filter [w :- World, K :- (=> Nat Bool), xs :- (List Nat)]
  (=> (forall [a :- Nat] (=> (= (reach-mem a (anc-close w xs)) true) (= (K a) true)))
      (= (anc-close (filter-world K w) xs) (anc-close w xs)))
  (intro h)
  (have h1 (forall [a :- Nat] (=> (= (reach-mem a xs) true) (= (K a) true))))
  (intros a ha) (apply h) (simp [anc-close reach-mem-append reach-mem-app ha])
  (have h2 (forall [a :- Nat] (=> (= (reach-mem a (anc-all w xs)) true) (= (K a) true))))
  (intros a ha) (apply h) (simp [anc-close reach-mem-append reach-mem-app ha])
  (have e := (anc-all-filter w K xs h1 h2))
  (simp only [anc-close e]))

(a/theorem anc-all-of [w :- World, xs :- (List Nat), x :- Nat, y :- Nat]
  (=> (= (reach-mem x xs) true) (= (reach-mem y (scope-ancestors w x)) true) (= (reach-mem y (anc-all w xs)) true))
  (induction xs)
  (case [nil] (intros hx hy) (simp [reach-mem] at hx))
  (case [cons h t ih]
    (intros hx hy)
    (cases he (Nat.beq x h))
    (case [true]
      (have e (= x h)) (exact (Nat.eq_of_beq_eq_true he))
      (rw [e] at hy)
      (simp [anc-all reach-mem-append reach-mem-app hy]))
    (case [false]
      (have ht (= (reach-mem x t) true)) (simp only [reach-mem-cons he Bool.false_or] at hx) (exact hx)
      (simp [anc-all reach-mem-append reach-mem-app (ih ht hy)]))))

(a/theorem anc-all-sub [w :- World, xs :- (List Nat), ys :- (List Nat), y :- Nat]
  (=> (forall [z :- Nat] (=> (= (reach-mem z xs) true) (= (reach-mem z ys) true)))
      (= (reach-mem y (anc-all w xs)) true) (= (reach-mem y (anc-all w ys)) true))
  (induction xs)
  (case [nil] (intros hs hy) (simp [anc-all reach-mem] at hy))
  (case [cons h t ih]
    (intros hs hy)
    (simp only [anc-all reach-mem-append reach-mem-app Bool.or_eq_true] at hy)
    (have hs2 (forall [z :- Nat] (=> (= (reach-mem z t) true) (= (reach-mem z ys) true))))
    (intros z hz) (apply hs) (simp [reach-mem-cons hz])
    (have hh (= (reach-mem h (List.cons Nat h t)) true)) (simp [reach-mem-cons Nat.beq_refl])
    (cases hy)
    (case [inl a] (exact (anc-all-of w ys h y (hs h hh) a)))
    (case [inr b] (exact (ih hs2 b)))))

(a/theorem anc-close-mono [w :- World, xs :- (List Nat), ys :- (List Nat), y :- Nat]
  (=> (forall [z :- Nat] (=> (= (reach-mem z xs) true) (= (reach-mem z ys) true)))
      (= (reach-mem y (anc-close w xs)) true) (= (reach-mem y (anc-close w ys)) true))
  (intros hs hy)
  (simp only [anc-close reach-mem-append reach-mem-app Bool.or_eq_true] at hy)
  (cases hy)
  (case [inl a] (simp [anc-close reach-mem-append reach-mem-app (hs y a)]))
  (case [inr b] (simp [anc-close reach-mem-append reach-mem-app (anc-all-sub w xs ys y hs b)])))

(a/theorem held-rows-in [w :- World, y :- Nat, ys :- (List Nat)]
  (=> (= (reach-mem y ys) true) (= (stored-held w y) true) (= (reach-mem y (held-rows w ys)) true))
  (induction ys)
  (case [nil] (intros m r) (simp [reach-mem] at m))
  (case [cons x t ih]
    (intros m r)
    (cases hb (Nat.beq y x))
    (case [true]
      (have e (= y x)) (exact (Nat.eq_of_beq_eq_true hb))
      (have rx (= (stored-held w x) true)) (rw [← e]) (exact r)
      (simp only [held-rows rx reach-mem-cons hb Bool.true_or]))
    (case [false]
      (have m2 (= (reach-mem y t) true)) (simp only [reach-mem-cons hb Bool.false_or] at m) (exact m)
      (cases hx (stored-held w x))
      (case [true] (simp only [held-rows hx reach-mem-cons hb (ih m2 r) Bool.false_or]))
      (case [false] (simp only [held-rows hx]) (exact (ih m2 r))))))

(a/theorem held-rows-all [w :- World, p :- (=> Nat Bool), ys :- (List Nat)]
  (=> (= (tbl-all p ys) true) (= (tbl-all p (held-rows w ys)) true))
  (induction ys)
  (case [nil] (intro h) (simp only [held-rows tbl-all]))
  (case [cons x t ih]
    (intro h)
    (simp only [tbl-all Bool.and_eq_true] at h)
    (cases hx (stored-held w x))
    (case [true] (simp only [held-rows hx tbl-all (And.left h) (ih (And.right h)) Bool.and_self]))
    (case [false] (simp only [held-rows hx]) (exact (ih (And.right h))))))

;; a kept id is held alike in the filtered world; an id that is not kept has no row there
(a/theorem stored-held-filter [w :- World, K :- (=> Nat Bool), y :- Nat]
  (=> (=> (= (stored-held w y) true) (= (K y) true)) (= (stored-held (filter-world K w) y) (stored-held w y)))
  (intro h)
  (cases hk (K y))
  (case [true]
    (simp only [stored-held scope-find source-find task-find fw-scopes fw-sources fw-tasks
                (keep-find-in ScopeRow K scope-id y (:scopes w) hk) (keep-find-in SourceRow K source-id y (:sources w) hk)
                (keep-find-in TaskRow K task-id y (:tasks w) hk)]))
  (case [false]
    (cases hr (stored-held w y))
    (case [true] (have z := (h hr)) (rw [hk] at z) (cases z))
    (case [false]
      (simp only [stored-held scope-find source-find task-find fw-scopes fw-sources fw-tasks
                  (keep-find-out ScopeRow K scope-id y (:scopes w) hk) (keep-find-out SourceRow K source-id y (:sources w) hk)
                  (keep-find-out TaskRow K task-id y (:tasks w) hk) opt-test Bool.or_false]))))

(a/theorem held-rows-filter [w :- World, K :- (=> Nat Bool), ys :- (List Nat)]
  (=> (forall [y :- Nat] (=> (= (reach-mem y ys) true) (= (stored-held w y) true) (= (K y) true)))
      (= (held-rows (filter-world K w) ys) (held-rows w ys)))
  (induction ys)
  (case [nil] (intro h) (simp only [held-rows]))
  (case [cons x t ih]
    (intro h)
    (have ht (forall [y :- Nat] (=> (= (reach-mem y t) true) (= (stored-held w y) true) (= (K y) true))))
    (intros y m r) (apply (h y _ r)) (simp only [reach-mem-cons m Bool.or_true])
    (have mx (= (reach-mem x (List.cons Nat x t)) true)) (simp only [reach-mem-cons Nat.beq_refl Bool.true_or])
    (have e := (stored-held-filter w K x (h x mx)))
    (simp only [held-rows e (ih ht)])))

(a/theorem cleanup-in-filter [w :- World, K :- (=> Nat Bool), cs :- (List CleanupRow)]
  (=> (forall [a :- Nat] (=> (= (reach-mem a (cleanup-rows-in w cs)) true) (= (K a) true)))
      (= (cleanup-rows-in (filter-world K w) cs) (cleanup-rows-in w cs)))
  (induction cs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hk) (simp [cleanup-rows-in])
  (intro hk)
  (have ih2 (= (cleanup-rows-in (filter-world K w) t) (cleanup-rows-in w t)))
  (apply ih) (intro a ha) (apply hk) (simp [cleanup-rows-in reach-mem-append reach-mem-app ha])
  (have hc (forall [a :- Nat] (=> (= (reach-mem a (cleanup-contrib w h)) true) (= (K a) true))))
  (intros a ha) (apply hk) (simp [cleanup-rows-in reach-mem-append reach-mem-app ha])
  (have hkr (= (K (:run h)) true))
  (apply hc) (simp [cleanup-contrib anc-close cleanup-base reach-mem-append reach-mem-app reach-mem-cons Nat.beq_refl])
  (have hf := (keep-find-in RunRow K run-id (:run h) (:runs w) hkr))
  (have hf2 (= (run-find (filter-world K w) (:run h)) (run-find w (:run h)))) (simp only [run-find fw-runs hf])
  (have hh (forall [y :- Nat] (=> (= (reach-mem y (:rows h)) true) (= (stored-held w y) true) (= (K y) true))))
  (intros y m r) (apply hc)
  (simp only [cleanup-contrib anc-close cleanup-base reach-mem-append reach-mem-cons (held-rows-in w y (:rows h) m r)
              Bool.true_or Bool.or_true])
  (have hb (= (cleanup-base (filter-world K w) h) (cleanup-base w h))) (simp only [cleanup-base hf2 (held-rows-filter w K (:rows h) hh)])
  (have ho (= (cleanup-contrib (filter-world K w) h) (cleanup-contrib w h)))
  (simp only [cleanup-contrib hb])
  (exact (anc-close-filter w K (cleanup-base w h) hc))
  (simp only [cleanup-rows-in ho ih2]))

(a/theorem cleanup-filter [w :- World, K :- (=> Nat Bool)]
  (=> (forall [a :- Nat] (=> (= (reach-mem a (cleanup-rows w)) true) (= (K a) true)))
      (= (cleanup-rows (filter-world K w)) (cleanup-rows w)))
  (intro hk)
  (simp only [cleanup-rows fw-cleanup])
  (exact (cleanup-in-filter w K (:cleanup w) hk)))

(a/theorem fork-keep-filter [K :- (=> Nat Bool), fs :- (List ForkRow)]
  (=> (forall [a :- Nat] (=> (= (reach-mem a (fork-keep fs)) true) (= (K a) true)))
      (= (tbl-keep K fork-id fs) fs))
  (induction fs)
  (case [nil] (intro h) (simp only [tbl-keep]))
  (case [cons h t ih]
    (intro hk)
    (have k1 (= (K (fork-id h)) true))
    (apply hk) (simp [fork-id fork-keep reach-mem])
    (have ht (forall [a :- Nat] (=> (= (reach-mem a (fork-keep t)) true) (= (K a) true))))
    (intro a ha) (apply hk) (simp [fork-keep reach-mem ha])
    (simp only [tbl-keep k1 (ih ht)])))

(a/theorem storage-filter [w :- World, K :- (=> Nat Bool), lv :- (List Nat), lv2 :- (List Nat)]
  (=> (forall [a :- Nat] (= (reach-mem a lv2) (reach-mem a lv)))
      (forall [a :- Nat] (=> (= (reach-mem a lv) true) (= (K a) true)))
      (forall [a :- Nat] (=> (= (reach-mem a (storage-with w lv)) true) (= (K a) true)))
      (= (storage-with (filter-world K w) lv2) (storage-with w lv)))
  (intro he hk hk2)
  (have ef (= (tbl-keep K fork-id (:forks w)) (:forks w)))
  (apply fork-keep-filter) (intro a ha) (apply hk2)
  (simp only [storage-with anc-close storage-gather reach-mem-append ha Bool.or_true Bool.true_or])
  (have eg0 (= (storage-seeds (filter-world K w) lv2) (storage-seeds w lv)))
  (simp only [storage-seeds fw-runs])
  (apply gather-keep)
  (intro r hr hp) (apply hk)
  (exact hp)
  (intro r hr hk3) (simp [stored-run he])
  (intro r hr hp) (rfl)
  (have eg (= (storage-gather (filter-world K w) lv2) (storage-gather w lv)))
  (simp only [storage-gather eg0 fw-forks ef])
  (simp only [storage-with eg])
  (exact (anc-close-filter w K (storage-gather w lv) hk2)))

(a/theorem adm-id [y :- Nat, b :- Nat, c :- Bool]
  (=> (= (Bool.and (Nat.beq b y) c) true) (= b y))
  (intro h)
  (cases hb (Nat.beq b y))
  (case [true] (exact (Nat.eq_of_beq_eq_true hb)))
  (case [false] (rw [hb] at h) (simp at h)))

(a/theorem admitted-filter [w :- World, K :- (=> Nat Bool), y :- Nat]
  (= (admitted (filter-world K w) y) (Bool.and (K y) (admitted w y)))
  (have a1 := (any-keep-id CompRow K comp-id (adm-comp (:base w) y) y (:comps w)
                (fn [r :- CompRow, h :- (= (adm-comp (:base w) y r) true)] (adm-id y (:id r) (Bool.and (Bool.or (:idle r) (Nat.beq (:done-epoch r) 0)) (held (:base w) y (:handles r))) h))))
  (have a2 := (any-keep-id SourceRow K source-id (adm-source (:base w) y) y (:sources w)
                (fn [r :- SourceRow, h :- (= (adm-source (:base w) y r) true)] (adm-id y (:id r) (held (:base w) y (:handles r)) h))))
  (have a3 := (any-keep-id TaskRow K task-id (adm-task (:base w) y) y (:tasks w)
                (fn [r :- TaskRow, h :- (= (adm-task (:base w) y r) true)]
                  (adm-id y (:id r) (Bool.and (Bool.not (Nat.beq (:tag (:result r)) res-none)) (held (:base w) y (:handles r))) h))))
  (simp only [admitted fw-comps fw-sources fw-tasks fw-base a1 a2 a3])
  (cases hk (K y))
  (all_goals (simp)))

(a/theorem adm-any-mem [A :- Type, p :- (=> A Bool), x :- A, xs :- (List A)]
  (=> (List.Mem x xs) (= (p x) true) (= (tbl-any p xs) true))
  (induction xs)
  (case' [cons h t ih])
  (case' [nil])
  (intro hm) (cases hm)
  (intros hm hp)
  (cases hm)
  (simp only [tbl-any hp Bool.true_or])
  (rename_i hm2)
  (simp only [tbl-any (ih hm2 hp) Bool.or_true]))

;; Theorem (fork = snapshot, §3.4): a row inherited at the cut (id < base) is admitted while it is visible:
;; a computation that is idle or fresh, any source, a task with a result. So Rule R's filter keeps it
;; (`keep-of-admitted`) whatever its handle count, until T21 sets base to 0.
(a/theorem admitted-inherited-comp [w :- World, c :- CompRow]
  (=> (List.Mem c (:comps w)) (= (Bool.or (:idle c) (Nat.beq (:done-epoch c) 0)) true) (= (inherited w (:id c)) true)
      (= (admitted w (:id c)) true))
  (intros hm hi hb)
  (simp only [inherited] at hb)
  (have p (= (adm-comp (:base w) (:id c) c) true))
  (simp only [adm-comp held hi hb Nat.beq_refl Bool.or_true Bool.and_self])
  (simp only [admitted (adm-any-mem CompRow (adm-comp (:base w) (:id c)) c (:comps w) hm p) Bool.true_or]))
(a/theorem admitted-inherited-source [w :- World, x :- SourceRow]
  (=> (List.Mem x (:sources w)) (= (inherited w (:id x)) true) (= (admitted w (:id x)) true))
  (intros hm hb)
  (simp only [inherited] at hb)
  (have p (= (adm-source (:base w) (:id x) x) true))
  (simp only [adm-source held hb Nat.beq_refl Bool.or_true Bool.and_self])
  (simp only [admitted (adm-any-mem SourceRow (adm-source (:base w) (:id x)) x (:sources w) hm p) Bool.true_or Bool.or_true]))
(a/theorem admitted-inherited-task [w :- World, t :- TaskRow]
  (=> (List.Mem t (:tasks w)) (= (Nat.beq (:tag (:result t)) res-none) false) (= (inherited w (:id t)) true)
      (= (admitted w (:id t)) true))
  (intros hm hr hb)
  (simp only [inherited] at hb)
  (have p (= (adm-task (:base w) (:id t) t) true))
  (simp only [adm-task held hr hb Nat.beq_refl Bool.not_false Bool.or_true Bool.and_self])
  (simp only [admitted (adm-any-mem TaskRow (adm-task (:base w) (:id t)) t (:tasks w) hm p) Bool.or_true]))
(a/theorem keep-of-admitted [w :- World, y :- Nat] (=> (= (admitted w y) true) (= (keep-fn w y) true))
  (intro h) (simp only [keep-fn keep-with h Bool.true_or Bool.or_true]))

(a/theorem rule-r-filter-eq [w :- World] (= (rule-r-filter w) (filter-world (keep-fn w) w)) (rfl))

(a/theorem keep-of-live [w :- World, a :- Nat] (=> (= (in-live w a) true) (= (keep-fn w a) true))
  (intro h)
  (have h2 (= (reach-mem a (live-list w)) true)) (exact h)
  (simp [keep-fn keep-with h2]))

(a/theorem bool-absorb [a :- Bool, b :- Bool, c :- Bool, d :- Bool]
  (= (Bool.or a (Bool.or b (Bool.or (Bool.and (Bool.or a (Bool.or b (Bool.or c d))) c) d)))
     (Bool.or a (Bool.or b (Bool.or c d))))
  (cases a) (all_goals (cases b)) (all_goals (cases c)) (all_goals (cases d)) (all_goals (rfl)))

(a/theorem keep-filter [w :- World, y :- Nat]
  (=> (= (live-converged w) true) (= (live-converged (rule-r-filter w)) true)
      (= (keep-fn (rule-r-filter w) y) (keep-fn w y)))
  (intro hc hc2)
  (rw [rule-r-filter-eq] at hc2)
  (rw [rule-r-filter-eq])
  (have hk (forall [a :- Nat] (=> (= (in-live w a) true) (= (keep-fn w a) true))))
  (intro a ha) (exact (keep-of-live w a ha))
  (have e1 (forall [a :- Nat] (= (in-live (filter-world (keep-fn w) w) a) (in-live w a))))
  (intro a) (exact (in-live-filter w (keep-fn w) a hc hc2 hk))
  (have e2 (= (cleanup-rows (filter-world (keep-fn w) w)) (cleanup-rows w)))
  (apply cleanup-filter) (intro a ha) (simp [keep-fn keep-with ha])
  (have e3 (= (storage (filter-world (keep-fn w) w)) (storage w)))
  (simp only [storage]) (apply storage-filter) (intro a) (exact (e1 a)) (intro a ha) (exact (hk a ha)) (intro a ha) (simp [keep-fn keep-with storage ha])
  (have e4 := (admitted-filter w (keep-fn w) y))
  (have u1 (= (keep-fn (filter-world (keep-fn w) w) y)
              (Bool.or (in-live (filter-world (keep-fn w) w) y)
                (Bool.or (reach-mem y (cleanup-rows (filter-world (keep-fn w) w)))
                  (Bool.or (admitted (filter-world (keep-fn w) w) y) (reach-mem y (storage (filter-world (keep-fn w) w))))))))
  (rfl)
  (have u2 (= (keep-fn w y)
              (Bool.or (in-live w y) (Bool.or (reach-mem y (cleanup-rows w)) (Bool.or (admitted w y) (reach-mem y (storage w)))))))
  (rfl)
  (rw [u1]) (rw [(e1 y)]) (rw [e2]) (rw [e3]) (rw [e4]) (rw [u2])
  (exact (bool-absorb (in-live w y) (reach-mem y (cleanup-rows w)) (admitted w y) (reach-mem y (storage w)))))

(a/theorem all-ids-filter [w :- World, K :- (=> Nat Bool), P :- (=> Nat Bool)]
  (=> (forall [y :- Nat] (=> (= (K y) true) (= (P y) true)))
      (= (tbl-all P (all-ids (filter-world K w))) true))
  (intro hk)
  (simp only [all-ids fw-scopes fw-comps fw-tasks fw-runs fw-sources fw-edges fw-acts fw-res fw-pubs fw-forks
              tbl-all-nat-app
              (keep-all-ids ScopeRow K P scope-id (:scopes w) hk) (keep-all-ids CompRow K P comp-id (:comps w) hk)
              (keep-all-ids TaskRow K P task-id (:tasks w) hk) (keep-all-ids RunRow K P run-id (:runs w) hk)
              (keep-all-ids SourceRow K P source-id (:sources w) hk) (keep-all-ids EdgeRow K P edge-id (:edges w) hk)
              (keep-all-ids ActRow K P act-id (:acts w) hk) (keep-all-ids ResRow K P resource-id (:res w) hk)
              (keep-all-ids PubRow K P pub-id (:pubs w) hk) (keep-all-ids ForkRow K P fork-id (:forks w) hk)
              Bool.and_self]))

(a/theorem filter-twice [A :- Type, p :- (=> A Bool), xs :- (List A)]
  (= (tbl-filter p (tbl-filter p xs)) (tbl-filter p xs))
  (induction xs)
  (case [nil] (simp only [tbl-filter]))
  (case [cons h t ih]
    (cases hp (p h))
    (case [false] (simp only [tbl-filter hp]) (exact ih))
    (case [true] (simp only [tbl-filter hp ih]))))
(a/theorem filter-filter [w :- World, K :- (=> Nat Bool), K2 :- (=> Nat Bool)]
  (=> (forall [y :- Nat] (=> (= (K y) true) (= (K2 y) true)))
      (= (filter-world K2 (filter-world K w)) (filter-world K w)))
  (intro hk)
  (simp [filter-world (keep-keep ScopeRow K K2 scope-id (:scopes w) hk) (keep-keep CompRow K K2 comp-id (:comps w) hk)
              (keep-keep TaskRow K K2 task-id (:tasks w) hk) (keep-keep RunRow K K2 run-id (:runs w) hk)
              (keep-keep SourceRow K K2 source-id (:sources w) hk) (keep-keep EdgeRow K K2 edge-id (:edges w) hk)
              (keep-keep ActRow K K2 act-id (:acts w) hk) (keep-keep ResRow K K2 resource-id (:res w) hk)
              (keep-keep PubRow K K2 pub-id (:pubs w) hk) (keep-keep ForkRow K K2 fork-id (:forks w) hk)
              (filter-twice RouterRow (router-kept (:base w)) (:routers w))]))

;; I3 after the filter: every id of the filtered world is live there, in a cleanup entry,
;; admitted by §3.4, or a finalizer ref of a running live run.
(a/theorem rule-r-i3 [w :- World]
  (=> (= (live-converged w) true) (= (live-converged (rule-r-filter w)) true)
      (= (tbl-all (keep-fn (rule-r-filter w)) (all-ids (rule-r-filter w))) true))
  (intro hc hc2)
  (have hk (forall [y :- Nat] (=> (= (keep-fn w y) true) (= (keep-fn (rule-r-filter w) y) true))))
  (intro y hy) (have e := (keep-filter w y hc hc2)) (rw [e]) (exact hy)
  (rw [rule-r-filter-eq])
  (exact (all-ids-filter w (keep-fn w) (keep-fn (rule-r-filter w)) hk)))

(a/theorem rule-r-idem [w :- World]
  (=> (= (live-converged w) true) (= (live-converged (rule-r-filter w)) true)
      (= (rule-r-filter (rule-r-filter w)) (rule-r-filter w)))
  (intro hc hc2)
  (have hk (forall [y :- Nat] (=> (= (keep-fn w y) true) (= (keep-fn (rule-r-filter w) y) true))))
  (intro y hy) (have e := (keep-filter w y hc hc2)) (rw [e]) (exact hy)
  (have h1 (= (rule-r-filter (rule-r-filter w)) (filter-world (keep-fn (rule-r-filter w)) (rule-r-filter w))))
  (exact (rule-r-filter-eq (rule-r-filter w)))
  (rw [h1])
  (have h2 (= (rule-r-filter w) (filter-world (keep-fn w) w))) (exact (rule-r-filter-eq w))
  (have h3 := (filter-filter w (keep-fn w) (keep-fn (rule-r-filter w)) hk))
  (rw [← h2] at h3)
  (exact h3))

;; live is stable under the filter
(a/theorem rule-r-live [w :- World, y :- Nat]
  (=> (= (live-converged w) true) (= (live-converged (rule-r-filter w)) true)
      (= (in-live (rule-r-filter w) y) (in-live w y)))
  (intro hc hc2)
  (rw [rule-r-filter-eq] at hc2)
  (rw [rule-r-filter-eq])
  (have hk (forall [a :- Nat] (=> (= (in-live w a) true) (= (keep-fn w a) true))))
  (intro a ha) (exact (keep-of-live w a ha))
  (exact (in-live-filter w (keep-fn w) y hc hc2 hk)))

;; ---------------------------------------------------------------------------
;; P1: the live worklist always converges (fuel sufficiency, spindel.reach's
;; reach-run-l-conv with universe all-ids). No uniqueness of ids is needed: a node outside
;; all-ids is no row's id, so it has no successors, and the fuel counts every id's
;; successors with its multiplicity in all-ids.

(a/theorem or-false-parts [a :- Bool, b :- Bool]
  (=> (= (Bool.or a b) false) (And (= a false) (= b false)))
  (intro h) (cases a) (cases b) (all_goals (simp at h)) (exact (And.intro (rfl) (rfl))))

(a/theorem reach-mem-nat-app [x :- Nat, xs :- (List Nat), ys :- (List Nat)]
  (= (reach-mem x (nat-app xs ys)) (Bool.or (reach-mem x xs) (reach-mem x ys)))
  (induction xs)
  (case [nil] (simp [nat-app reach-mem]))
  (case [cons h t ih] (simp only [nat-app reach-mem-cons ih Bool.or_assoc])))

(a/theorem gather-absent [A :- Type, idf :- (=> A Nat), f :- (=> A (List Nat)), x :- Nat, xs :- (List A)]
  (=> (= (reach-mem x (tbl-ids idf xs)) false) (= (tbl-gather (id-is idf x) f xs) (List.nil Nat)))
  (induction xs)
  (case [nil] (intro h) (simp [tbl-gather]))
  (case [cons h t ih]
    (intro hm)
    (simp only [tbl-ids reach-mem-cons] at hm)
    (have hp := (or-false-parts _ _ hm))
    (have hi (= (id-is idf x h) false))
    (simp only [id-is]) (exact (beq-symm-false x (idf h) (And.left hp)))
    (simp only [tbl-gather hi])
    (exact (ih (And.right hp)))))

(a/theorem retain-succ-absent [w :- World, x :- Nat]
  (=> (= (reach-mem x (all-ids w)) false) (= (retain-succ w x) (List.nil Nat)))
  (intro h)
  (simp only [all-ids reach-mem-nat-app] at h)
  (have p1 := (or-false-parts _ _ h))
  (have p2 := (or-false-parts _ _ (And.right p1)))
  (have p3 := (or-false-parts _ _ (And.right p2)))
  (have p4 := (or-false-parts _ _ (And.right p3)))
  (have p5 := (or-false-parts _ _ (And.right p4)))
  (have p6 := (or-false-parts _ _ (And.right p5)))
  (have p7 := (or-false-parts _ _ (And.right p6)))
  (have p8 := (or-false-parts _ _ (And.right p7)))
  (simp only [retain-succ
              (gather-absent ScopeRow scope-id (scope-contrib w) x (:scopes w) (And.left p1))
              (gather-absent CompRow comp-id (comp-contrib w) x (:comps w) (And.left p2))
              (gather-absent TaskRow task-id task-contrib x (:tasks w) (And.left p3))
              (gather-absent RunRow run-id (run-contrib w) x (:runs w) (And.left p4))
              (gather-absent EdgeRow edge-id edge-contrib x (:edges w) (And.left p6))
              (gather-absent ActRow act-id act-contrib x (:acts w) (And.left p7))
              (gather-absent ResRow resource-id res-contrib x (:res w) (And.left p8))]))

(a/theorem succ-all-length [w :- World, us :- (List Nat)]
  (= (List.length (succ-all w us)) (unseen-cost (retain-succ w) (List.nil Nat) us))
  (induction us)
  (case [nil] (simp [succ-all unseen-cost]))
  (case [cons h t ih]
    (simp only [succ-all unseen-cost list-length-append ih])))

;; Theorem (P1): live always converges with its computed fuel
(a/theorem live-converged-all [w :- World] (= (live-converged w) true)
  (simp only [live-converged live])
  (apply (reach-run-l-conv (live-fuel-list w) (retain-succ w) (roots w) (all-ids w) (retain-succ-absent w)))
  (simp only [live-fuel-list List.length list-length-append succ-all-length])
  (omega))
