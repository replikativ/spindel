(ns spindel.trust-test
  "The trust base of the model (open-questions 15, 18); the shared code is spindel.trust.

  - `environment-axioms`: one pass over the whole kernel environment, every constant loaded: no
    constant refers to `sorryAx` (a `(sorry)` only warns when its namespace loads, so this is what
    makes \"no sorry\" a gate), and only three of Init's own unsafe helpers refer to `lcProof`; every
    other axiom use is a standard one.
  - `headline-axioms`: each headline's own trust report is clean, and uses the axioms pinned in
    `axioms-used`. Every theorem STATUS.md names is audited the same way by spindel.status-test.
  - `headline-statements`: the pretty-printed types of the headlines, the bodies of `inv` and
    `sysinv` and `WorldReach`'s constructors are pinned: adding a premise or dropping a conjunct
    fails here, readably.
  - `headline-meaning`: per constant of the headline statements' definitional closure, a SHA-256 of
    its type and value, pinned in test/spindel/trust_fingerprints.edn. Any change to what a headline
    means, down to one part's predicate or one transition, fails with the constants changed, added
    and removed. When intended, review them and re-pin: `(spindel.trust/write-fingerprints!
    spindel.trust-test/headlines)`."
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.clj-model.proof :as proof]
            [ansatz.surface.pp :as pp]
            [spindel.trust :as trust]
            [spindel.top]
            [spindel.layer2.top]
            [spindel.layer2.mvcc]))

(def headlines '[inv-empty inv-step reach-inv reach-d0 reach-i4 reach-l1 sys-reach-inv sys-reach-rinv mv-refinement])

(def init-axiom-users
  "The only constants of the whole environment that refer to an axiom other than Lean's standard
  ones: three unsafe implementation details of Lean's own Init (`lcProof`). No model constant does,
  and nothing refers to `sorryAx`."
  {"lcProof" ["_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold"
              "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold"
              "unsafeCast._proof_1"]})

(deftest environment-axioms
  (is (= init-axiom-users (trust/axiom-users))))

(def axioms-used
  "The standard axioms each headline's closure uses (checked so that a change shows)."
  '{inv-empty []
    inv-step ["Classical.choice" "Quot.sound" "propext"]
    reach-inv ["Classical.choice" "Quot.sound" "propext"]
    reach-d0 ["Classical.choice" "Quot.sound" "propext"]
    reach-i4 ["Classical.choice" "Quot.sound" "propext"]
    reach-l1 ["Classical.choice" "Quot.sound" "propext"]
    sys-reach-inv ["Classical.choice" "Quot.sound" "propext"]
    sys-reach-rinv ["propext"]
    mv-refinement ["Classical.choice" "Quot.sound" "propext"]})

(deftest headline-axioms
  (doseq [t headlines]
    (is (= [] (trust/audit t)) (str t))
    (is (= (axioms-used t) (:standard (:axioms (proof/trust-report t)))) (str t))))

(defn type-text [n] (pp/pp (trust/env) (.type (trust/lookup n))))
(defn value-text [n] (pp/pp (trust/env) (.getValue (trust/lookup n))))
(defn ctor-texts [n] (mapv #(pp/pp (trust/env) (.type (trust/lookup %))) (.ctors (trust/lookup n))))

(def pinned-types
  {'inv-empty "@Eq.{1} Bool (inv empty-world) Bool.true"
   'inv-step "∀ (w : World), ∀ (it : Item), ∀ (c : @Eq.{1} Bool (inv w) Bool.true), @Eq.{1} Bool (inv (world-step w it).0) Bool.true"
   'reach-inv "∀ (w : World), ∀ (b : WorldReach w), @Eq.{1} Bool (inv w) Bool.true"
   'reach-d0 "∀ (w : World), ∀ (b : WorldReach w), @Eq.{1} Bool (Nat.ble (tbl-count RunRow run-slice w.3) 1) Bool.true"
   'reach-i4 "∀ (w : World), ∀ (r : RunRow), ∀ (c : WorldReach w), ∀ (d : List.Mem RunRow r w.3), ∀ (e : @Eq.{1} Bool (run-alive r) Bool.true), @Eq.{1} Bool (in-live w r.0) Bool.true"
   'reach-l1 "∀ (w : World), ∀ (y : Nat), ∀ (c : WorldReach w), ∀ (d : List.Mem Nat y (all-ids w)), ∀ (e : @Eq.{1} Bool (in-live w y) Bool.false), @Eq.{1} Bool (Bool.or (in-cleanup-rows w y) (Bool.or (admitted w y) (reach-mem y (storage w)))) Bool.true"
   'sys-reach-inv "∀ (cells : Nat → Cell), ∀ (pubs : Nat → Pub), ∀ (c : SysReach cells pubs), sysinv cells pubs"
   'sys-reach-rinv "∀ (cells : Nat → Cell), ∀ (pubs : Nat → Pub), ∀ (c : SysReach cells pubs), rinv cells"
   'mv-refinement "∀ (s : MSt), ∀ (u : Nat), ∀ (i : Nat), ∀ (d : MReach mv-init s), ∀ (e : @Eq.{1} Bool (s.4 u) Bool.true), ∀ (f : @Eq.{1} Bool (s.7 u i) Bool.true), @Eq.{1} (Option Nat) (mv-res s.0 s.2 u (s.3 u) i) (Option.some Nat (s.8 u i))"})

(def pinned-values
  {'inv "fun (w : World) => Bool.and (chain w) (Bool.and (i5-seen w) (Bool.and (inv-i9 w) (Bool.and (inv-i10-slice w) (i3 w))))"
   'sysinv "fun (cells : Nat → Cell) => fun (pubs : Nat → Pub) => And (sinv cells) (And (pinv pubs) (And (cinv cells) (And (qsinv cells) (And (qpinv pubs) (jinv cells)))))"})

(def pinned-ctors
  {'WorldReach ["∀ (w : World), ∀ (e : @Eq.{1} World w empty-world), WorldReach w"
                "∀ (w : World), ∀ (it : Item), ∀ (r : WorldReach w), WorldReach (world-step w it).0"
                "∀ (w : World), ∀ (r : WorldReach w), WorldReach (bump w)"]})

(deftest headline-statements
  (doseq [[n s] pinned-types] (is (= s (type-text n)) (str n)))
  (doseq [[n s] pinned-values] (is (= s (value-text n)) (str n)))
  (doseq [[n s] pinned-ctors] (is (= s (ctor-texts n)) (str n)))
  (testing "SysReach and MReach: constructor count (their guards are covered by headline-meaning)"
    (is (= 32 (count (.ctors (trust/lookup 'SysReach)))))
    (is (= 10 (count (.ctors (trust/lookup 'MReach)))))))

(deftest headline-meaning
  (let [now (trust/fingerprints headlines)]
    (is (not-any? #(.isThm (trust/lookup %)) (keys now)) "a theorem in a statement's closure")
    (is (= {:changed [] :added [] :removed []} (trust/fingerprint-diff (trust/read-fingerprints) now))
        "the meaning of a headline statement changed: review these constants and re-pin")))
