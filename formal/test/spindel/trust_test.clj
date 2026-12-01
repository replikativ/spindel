(ns spindel.trust-test
  "The trust base of the headline theorems (open-questions 15, 18).

  - `headline-axioms`: the kernel dependency closure of every headline theorem holds no `sorryAx`
    and no axiom beyond Lean's standard ones (`ansatz.clj-model.proof/trust-report`, which walks
    `ansatz.export.writer/closure-constants`). An `a/foreign` function, a `^:partial` definition, a
    `(sorry)` anywhere below a headline, or an `a/axiom` fails it. A `(sorry)` only warns when its
    namespace loads, so this is the check that makes \"no sorry\" a gate.
  - `headline-statements`: the pretty-printed type of each headline theorem, of `inv` and
    `sysinv`, and of the reachability constructors, are pinned. Adding a premise, dropping a
    conjunct of `inv`, or weakening a constructor's guard fails it.
  - `headline-meaning`: a SHA-256 over the lean4export serialization of every definition the
    headline statements mention, transitively (no theorem is in that closure). Any change to what a
    headline means, down to one part's predicate or one transition, fails it. When the change is
    intended, review it and re-pin with `(fingerprints)`."
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.core :as a]
            [ansatz.clj-model.proof :as proof]
            [ansatz.export.writer :as writer]
            [ansatz.surface.pp :as pp]
            [spindel.top]
            [spindel.layer2.top]
            [spindel.layer2.mvcc])
  (:import [ansatz.kernel ConstantInfo Env Name]
           [java.util LinkedHashSet]))

(def headlines '[inv-step reach-inv reach-d0 sys-reach-inv sys-reach-rinv mv-refinement])

(def standard-axioms #{"propext" "Quot.sound" "Classical.choice"})

(defn- env ^Env [] @a/ansatz-env)
(defn- lookup ^ConstantInfo [n] (.lookup (env) (Name/fromString (str n))))

(deftest headline-axioms
  (doseq [t headlines]
    (testing (str t)
      (is (some? (lookup t)))
      (let [{:keys [axioms modelled opaque]} (proof/trust-report t)
            closure (writer/closure-constants (env) [(str t)])]
        (is (empty? (:other axioms)) "an axiom other than Lean's standard ones")
        (is (every? standard-axioms (:standard axioms)))
        (is (not-any? #(= "sorryAx" (str (.name ^ConstantInfo %))) closure) "sorryAx")
        (is (empty? modelled) "a modelled foreign function")
        (is (empty? opaque) "an opaque Clojure callee")))))

(def axioms-used
  "The standard axioms each headline's closure uses (informational; checked so a change shows)."
  '{inv-step ["Classical.choice" "Quot.sound" "propext"]
    reach-inv ["Classical.choice" "Quot.sound" "propext"]
    reach-d0 ["Classical.choice" "Quot.sound" "propext"]
    sys-reach-inv ["Classical.choice" "Quot.sound" "propext"]
    sys-reach-rinv ["propext"]
    mv-refinement ["Classical.choice" "Quot.sound" "propext"]})

(deftest headline-axioms-pinned
  (doseq [[t ax] axioms-used]
    (is (= ax (:standard (:axioms (proof/trust-report t)))) (str t))))

(defn type-text [n] (pp/pp (env) (.type (lookup n))))
(defn value-text [n] (pp/pp (env) (.getValue (lookup n))))
(defn ctor-texts [n] (mapv #(pp/pp (env) (.type (.lookup (env) ^Name %))) (.ctors (lookup n))))

(def pinned-types
  {'inv-empty "@Eq.{1} Bool (inv empty-world) Bool.true"
   'inv-step "∀ (w : World), ∀ (it : Item), ∀ (c : @Eq.{1} Bool (inv w) Bool.true), @Eq.{1} Bool (inv (world-step w it).0) Bool.true"
   'reach-inv "∀ (w : World), ∀ (b : WorldReach w), @Eq.{1} Bool (inv w) Bool.true"
   'reach-d0 "∀ (w : World), ∀ (b : WorldReach w), @Eq.{1} Bool (Nat.ble (tbl-count RunRow run-slice w.3) 1) Bool.true"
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
    (is (= 31 (count (.ctors (lookup 'SysReach)))))
    (is (= 10 (count (.ctors (lookup 'MReach)))))))

(defn fingerprint
  "SHA-256 of the lean4export NDJSON of the closure of the constants theorem `t`'s type mentions,
  and the closure's size. That closure is definitions, inductives and structures only."
  [t]
  (let [roots (LinkedHashSet.)
        _ (writer/expr-constants (.type (lookup t)) roots)
        roots (mapv str roots)
        closure (writer/closure-constants (env) roots)
        sw (java.io.StringWriter.)
        _ (writer/write-closure! (env) roots sw)
        md (java.security.MessageDigest/getInstance "SHA-256")]
    {:theorems (count (filter #(.isThm ^ConstantInfo %) closure))
     :constants (count closure)
     :sha256 (apply str (map #(format "%02x" %) (.digest md (.getBytes (str sw) "UTF-8"))))}))

(defn fingerprints [] (into (sorted-map) (map (juxt identity fingerprint)) headlines))

(def pinned-fingerprints
  '{inv-step {:constants 1648 :sha256 "32c9b098a3b12a0448c1f178c16c45e1ad33d1ecc27722956f92947e06699f91"}
    mv-refinement {:constants 175 :sha256 "6013f1115608c1578b8c3ad851a3edab8d07ec8f1edeb34889d71d255f3bf357"}
    reach-d0 {:constants 1367 :sha256 "223f267d2070293fa1a3ba6a5c391a4a9e0efd8d8435679ace7c012c54db22a9"}
    reach-inv {:constants 1654 :sha256 "08eef49ad7fd60a70a3fcba083686fcb509d19cf2de0146d186c7f42fdb0dbe2"}
    sys-reach-inv {:constants 1880 :sha256 "eba0818a8e4c27fabd4743ca29fa5fac409380fd5962a3335ab05e3cbb6d4f3a"}
    sys-reach-rinv {:constants 1562 :sha256 "fe6f3ad08168607857d1d732eaf704fb932d9e743dfb37528a16dcc9c91409d7"}})

(deftest headline-meaning
  (doseq [[t fp] (fingerprints)]
    (is (zero? (:theorems fp)) (str t ": a theorem in the definitional closure"))
    (is (= (get pinned-fingerprints t) (dissoc fp :theorems))
        (str t ": the meaning of the statement changed; review the change and re-pin (fingerprints)"))))
