(ns spindel.trust
  "What a kernel constant rests on, shared by spindel.trust-test and spindel.status-test.

  - `audit`: one constant's trust report (`ansatz.clj-model.proof/trust-report`, the axioms in its
    kernel dependency closure) as a list of problems; empty when the constant exists and rests only
    on Lean's standard axioms, with no `sorryAx` and no foreign, partial or opaque function.
  - `axiom-users`: one pass over the whole kernel environment: which constants refer to an axiom
    other than the standard ones.
  - `fingerprints`: per constant, a SHA-256 of its type and value (and a recursor's rules), over the
    definitional closure of a theorem's statement, so a change names the constants that changed."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [ansatz.core :as a]
            [ansatz.clj-model.proof :as proof]
            [ansatz.export.writer :as writer]
            [ansatz.kernel.level :as lvl])
  (:import [ansatz.kernel ConstantInfo ConstantInfo$RecursorRule Env Expr Name]
           [java.security MessageDigest]
           [java.util IdentityHashMap LinkedHashSet]))

(def standard-axioms #{"propext" "Quot.sound" "Classical.choice"})

(def init-axiom-users
  "The only constants of the whole environment that refer to an axiom other than Lean's standard
  ones: three unsafe implementation details of Lean's own Init (`lcProof`). No model constant does,
  and nothing refers to `sorryAx`. Checked by spindel.trust-test (every proof loaded) and
  spindel.kernel-replay-test (the model and its kernel-replay certificates)."
  {"lcProof" ["_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold"
              "_private.Init.Data.Array.Basic.0.Array.foldrMUnsafe.fold"
              "unsafeCast._proof_1"]})

(defn env ^Env [] @a/ansatz-env)
(defn lookup ^ConstantInfo [n] (.lookup (env) (Name/fromString (str n))))
(defn cname [^ConstantInfo c] (str (.name c)))

(defn audit
  "Problems with constant `n`: [] when it is a kernel constant whose closure holds only standard
  axioms, no `sorryAx`, and no modelled or opaque foreign function."
  [n]
  (if-not (lookup n)
    [[:missing n]]
    (let [{:keys [axioms modelled opaque]} (proof/trust-report n)]
      (cond-> []
        (seq (:other axioms)) (conj [:axioms n (:other axioms)])
        (seq modelled) (conj [:modelled n modelled])
        (seq opaque) (conj [:opaque n opaque])))))

(defn axiom-users
  "{axiom [constant ...]}: for every axiom other than the standard ones, the constants of the whole
  environment that refer to it directly (in their type or value), sorted."
  []
  (let [cs (.allConstants (env))
        other (set (keep #(when (and (.isAxiom ^ConstantInfo %) (not (standard-axioms (cname %)))) (cname %)) cs))]
    (->> (for [^ConstantInfo c cs
               :when (not (.isAxiom c))
               :let [s (LinkedHashSet.)
                     v (when (#{1 2 3} (int (.tag c))) (.getValue c))]
               :when (do (writer/expr-constants (.type c) s)
                         (when v (writer/expr-constants v s))
                         true)
               ax (distinct (keep #(other (str %)) s))]
           [ax (cname c)])
         (reduce (fn [m [ax n]] (update m ax (fnil conj []) n)) (sorted-map))
         (into (sorted-map) (map (fn [[k v]] [k (vec (sort v))]))))))

;; ---------------------------------------------------------------------------
;; Fingerprints

(defn- sha ^bytes [& parts]
  (let [md (MessageDigest/getInstance "SHA-256")]
    (doseq [p parts]
      (if (bytes? p) (.update md ^bytes p) (.update md (.getBytes (str p) "UTF-8")))
      (.update md (byte 0)))
    (.digest md)))

(defn- hex [^bytes b] (apply str (map #(format "%02x" %) b)))

(defn- levels
  "A constant's universe levels as text (the field is an array, whose own toString is an identity)."
  [ls]
  (pr-str (mapv lvl/->string (seq ls))))

(defn- expr-hash
  "A structural SHA-256 of an expression: tags, constant names and levels, literals, projection
  indices and binder infos; binder names and metadata are left out (they do not change meaning)."
  [^IdentityHashMap memo ^Expr e]
  (or (.get memo e)
      (let [h (fn [x] (expr-hash memo x))
            t (int (.tag e))
            r (case t
                (3) (sha "app" (h (.o0 e)) (h (.o1 e)))
                (4 5) (sha t (str (.o3 e)) (h (.o1 e)) (h (.o2 e)))
                (6) (sha "let" (h (.o1 e)) (h (.o2 e)) (h (.o3 e)))
                (9) (h (.o1 e))
                (10) (sha "proj" (str (.o0 e)) (.longVal e) (h (.o1 e)))
                (2) (sha "const" (str (.o0 e)) (levels (.o1 e)))
                (1) (sha "sort" (lvl/->string (.o0 e)))
                (sha "leaf" t (str e)))]
        (.put memo e r)
        r)))

(defn constant-hash [^ConstantInfo c]
  (let [memo (IdentityHashMap.)]
    (hex (apply sha (cname c) (int (.tag c)) (expr-hash memo (.type c))
                (concat (when (#{1 2 3} (int (.tag c))) [(expr-hash memo (.getValue c))])
                        (when (= 7 (int (.tag c)))
                          (map #(expr-hash memo (.rhs ^ConstantInfo$RecursorRule %)) (.rules c))))))))

(defn statement-closure
  "The constants theorem `t`'s statement mentions, transitively (definitions, inductives and their
  constructors and recursors: no theorem is in it)."
  [t]
  (let [roots (LinkedHashSet.)]
    (writer/expr-constants (.type (lookup t)) roots)
    (writer/closure-constants (env) (mapv str roots))))

(defn fingerprints
  "{constant-name sha256} over the statement closures of `ts`."
  [ts]
  (into (sorted-map) (for [t ts, c (statement-closure t)] [(cname c) (constant-hash c)])))

(defn fingerprint-diff [pinned now]
  (let [ks (fn [m] (set (keys m)))]
    {:changed (vec (sort (filter #(and (contains? pinned %) (not= (pinned %) (now %))) (keys now))))
     :added (vec (sort (remove (ks pinned) (keys now))))
     :removed (vec (sort (remove (ks now) (keys pinned))))}))

(def fingerprints-file "test/spindel/trust_fingerprints.edn")

(defn read-fingerprints [] (edn/read-string (slurp fingerprints-file)))

(defn write-fingerprints!
  "Re-pin after a reviewed change of what the headline statements mean."
  [ts]
  (spit fingerprints-file
        (str ";; spindel.trust/fingerprints of spindel.trust-test/headlines: constant -> SHA-256 of its type and value\n{"
             (apply str (interpose "\n " (for [[k v] (fingerprints ts)] (str (pr-str k) " " (pr-str v)))))
             "}\n"))
  (count (read-fingerprints)))
