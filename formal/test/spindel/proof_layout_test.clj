(ns spindel.proof-layout-test
  "The split between the executable model (src/) and its proofs (proof/); see README, \"Layout\".

  - Every namespace under proof/ is required by spindel.proof.all, so `clojure -M:test` kernel-checks
    every theorem, and every top-level `(a/theorem NAME` written under proof/ is then a kernel constant.
  - Nothing under src/ states a theorem or requires a proof namespace, and the namespaces the oracle
    (`clojure -M:oracle`, spindel.oracle.generated) loads reach no proof namespace: the oracle runs the
    same definitions the theorems are about without re-checking the proofs."
  (:require [ansatz.core :as a]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [spindel.proof.all]))

(defn- clj-files [root]
  (sort-by str (filter #(re-find #"\.cljc?$" (str %)) (file-seq (io/file root)))))

(defn- ns-form [f]
  (with-open [r (java.io.PushbackReader. (io/reader f))]
    (binding [*read-eval* false] (read {:read-cond :allow} r))))

(defn- ns-requires [form]
  (set (for [clause form :when (and (seq? clause) (= :require (first clause)))
             entry (rest clause)]
         (if (vector? entry) (first entry) entry))))

(defn- proof-ns? [sym] (str/starts-with? (name sym) "spindel.proof."))

(defn- graph [roots]
  (into {} (for [root roots, f (clj-files root)
                 :let [form (ns-form f)] :when (and (seq? form) (= 'ns (first form)))]
             [(second form) (ns-requires form)])))

(deftest aggregator-requires-every-proof-namespace
  (let [all (ns-requires (ns-form (io/file "proof/spindel/proof/all.clj")))
        nses (set (keys (dissoc (graph ["proof"]) 'spindel.proof.all)))]
    (is (= nses all))))

(deftest every-written-theorem-is-checked
  (let [names (for [f (clj-files "proof"), line (str/split-lines (slurp f))
                    :let [m (re-find #"^\(a/theorem ([^\s\[\]()]+)" line)] :when m]
                (second m))
        missing (remove #(.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString %)) names)]
    (is (< 5000 (count names)))
    (is (empty? missing))))

(deftest model-loads-no-proof
  (doseq [f (clj-files "src")]
    (is (not (re-find #"\(a/(theorem|deftheorem) " (slurp f))) (str f " states a theorem"))
    (is (not-any? proof-ns? (ns-requires (ns-form f))) (str f " requires a proof namespace"))))

(deftest oracle-loads-no-proof
  (let [g (graph ["src" "test"])
        reach (loop [seen #{} todo ['spindel.oracle.generated 'spindel.oracle.fork-write]]
                (if-let [n (peek todo)]
                  (if (seen n) (recur seen (pop todo)) (recur (conj seen n) (into (pop todo) (g n))))
                  seen))]
    (is (contains? reach 'spindel.layer2.sys))
    (is (empty? (filter proof-ns? reach)))))
