(ns org.replikativ.spindel.tests.facade-test
  "The public facade `org.replikativ.spindel.core` over the implementation
   namespaces: its name table, the layering rule, forwarding macros that
   compile like the implementation's, the public keywords and the removed
   `*world*` spelling."
  (:refer-clojure :exclude [await])
  (:require [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.tools.reader :as reader]
            [clojure.tools.reader.reader-types :as reader-types]
            [clojure.walk :as walk]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.impl.cps :as ms]
            [org.replikativ.spindel.impl.engine :as impl]))

(def ^:private facade 'org.replikativ.spindel.core)

(defn- documented-publics
  "The public vars of `ns` that are API: not ^:no-doc, not a deftype or
   record constructor."
  [ns]
  (into (sorted-set)
        (comp (remove (fn [[_ v]] (:no-doc (meta v))))
              (map key)
              (remove #(str/starts-with? (name %) "->"))
              ;; a proxy class the reader interns under its dotted name
              (remove #(str/includes? (name %) ".")))
        (ns-publics ns)))

(deftest the-name-table-covers-every-export
  (testing "every entry resolves to the implementation's own value or a forwarding macro"
    (doseq [[pub target] ms/public-names]
      (let [pv (find-var pub) tv (find-var target)]
        (is (some? tv) (str target " exists"))
        (is (some? pv) (str pub " exists"))
        (when (and pv tv)
          (if (:macro (meta tv))
            (is (:macro (meta pv)) (str pub " forwards a macro"))
            (is (identical? @pv @tv) (str pub " is the implementation's value")))
          (is (= (:doc (meta tv)) (:doc (meta pv))) (str pub " has its doc"))
          (is (= (:arglists (meta tv)) (:arglists (meta pv))) (str pub " has its arglists"))))))
  (testing "the facade defines exactly the table"
    (is (= (into (sorted-set) (map (comp symbol name)) (keys ms/public-names))
           (into (sorted-set) (keys (ns-publics facade))))))
  (testing "every documented var of an implementation namespace is exported, once"
    (let [exported (group-by (comp symbol namespace) (vals ms/public-names))
          ;; the world var cannot be re-exported (with-world, current-world)
          not-exported {'org.replikativ.spindel.impl.engine '#{*world*}}]
      (doseq [[ns _] ms/exports]
        (is (= (set/difference (documented-publics ns) (not-exported ns #{}))
               (into (sorted-set) (map (comp symbol name)) (exported ns)))
            (str ns))))
    (is (= (count ms/public-names) (count (set (map name (keys ms/public-names))))))))

(defn- ns-form [f features]
  (with-open [r (java.io.PushbackReader. (io/reader f))]
    (binding [*read-eval* false]
      (read {:read-cond :allow :features features} r))))

(defn- required-namespaces
  "The namespaces an `ns` form loads (:require, :require-macros, :use),
   excluding `:as-alias` entries, which load nothing."
  [form]
  (for [clause (rest form)
        :when (and (seq? clause) (#{:require :require-macros :use} (first clause)))
        spec (rest clause)
        lib (cond (symbol? spec) [spec]
                  (and (vector? spec) (some #{:as-alias} spec)) []
                  (vector? spec) (if (and (next spec) (not (keyword? (second spec))))
                                   (map #(symbol (str (first spec) "." (if (vector? %) (first %) %))) (rest spec))
                                   [(first spec)])
                  :else [])]
    lib))

(deftest no-library-namespace-requires-the-facade
  (doseq [f (file-seq (io/file "src"))
          :when (re-find #"\.clj[cs]?$" (.getName f))
          features (cond (str/ends-with? (.getName f) ".cljc") [#{:clj} #{:cljs}]
                         (str/ends-with? (.getName f) ".cljs") [#{:cljs}]
                         :else [#{:clj}])
          :let [form (ns-form f features)]
          :when (not= facade (second form))]
    (is (not (some #{facade} (required-namespaces form)))
        (str (.getPath f) " " features " requires the facade"))))

(defn- normalized
  "`form` with generated symbols (gensyms, auto-gensyms) made equal."
  [form]
  (walk/postwalk (fn [x] (if (and (symbol? x) (re-find #"\d{3,}" (name x))) 'G x)) form))

(def ^:private this-ns *ns*)

(defn- expand [form] (binding [*ns* this-ns] (walk/macroexpand-all form)))

(deftest forwarding-macros-compile-like-the-implementation
  (let [at (fn [form] (with-meta form {:line 7 :column 11}))]
    (testing "same expansion and site id as the implementation's spelling"
      (doseq [[pub impl-form]
              [['(sp/spin (sp/await x) (sp/track y)) '(impl/spin (impl/await x) (impl/track y))]
               ['(sp/task (sp/with-scope (sp/await-all [x]))) '(impl/task (impl/with-scope (impl/await-all [x])))]
               ['(sp/task-with {} (sp/with-path [:p] (sp/sleep 1))) '(impl/task-with {} (impl/with-path [:p] (impl/sleep 1)))]
               ['(sp/aseq [s 0] (sp/await-any [x])) '(impl/aseq [s 0] (impl/await-any [x]))]]]
        (let [e1 (expand (at pub))
              e2 (expand (at impl-form))]
          (is (= (normalized e1) (normalized e2)) (str pub))))
      (is (= {:line 7 :column 11} (binding [*ns* this-ns] (meta (macroexpand-1 (at '(sp/spin 1))))))
          "the position is kept"))
    (binding [*ns* this-ns]
      (testing "effects are recognized under both spellings"
        (is (ms/effectful? nil '(sp/await x)))
        (is (ms/effectful? nil '(impl/await x)))
        (is (not (ms/effectful? nil '(sp/spin (sp/await x)))) "a nested body is its own scope")
        (is (ms/region-operation? 'org.replikativ.spindel.core/signal))
        (is (ms/region-operation? 'org.replikativ.spindel.core/with-scope)))
      (testing "the world var is bound by with-world"
        (is (= `(binding [impl/*world* ~'w] 1) (macroexpand-1 (macroexpand-1 '(sp/with-world w 1)))
               (macroexpand-1 '(impl/with-world w 1))))
        (let [w (sp/world)]
          (try (is (identical? w (sp/with-world w (sp/current-world))))
               (finally (sp/release-world! w))))))))

(deftest the-facade-has-no-world-var
  (is (nil? (find-var 'org.replikativ.spindel.core/*world*)))
  (is (thrown? Exception (eval '(binding [org.replikativ.spindel.core/*world* nil] nil)))))

(deftest public-keywords-keep-the-facade-namespace
  (testing "the engine spells its keywords in the facade's namespace"
    (let [src (slurp (io/file "src/org/replikativ/spindel/impl/engine.cljc"))]
      (is (empty? (re-seq #"(?<![\w:/])::[a-zA-Z]" src)) "no keyword of the engine's own namespace")
      (is (re-find #":org\.replikativ\.spindel\.core/refuse" src))))
  (testing "a merge resolver's ::sp/refuse refuses the merge"
    (doseq [[resolve merged? value] [[(fn [& _] ::sp/refuse) false 1] [(fn [_ _ p c] (+ p c)) true 11]]]
      (let [w (sp/world)]
        (try
          (let [s (sp/with-world w (sp/signal 0))
                c (sp/fork! w {:mergeable? true})]
            (sp/write! (sp/in-world c s) 10)
            (sp/write! s 1)
            (sp/seal! c)
            (is (= merged? (sp/merge! w c {:resolve resolve})))
            (is (= value (sp/value s 1000 ::timeout))))
          (finally (sp/release-world! w)))))))

;; ---------------------------------------------------------------------------
;; The CLJS gate: ClojureScript only warns about an undeclared var, so a
;; binding of the removed `<facade>/*world*` would compile there and bind
;; nothing the engine reads.

(defn- facade-aliases
  "The aliases of the facade in the libspecs of `text`'s ns form, read as
   ClojureScript (prefix lists, `:refer [...]` anywhere, any whitespace)."
  [text]
  (let [ns-form (binding [reader/*read-eval* false
                          reader/*default-data-reader-fn* (fn [_ v] v)]
                  ;; read through to the ns form; a parse failure throws.
                  ;; tools.reader selects only the given features (the JVM
                  ;; reader always adds :clj)
                  (let [r (reader-types/string-push-back-reader text)
                        eof (Object.)]
                    (loop []
                      (let [form (reader/read {:read-cond :allow :features #{:cljs} :eof eof} r)]
                        (cond (identical? eof form) nil
                              (and (seq? form) (= 'ns (first form))) form
                              :else (recur))))))
        specs (when (and (seq? ns-form) (= 'ns (first ns-form)))
                (for [clause (rest ns-form)
                      :when (and (seq? clause) (#{:require :require-macros} (first clause)))
                      spec (rest clause)
                      spec (if (and (sequential? spec) (symbol? (first spec)) (some sequential? (rest spec))
                                    (not (some keyword? (rest spec))))
                             ;; a prefix list: (prefix [suffix :as a] ...)
                             (for [s (rest spec) :when (sequential? s)]
                               (into [(symbol (str (first spec) "." (first s)))] (rest s)))
                             [spec])]
                  spec))]
    (into #{"org.replikativ.spindel.core"}
          (keep (fn [spec]
                  (when (and (vector? spec) (= 'org.replikativ.spindel.core (first spec)))
                    (some (fn [[k v]] (when (#{:as :as-alias} k) (str v))) (partition 2 (rest spec))))))
          specs)))

(defn- world-var-lines
  "The lines of `text` that spell `<alias>/*world*` for an alias of the facade."
  [text]
  (let [aliases (facade-aliases text)]
    (for [[i line] (map-indexed vector (str/split-lines text))
          [_ a] (re-seq #"([\w.-]+)/\*world\*" line)
          :when (aliases a)]
      [(inc i) (str/trim line)])))

(defn world-var-spellings
  "Occurrences of `<alias>/*world*` (alias of the facade) or the qualified
   facade name in the ClojureScript sources (.cljs, .cljc) under `roots`."
  [roots]
  (for [root roots
        f (file-seq (io/file root))
        :when (re-find #"\.clj[cs]$" (.getName f))
        [n line] (try (world-var-lines (slurp f))
                      (catch Exception e [[0 (str "unreadable: " (ex-message e))]]))]
    (str (.getPath f) ":" n ": " line)))

(deftest the-gate-reads-libspecs
  (doseq [[label text] [["plain" "(ns a (:require [org.replikativ.spindel.core :as sp]))\n(binding [sp/*world* w])"]
                        ["whitespace" "(ns a (:require [ \n org.replikativ.spindel.core\n :refer [spin]\n :as  sp]))\n(binding [sp/*world* w])"]
                        ["prefix list" "(ns a (:require (org.replikativ.spindel [core :as sp])))\n(binding [sp/*world* w])"]
                        ["qualified" "(ns a)\n(binding [org.replikativ.spindel.core/*world* w])"]
                        ["after a leading form" "(comment x)\n(ns a (:require [org.replikativ.spindel.core :as sp]))\n(binding [sp/*world* w])"]
                        ["after a keyword" ":org.replikativ.spindel.tests.facade-test/eof\n(ns a (:require [org.replikativ.spindel.core :as sp]))\n(binding [sp/*world* w])"]
                        ["reader conditional" "(ns a (:require #?(:clj [org.replikativ.spindel.impl.engine :as sp] :cljs [org.replikativ.spindel.core :as sp])))\n(binding [sp/*world* w])"]]]
    (is (= 1 (count (world-var-lines text))) label))
  (is (empty? (world-var-lines "(ns a (:require [org.replikativ.spindel.impl.engine :as sp]))\n(binding [sp/*world* w])"))
      "the implementation's var is not the removed spelling")
  (is (thrown? Exception (world-var-lines "(ns a (:require [org.replikativ.spindel.core :as sp])")) "a parse failure surfaces"))

(deftest no-clojurescript-source-binds-the-removed-world-var
  (is (empty? (world-var-spellings ["src" "test" "test-cljs" "dev" "examples"]))))
