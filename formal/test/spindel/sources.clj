(ns spindel.sources
  "The namespaces of formal/'s source roots, read from their files without loading them. Shared by
  spindel.proof-layout-test (the aggregator inventory, the model/proof split) and spindel.ci (the
  proof shards), so both see the same set.

  Every JVM source file (.clj, .cljc) under a root is a namespace: it holds an `ns` form naming the
  namespace its path gives. A file that does not is an error, so no file escapes an inventory.
  Only roots named in `scripts` may hold generator scripts: a file there without an `ns` form is
  skipped, and one whose `ns` names another namespace than its path is kept under that name."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]))

(defn- jvm-sources [root]
  (sort-by str (filter #(and (.isFile ^java.io.File %) (re-find #"\.cljc?$" (str %))) (file-seq (io/file root)))))

(defn- ns-form
  "The first `ns` form of file `f` (forms before it, such as a `comment`, are read and skipped),
  or nil when it has none."
  [f]
  (with-open [r (java.io.PushbackReader. (io/reader f))]
    (binding [*read-eval* false]
      (loop []
        (let [x (read {:read-cond :allow :features #{:clj} :eof ::eof} r)]
          (cond (= ::eof x) nil
                (and (seq? x) (= 'ns (first x))) x
                :else (recur)))))))

(defn- path-ns
  "The namespace a file's path under `root` gives."
  [root f]
  (let [rel (subs (str f) (inc (count (str (io/file root)))))]
    (-> rel (str/replace #"\.cljc?$" "") (str/replace "/" ".") (str/replace "_" "-") symbol)))

(defn- libspec?
  "As clojure.core: a lib is a symbol, or a vector `[lib]` or `[lib :option ...]`. Any other
  vector or list is a prefix group `(prefix libspec ...)` or `[prefix libspec ...]`."
  [x]
  (or (symbol? x)
      (and (vector? x) (or (nil? (second x)) (keyword? (second x))))))

(defn- libspec-names
  "The namespaces one argument of a `:require` or `:use` clause loads: a libspec, or a prefix
  group (a list or vector whose second element is a libspec)."
  [prefix spec]
  (let [full (fn [s] (if prefix (symbol (str prefix "." s)) s))]
    (cond (libspec? spec) [(full (if (vector? spec) (first spec) spec))]
          (and (sequential? spec) (symbol? (first spec)))
          (mapcat #(libspec-names (full (first spec)) %) (rest spec))
          :else [])))

(defn ns-requires
  "The namespaces an `ns` form loads through its `:require` and `:use` clauses."
  [form]
  (set (for [clause form :when (and (seq? clause) (#{:require :use} (first clause)))
             spec (rest clause)
             n (libspec-names nil spec)]
         n)))

(defn namespaces
  "{ns {:file f :requires #{ns ...}}} for every JVM source file under `roots`. Throws for a file
  that is not a namespace (no `ns` form, or one naming another namespace than its path) under a
  root not in `scripts`, and for a namespace defined twice."
  ([roots] (namespaces roots #{}))
  ([roots scripts]
   (reduce (fn [m [root f]]
             (let [form (ns-form f)
                   n (when form (second form))]
               (cond
                 (and (nil? form) (contains? scripts root)) m
                 (nil? form) (throw (ex-info (str f " is not a namespace: it has no ns form") {:file (str f)}))
                 (and (not= n (path-ns root f)) (not (contains? scripts root)))
                 (throw (ex-info (str f " defines " n ", not the namespace its path gives") {:file (str f) :ns n}))
                 (contains? m n) (throw (ex-info (str n " is defined twice") {:files [(:file (m n)) (str f)]}))
                 :else (assoc m n {:file (str f) :requires (ns-requires form)}))))
           {}
           (for [root roots, f (jvm-sources root)] [root f]))))
