;; CLJS side of the ABI check (design rev 3 §2), run by bin/run-abi-cljs:
;; compiles abi-consumer.fixture for Node without optimization, reads the
;; spindel names its emitted JS references, and requires each one to be a
;; public var that is either documented API, a listed ^:no-doc expansion
;; target or a listed ^:no-doc direct call (abi_consumer/expansion_targets.edn).
;; Exits nonzero otherwise.
(require '[cljs.build.api :as cljs]
         '[clojure.edn :as edn]
         '[clojure.java.io :as io]
         '[clojure.string :as str])

(def out "target/abi-none")
(cljs/build "test-cljs/org/replikativ/spindel/tests/abi_node.cljs"
            {:main 'org.replikativ.spindel.tests.abi-node :target :nodejs :optimizations :none
             :output-dir (str out "/out") :output-to (str out "/main.js")})

(def js (slurp (io/file out "out/abi_consumer/fixture.js")))
(def refs (set (re-seq #"org\.replikativ\.spindel\.[A-Za-z0-9_$.]+" js)))
(def targets (let [{:keys [clj cljs direct]} (edn/read-string (slurp (io/file "test/abi_consumer/expansion_targets.edn")))]
               (into clj (concat cljs direct))))

(defn- resolve-ref
  "[ns-sym var label] for a munged JS reference: the longest prefix that
   names a spindel namespace with a JVM source (required, so a broken one
   fails the check), then the var whose munged name is the next segment;
   [ns-sym nil nil] for the namespace object itself; nil when no prefix has
   a JVM source (reported as unresolved)."
  [ref]
  (let [segs (str/split ref #"\.")]
    (some (fn [k]
            (let [ns-sym (symbol (str/replace (str/join "." (take k segs)) "_" "-"))]
              (when (or (find-ns ns-sym)
                        (some? (io/resource (str (str/replace (munge (str ns-sym)) "." "/") ".cljc")))
                        (some? (io/resource (str (str/replace (munge (str ns-sym)) "." "/") ".clj"))))
                (require ns-sym)
                (if-let [v (nth segs k nil)]
                  [ns-sym (some (fn [[s var]] (when (= (munge (str s)) v) var)) (ns-interns ns-sym))
                   (str ns-sym "/" v)]
                  [ns-sym nil nil]))))
          (range (count segs) 3 -1))))

(def checked
  (for [ref (sort refs)
        :let [[ns-sym var label] (resolve-ref ref)]
        :when label]
    (let [qual (when var (symbol (str ns-sym) (str (:name (meta var)))))]
      {:ref ref :var (or qual label)
       :ok? (boolean (and var (not (:private (meta var)))
                          (or (not (:no-doc (meta var))) (contains? targets qual))))})))

(def unresolved
  ;; a reference whose namespace no JVM source provides fails, not skips
  (for [ref (sort refs) :when (nil? (resolve-ref ref))]
    ref))

(def cljs-only (:cljs (edn/read-string (slurp (io/file "test/abi_consumer/expansion_targets.edn")))))
(def emitted (set (keep :var checked)))
(def unused-cljs (remove emitted cljs-only))

(doseq [r unresolved] (println "FAIL unresolved" r))
(doseq [t unused-cljs] (println "FAIL listed :cljs target not emitted" t))
(doseq [{:keys [ref var ok?]} checked]
  (println (if ok? "OK  " "FAIL") ref "->" var))
(println (count checked) "references," (count (remove :ok? checked)) "not allowed")
(shutdown-agents)
(System/exit (if (and (every? :ok? checked) (empty? unresolved) (empty? unused-cljs)) 0 1))
