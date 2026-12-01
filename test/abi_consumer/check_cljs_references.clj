;; CLJS side of the ABI check (design rev 3 §2), run by bin/run-abi-cljs:
;; compiles abi-consumer.fixture for Node without optimization, reads the
;; spindel names its emitted JS references, and requires each one to be a
;; public var that is either documented API or a listed ^:no-doc expansion
;; target (abi_consumer/expansion_targets.edn). Exits nonzero otherwise.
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
(def targets (let [{:keys [clj cljs]} (edn/read-string (slurp (io/file "test/abi_consumer/expansion_targets.edn")))]
               (into clj cljs)))

(defn- resolve-ref
  "[ns-sym var] for a munged JS reference: the longest prefix that names a
   spindel namespace, then the var whose munged name is the next segment;
   nil for a reference to a namespace object itself."
  [ref]
  (let [segs (str/split ref #"\.")]
    (some (fn [k]
            (let [ns-sym (symbol (str/replace (str/join "." (take k segs)) "_" "-"))]
              (when (try (require ns-sym) true (catch Exception _ false))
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

(doseq [{:keys [ref var ok?]} checked]
  (println (if ok? "OK  " "FAIL") ref "->" var))
(println (count checked) "references," (count (remove :ok? checked)) "not allowed")
(shutdown-agents)
(System/exit (if (every? :ok? checked) 0 1))
