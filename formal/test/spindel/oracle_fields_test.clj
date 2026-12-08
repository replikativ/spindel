(ns spindel.oracle-fields-test
  "The oracle compares every projected field (open-questions 17). `oracle/diff` used to compare only
  the fields both projections had, so a field one side stopped projecting dropped out of the
  comparison silently. Now both sides must carry exactly `oracle/projected-fields`; only recorded
  samples older than a field may lack it on the engine side, each only the fields listed for it in
  test/spindel/oracle/legacy-absent.edn (`oracle/*legacy-absent*`, bound per sample by `replay`).
  The live engine (the generated oracle) is held to the full set."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.edn]
            [clojure.java.io :as io]
            [clojure.set :as set]
            [spindel.oracle :as o]
            [spindel.proof.all]))

(defn- row-key-sets
  "[[fields-key field-set] ...] for every row of the projection's row tables."
  [p]
  (for [t o/row-tables
        :let [rows (get p t)]
        :when (map? rows)
        [_ row] rows]
    [(o/row-fields-key t row) (set (keys row))]))

(deftest model-projection-fields
  (doseq [n ["4" "11" "13" "20-parent" "43-root"]
          :let [ws (:worlds (o/replay (o/read-log (str "test/spindel/oracle/log-sample-" n ".edn")) :worlds? true))]]
    (is (seq ws) n)
    (doseq [[k fs] (distinct (mapcat (comp row-key-sets o/world->proj) ws))]
      (is (= (o/projected-fields k) fs) (str "sample " n ", " k)))))

(defn- log-entries
  "A recorded log's entries: a journal, a map with its `:log`, or a family sample file
  (`{:samples {name {:spec {family {:log ...}}}}}`, e.g. log-sample-router.edn)."
  [log]
  (cond (vector? log) log
        (:samples log) (vec (for [[_ {:keys [spec]}] (sort-by key (:samples log)), [_ {l :log}] (sort-by key spec), e l] e))
        (map? log) (or (:log log) [])
        :else []))

(defn- sample-files
  "The recorded logs: the fixtures in test/spindel/oracle itself, not its observation sidecars, a family's world
  table (`-family`), close events (`-events`) or the tables of legacy fixtures."
  []
  (->> (.listFiles (io/file "test/spindel/oracle"))
       (filter #(re-find #"\.edn$" (.getName ^java.io.File %)))
       (remove #(re-find #"observations|-family\.edn$|-events\.edn$|^legacy-(absent|format)\.edn$" (.getName ^java.io.File %)))
       (sort-by str)))

(deftest legacy-format-names-exactly-the-unformatted-fixtures
  (testing "a recorded log states its projection format in its data; test/spindel/oracle/legacy-format.edn names
            exactly the fixtures that do not, so no format-less file reads unnamed and no name outlives its file"
    (let [unformatted (set (for [f (sample-files)
                                 :let [x (clojure.edn/read-string (slurp f))]
                                 :when (vector? x)]
                             (.getCanonicalPath ^java.io.File f)))]
      (is (= unformatted @o/legacy-format-fixtures)))))

(deftest recorded-engine-fields
  (testing "every row of every recorded engine projection carries the projected fields in the
            comparison form (`canon`), at most missing a field its engine did not project yet"
    (let [found (binding [o/*deviations* {}]
                  (reduce (fn [acc [f k fs]] (update acc [f k] (fnil conj #{}) fs)) {}
                          (for [f (sample-files)
                                :let [log (o/read-log (str f))
                                      entries (log-entries log)]
                                p (keep :proj entries)
                                [k fs] (distinct (row-key-sets (o/canon p)))]
                            [(.getName ^java.io.File f) k fs])))]
      (is (< 100 (count found)))
      (doseq [[[f k] sets] (sort-by (comp str key) found)
              :let [want (o/projected-fields k)
                    t (if (vector? k) (first k) k)
                    extra (set/difference (apply set/union sets) want)
                    missing (set/difference want (apply set/intersection sets))]]
        (is (empty? extra) (str f " " k ": fields the model does not project"))
        (is (every? #(contains? (set (get @o/legacy-absent-by-sample f)) [t %]) missing) (str f " " k ": missing " missing)))
      (is (set/subset? (set (keys o/projected-fields)) (set (map second (keys found))))
          "a table no sample exercises"))))

(defn legacy-table
  "{sample-file #{[table field]}}: the projected fields each recorded sample's engine did not
  project, from the samples themselves (comparison form)."
  []
  (binding [o/*deviations* {}]
    (into (sorted-map)
          (for [f (sample-files)
                :let [log (o/read-log (str f))
                      entries (log-entries log)
                      miss (set (for [p (keep :proj entries)
                                      [k fs] (distinct (row-key-sets (o/canon p)))
                                      :let [t (if (vector? k) (first k) k)]
                                      x (set/difference (o/projected-fields k) fs)]
                                  [t x]))]
                :when (seq miss)]
            [(.getName ^java.io.File f) miss]))))

(deftest legacy-absent-per-sample
  (testing "test/spindel/oracle/legacy-absent.edn is exactly what each sample lacks, so a replay of a
            sample tolerates only its own missing fields"
    (is (= (legacy-table) (update-vals @o/legacy-absent-by-sample set)))))

(deftest diff-reports-a-field-one-side-lacks
  (let [ps (map o/world->proj (:worlds (o/replay (o/read-log "test/spindel/oracle/log-sample-4.edn") :worlds? true)))
        p (first (filter #(and (seq (:edges %)) (seq (:tasks %))) ps))
        [id _] (first (:edges p))
        q (update-in p [:edges id] dissoc :marked)]
    (is (= [{:table :edges :id id :field :marked :engine ::o/absent :model (get-in p [:edges id :marked])}]
           (o/diff q p)))
    (testing "a legacy field absent on the engine side is not compared; present, it is"
      (let [[tid _] (first (:tasks p))]
        (binding [o/*legacy-absent* #{[:tasks :local]}]
          (is (empty? (o/diff (update-in p [:tasks tid] dissoc :local) p))))
        (binding [o/*legacy-absent* #{}]
          (is (seq (o/diff (update-in p [:tasks tid] dissoc :local) p))))))))
