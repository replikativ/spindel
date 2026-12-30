(ns org.replikativ.spindel.stores.publication-test
  "Exercise real revision-fenced writers, including a change after preflight."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [datahike.api :as d]
            [geschichte.repo :as repo]
            [org.replikativ.spindel.core :as sp :refer [task]]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.yggdrasil :as y]
            [yggdrasil.adapters.datahike :as dh]
            [yggdrasil.adapters.geschichte :as gs]
            [yggdrasil.convergent.gset :as g]))

(defn- close! [x]
  (is (= :deleted (:status (stores/await-closed (stores/close! x) 10000)))))

(defn- write! [world sid f]
  (is (= :ok (sp/value (sp/with-world world (task (stores/write sid f))) 10000 ::timeout))))

(deftest durable-cut
  (let [base (g/gset "memory")
        root (sp/world)
        store (y/world-store base {:exclusive? true})]
    (stores/register! root :memory store)
    (try
      (let [child (stores/fork! root)]
        (write! child :memory (fn [w] (swap! w g/conj :private) :ok))
        (let [review (stores/changes child)
              _ (is (thrown? Exception (stores/publication-plan review [:memory])))
              {:keys [holder changes]} @(stores/retain! review)]
          (close! child)
          (try
            (is (= #{:private} (stores/view-change changes :memory :after g/elements)))
            (is (= #{} (stores/view-in root :memory g/elements)))
            (is (= :failed (:status @(stores/publish! root changes (stores/publication-plan changes [:memory])))))
            (finally (close! holder)))))
      (is (empty? (stores/leftovers store)))
      (finally (close! root)))))

(defn- db [f]
  (let [cfg {:store {:backend :memory :id (random-uuid)} :schema-flexibility :read}]
    (d/create-database cfg)
    (let [conn (d/connect cfg)]
      (try (f conn)
           (finally (d/release conn true) (d/delete-database cfg))))))

(defn- transact [x]
  (fn [conn] (d/transact conn [{:n x}]) :ok))

(defn- exercise [mode left right]
  (let [root (sp/world)
        writer d/compare-and-fast-forward!
        calls (atom [])
        a (stores/register! root :left (y/world-store (dh/create left)))
        x (stores/register! root :right (y/world-store (dh/create right)))
        child (stores/fork! root)]
    (try
      (write! child :left (transact 1))
      (write! child :right (transact 2))
      (let [b (:right (stores/versions child))]
        (write! child :right (transact 3))
        (let [{l :left c :right} (stores/versions child)
              {:keys [holder changes]} @(stores/retain! (stores/changes child))
              plan (stores/publication-plan changes [:left :right])]
          (close! child)
          (try
            (is (thrown? Exception (stores/publication-plan changes [:left :left])))
            (is (thrown? Exception (stores/publish! root changes (assoc plan :session "other"))))
            (is (= [a x] (mapv #(d/commit-id (d/db %)) [left right])))
            (let [invoke (fn [conn expected prepared]
                           (swap! calls conj prepared)
                           (when (and (= prepared c) (= mode :intervening))
                             (writer conn x b))
                           (let [report (writer conn expected prepared)]
                             (when (and (= prepared c) (= mode :lost))
                               (throw (ex-info "lost acknowledgment" {})))
                             report))
                  outcome (with-redefs [d/compare-and-fast-forward! invoke]
                            (deref (stores/publish! root changes plan) 30000 ::timeout))]
              (is (= [l c] @calls))
              (is (= (case mode
                       :success {:status :landed :published [:left :right] :remaining []}
                       :intervening {:status :incomplete :published [:left] :remaining [:right]}
                       :lost {:status :unknown :published [:left] :unknown :right :remaining []})
                     (dissoc outcome :error)))
              (is (= l (d/commit-id @left)))
              (is (= (if (= mode :intervening) b c) (d/commit-id @right)))
              (is (= {:left l :right (d/commit-id @right)} (stores/versions root)))
              (is (= :conflict (:status @(stores/publish! root changes plan)))))
            (finally (close! holder)))))
      (finally (close! root)))))

(deftest ordered-publication
  (doseq [mode [:success :intervening :lost]]
    (testing (name mode) (db (fn [left] (db #(exercise mode left %)))))))

(deftest recover-recorded-review
  (db
   (fn [a]
     (db
      (fn [b]
        (let [root (sp/world)
              store-a (y/world-store (dh/create a))
              store-b (y/world-store (dh/create b))
              _ (stores/register! root :a store-a)
              _ (stores/register! root :b store-b)
              source (stores/fork! root)]
          (try
            (write! source :a (transact 5))
            (let [{:keys [holder changes]} @(stores/retain! (stores/changes source [:b]))
                  plan (edn/read-string (pr-str (stores/publication-plan changes [:a])))]
              (close! source)
              (try
                (is (= 2 (:format plan)))
                (let [legacy (dissoc plan :format)
                      recovered @(stores/recover! root legacy)]
                  (try
                    (is (= {:a :pending :b :unchanged} (:observations recovered)))
                    (is (thrown? Exception (stores/publish! root changes legacy)))
                    (finally (close! (:holder recovered)))))
                (doseq [invalid [(assoc plan :format 3) (assoc plan :format nil)
                                 (assoc plan :roots {}) (assoc plan :order [:b])
                                 (assoc-in plan [:entries :b :before :reg :identity] :wrong)]]
                  (is (= :failed (:status @(stores/recover! root invalid)))))
                (let [recovered @(stores/recover! root plan)]
                  (try
                    (is (= {:a :pending :b :unchanged} (:observations recovered)))
                    (is (not= (:roots plan) (:roots recovered)))
                    (is (not= @changes @(:changes recovered)))
                    (is (= :conflict (:status @(stores/publish! root (:changes recovered)
                                                               (stores/publication-plan (:changes recovered) [:a])))))
                    (finally (close! (:holder recovered)))))
                (is (= :landed (:status @(stores/publish! root changes plan))))
                (d/transact a [{:n 7}])
                (d/transact b [{:n 8}])
                (let [recovered @(stores/recover! root plan)]
                  (try
                    (is (= {:a :included :b :diverged} (:observations recovered)))
                    (close! holder)
                    (is (= #{5} (stores/view-change (:changes recovered) :a :after
                                                    #(set (d/q '[:find [?n ...] :where [_ :n ?n]] %)))))
                    (finally (close! (:holder recovered)))))
                (finally (close! holder))))
            (is (every? empty? (map stores/leftovers [store-a store-b])))
            (finally (close! root)))))))))

(defn- put-file! [c file text]
  (repo/write! c file (.getBytes ^String text "UTF-8"))
  :ok)

(defn- read-file [v file]
  (String. ^bytes (repo/read (atom v) file) "UTF-8"))

(defn- merge-files!
  "This fixture allows independent edits to a known set of existing files."
  [{:keys [before origin after target writer]}]
  (doseq [file ["bus" "walk" "human"]
          :let [old (read-file (or before origin) file)
                proposal (read-file after file)
                current (read-file target file)]
          :when (not= old proposal)]
    (when-not (or (= old current) (= proposal current))
      (throw (ex-info "Conflicting file edits" {:file file})))
    (put-file! writer file proposal)))

(deftest late-files-and-moving-head
  (db
   (fn [c]
     (repo/init! c)
     (doseq [file ["bus" "walk" "human"]] (put-file! c file "base"))
     (let [root (sp/world)
           store (y/world-store (gs/create c))
           workspace (stores/fork! root)
           _ (stores/register! workspace :files store)
           a (stores/fork! workspace)
           b (stores/fork! workspace)
           opts {:bindings {:files store}}]
       (try
         (write! a :files #(put-file! % "bus" "A"))
         (write! b :files #(put-file! % "walk" "B"))
         (is (= :landed (:status @(stores/land-in-fork! workspace (stores/changes a)))))
         (is (= :conflict (:status @(stores/land-in-fork! workspace (stores/changes b)))))
         (let [{:keys [changes holder]} @(stores/prepare! (stores/changes b) workspace merge-files!)]
           (try
             (close! a)
             (close! b)
             (is (= :landed (:status @(stores/land-in-fork! workspace changes))))
             (finally (close! holder))))
         (put-file! c "human" "H")
         (let [{:keys [changes holder]} @(stores/prepare! (stores/changes workspace) root merge-files! opts)
               plan (edn/read-string (pr-str (stores/publication-plan changes [:files])))]
           (try
             (close! workspace)
             (is (= :landed (:status @(stores/publish! root changes plan opts))))
             (is (empty? (stores/versions root)))
             (let [recovered @(stores/recover! root plan opts)]
               (try
                 (is (= {:files :included} (:observations recovered)))
                 (close! holder)
                 (is (empty? (stores/versions root)))
                 (is (= :landed (:status @(stores/activate! root (:changes recovered) opts))))
                 (is (= ["A" "B" "H"]
                        (stores/view-in root :files (fn [v] (mapv #(read-file v %) ["bus" "walk" "human"])))))
                 (finally (close! (:holder recovered)))))
             (finally (close! holder))))
         (finally
           (doseq [w [a b workspace]] (close! w))
           (if (stores/holder root) (close! root) (sp/release-world! root))))
       (is (empty? (stores/leftovers store)))))))

(deftest conflicting-edits-on-a-late-registration
  (db
   (fn [c]
     (repo/init! c)
     (doseq [file ["bus" "walk" "human"]] (put-file! c file "base"))
     (let [root (sp/world)
           store (y/world-store (gs/create c))
           workspace (stores/fork! root)]
       (try
         (stores/register! workspace :files store)
         (write! workspace :files #(put-file! % "bus" "helper"))
         (put-file! c "bus" "human")
         (let [original (stores/changes workspace)
               result @(stores/prepare! original root merge-files! {:bindings {:files store}})]
           (is (= :failed (:status result)))
           (is (= "bus" (:file (ex-data (:error result)))))
           (is (= "helper" (stores/view-change original :files :after #(read-file % "bus"))))
           (is (= "human" (read-file @c "bus")))
           (is (empty? (stores/versions root))))
         (finally (close! workspace) (sp/release-world! root)))))))
