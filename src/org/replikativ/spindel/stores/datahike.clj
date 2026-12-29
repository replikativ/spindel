(ns org.replikativ.spindel.stores.datahike
  "Datahike databases as world stores, and with them all that lives in one, as a
   Geschichte workspace with its uncommitted files. A version is a commit id. Needs
   Datahike on the classpath; Spindel does not depend on it.

   `view` gets the immutable database, `write` a connection to the private branch."
  (:require [datahike.api :as d]
            [datahike.versioning :as versioning]
            [org.replikativ.spindel.stores.store :as store]))

(set! *warn-on-reflection* true)

(defn- commit [db] (d/commit-id db))

(defn- cause-type? [t type] (some #(= type (:type (ex-data %))) (take-while some? (iterate ex-cause t))))

(defn- durable!
  "Waits until the writer of `conn` has written every transaction it accepted, also
   those that nobody waited for, and returns the database at its head. A fast-forward to
   the head it has changes nothing, but is ordered behind them. It is refused if the
   head moves meanwhile."
  [conn]
  (or (try (:db-after (versioning/fast-forward! conn (commit @conn)))
           (catch Exception e (when-not (cause-type? e :fast-forward/diverged) (throw e))))
      (recur conn)))

(defn- descends? [conn version ancestor]
  (loop [todo [version] seen #{}]
    (when-let [c (peek todo)]
      (cond (= c ancestor) true
            (seen c) (recur (pop todo) seen)
            :else (recur (into (pop todo) (filter uuid?) (some->> (versioning/commit-as-db conn c) versioning/parent-commit-ids))
                         (conj seen c))))))

(defrecord DatahikeStore [conn]
  store/Store
  (-identity [_] (let [{:keys [store branch]} (:config @conn)] [:datahike (:id store) (or branch :db)]))
  (-head [_] (commit @conn))
  (-view [_ version f]
    (let [db (or (versioning/commit-as-db conn version) (throw (store/gone version)))]
      (try (f db)
           (catch Throwable t (throw (if (cause-type? t :node-not-found) (store/gone version t) t))))))
  (-branch! [_ branch version]
    (when-not (versioning/commit-as-db conn version) (throw (store/gone version)))
    (versioning/branch! conn version (keyword branch)))
  (-write! [_ branch f]
    (let [own (d/connect (assoc (:config @conn) :branch (keyword branch)))
          before (commit @own)]
      (try
        ;; also when `f` throws: the operation ends when the writer has
        (let [value (try (f own) (finally (durable! own)))
              version (commit @own)]
          (when-not (descends? own version before)
            (throw (store/incomplete :history "The branch lost the version it began with" {:before before :after version})))
          [version value])
        (finally (d/release own)))))
  (-remove! [_ branches]
    (let [there (versioning/branches conn)]
      (run! #(versioning/delete-branch! conn %) (filter there (map keyword branches)))))
  (-branches [_] (map #(if (keyword? %) (name %) (str %)) (versioning/branches conn))))

(defn datahike-store
  "The database that `conn` is connected to, `conn`'s branch being the canonical one. The
   application goes on using `conn`."
  [conn]
  (when (false? (:commit-graph? (:config @conn)))
    (throw (ex-info "A database without a commit graph cannot open old versions"
                    {:type :org.replikativ.spindel.stores/unsupported})))
  (->DatahikeStore conn))
