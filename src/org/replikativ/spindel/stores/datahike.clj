(ns org.replikativ.spindel.stores.datahike
  "Datahike databases as world stores, and with them all that lives in one, as a
   Geschichte workspace with its uncommitted files. A version is a commit id. Needs
   Datahike on the classpath; Spindel does not depend on it.

   `view` gets the immutable database, `write` a connection to the private branch."
  (:require [datahike.api :as d]
            [datahike.versioning :as versioning]
            [datahike.store :as ds]
            [org.replikativ.spindel.stores.store :as store]))

(set! *warn-on-reflection* true)

(defn- commit [db] (d/commit-id db))

(defn- cause? "Whether the data of `t` or of a cause satisfy `p`." [t p] (some p (keep ex-data (take-while some? (iterate ex-cause t)))))

(defn- database "The database at `version`." [conn version]
  (or (try (versioning/commit-as-db conn version)
           (catch Throwable t (throw (if (cause? t #(#{:node-not-found :schema-meta-missing} (:type %))) (store/gone version t) t))))
      (throw (store/gone version))))

(defn- node-missing?
  "Whether Datahike did not find a part of `db`. Its error has the store, or a copy of it."
  [db t]
  (cause? t #(and (= :node-not-found (:type %)) (contains? % :address) (= (class (:store db)) (class (:store %))))))

(defn- durable!
  "Waits until the writer of `conn` has written every transaction it accepted, also
   those that nobody waited for, and returns the database at its head. A fast-forward to
   the head it has changes nothing, but is ordered behind them. It is refused if the
   head moves meanwhile."
  [conn]
  (or (try (:db-after (versioning/fast-forward! conn (commit @conn)))
           (catch Exception e (when-not (cause? e #(= :fast-forward/diverged (:type %))) (throw e))))
      (recur conn)))

(defn- descends? [conn version ancestor]
  (loop [todo [version] seen #{}]
    (when-let [c (peek todo)]
      (cond (= c ancestor) true
            (seen c) (recur (pop todo) seen)
            :else (recur (into (pop todo) (filter uuid?) (some->> (versioning/commit-as-db conn c) versioning/parent-commit-ids))
                         (conj seen c))))))

(defn- release! "Returns when the writer of `conn` has ended, however long that takes." [conn]
  (when-not (try (d/release conn {:sync? true}) true
                 (catch Exception e (when-not (cause? e #(= :datahike/connection-closing (:type %))) (throw e))))
    (recur conn)))

(defn- with-end
  "`(f)`, and then `(end)`, also when `f` throws. An error of `f` goes before one of `end`."
  [f end]
  (let [[value error] (try [(f)] (catch Throwable t [nil t]))]
    (try (end) (catch Throwable t (cond (nil? error) (throw t)
                                        (not (identical? error t)) (.addSuppressed ^Throwable error t))))
    (if error (throw error) value)))

(defrecord DatahikeStore [identity conn]
  store/Store
  (-identity [_] identity)
  (-head [_]
    ;; a connection can be on a branch that was deleted, until it is collected
    (let [db @conn]
      (when (contains? (set (versioning/branches conn)) (:branch (:config db))) (commit db))))
  (-view [_ version f]
    (let [db (database conn version)]
      (try (f db) (catch Throwable t (throw (if (node-missing? db t) (store/gone version t) t))))))
  (-attempt! [this root base f]
    (if (try (store/-branch! this root base) true
             (catch Exception e
               (if (cause? e #(= :branch-already-exists (:type %))) false (throw e))))
      (store/-write! this root f)
      ::store/root-exists))
  (-remove! [_ branches]
    (let [there (versioning/branches conn)]
      (run! #(versioning/delete-branch! conn %) (filter there (map keyword branches)))))
  (-branches [_] (map #(if (keyword? %) (subs (str %) 1) (str %)) (versioning/branches conn)))

  store/PrivateBranches
  (-branch! [_ branch version]
    (database conn version)
    (versioning/branch! conn version (keyword branch)))
  (-write! [_ branch f]
    (let [own (d/connect (assoc (:config @conn) :branch (keyword branch)))]
      (with-end
        #(let [before (commit @own) value (with-end (fn [] (f own)) (fn [] (durable! own))) version (commit @own)]
           (when-not (descends? own version before)
             (throw (store/incomplete :history "The branch lost the version it began with" {:before before :after version})))
           [version value])
        #(release! own)))))

(defn datahike-store
  "The database that `conn` is connected to, `conn`'s branch being the canonical one. The
   application goes on using `conn`, and keeps it open until nothing uses the store
   any more. The database needs its commit graph and a writer in this process."
  [conn]
  (let [{:keys [store branch writer commit-graph?]} (:config @conn)
        refuse! (fn [why message] (throw (ex-info message {:type :org.replikativ.spindel.stores/unsupported :why why})))]
    (when (false? commit-graph?) (refuse! :commit-graph "A database without a commit graph cannot open old versions"))
    (when-not (= :self (:backend writer :self)) (refuse! :writer "Only a writer in this process says when a branch is written"))
    (->DatahikeStore [:datahike (ds/canonical-store-id (:store @conn) store) (or branch :db)] conn)))
