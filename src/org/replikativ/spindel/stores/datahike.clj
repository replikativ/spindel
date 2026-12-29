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

(defn- cause? "Whether the data of `t` or of a cause satisfy `p`." [t p] (some p (keep ex-data (take-while some? (iterate ex-cause t)))))
(defn- part-missing? [{:keys [type] :as data}] (or (= :schema-meta-missing type) (and (= :node-not-found type) (contains? data :address))))

(defn- found
  "`(f)`. If Datahike finds that a part of the version is not there, the version is gone."
  [version f]
  (try (f)
       (catch Throwable t
         (throw (if (cause? t part-missing?) (store/gone version t) t)))))

(defn- database [conn version]
  (or (found version #(versioning/commit-as-db conn version)) (throw (store/gone version))))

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

(defn- finished
  "The value of `(f own)` when the writer of `own` has finished, also when `f` throws."
  [own f]
  (let [[value error] (try [(f own)] (catch Throwable t [nil t]))]
    (try (durable! own)
         (catch Throwable t (if error (.addSuppressed ^Throwable error t) (throw t))))
    (if error (throw error) value)))

(defrecord DatahikeStore [identity conn]
  store/Store
  (-identity [_] identity)
  (-head [_] (commit @conn))
  (-view [_ version f] (let [db (database conn version)] (found version #(f db))))
  (-branch! [_ branch version]
    (database conn version)
    (versioning/branch! conn version (keyword branch)))
  (-write! [_ branch f]
    (let [own (d/connect (assoc (:config @conn) :branch (keyword branch)))
          before (commit @own)]
      (try
        (let [value (finished own f) version (commit @own)]
          (when-not (descends? own version before)
            (throw (store/incomplete :history "The branch lost the version it began with" {:before before :after version})))
          [version value])
        ;; the operation ends when the writer has
        (finally (d/release own {:sync? true})))))
  (-remove! [_ branches]
    (let [there (versioning/branches conn)]
      (run! #(versioning/delete-branch! conn %) (filter there (map keyword branches)))))
  (-branches [_] (map #(if (keyword? %) (name %) (str %)) (versioning/branches conn))))

(defn datahike-store
  "The database that `conn` is connected to, `conn`'s branch being the canonical one. The
   application goes on using `conn`, and keeps it open until nothing uses the store
   any more. The database needs its commit graph and a writer in this process."
  [conn]
  (let [{:keys [store branch writer commit-graph?]} (:config @conn)
        refuse! (fn [why message] (throw (ex-info message {:type :org.replikativ.spindel.stores/unsupported :why why})))]
    (when (false? commit-graph?) (refuse! :commit-graph "A database without a commit graph cannot open old versions"))
    (when-not (= :self (:backend writer :self)) (refuse! :writer "Only a writer in this process says when a branch is written"))
    (->DatahikeStore [:datahike (:id store) (or branch :db)] conn)))
