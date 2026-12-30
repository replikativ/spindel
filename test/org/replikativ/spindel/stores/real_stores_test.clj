(ns org.replikativ.spindel.stores.real-stores-test
  "The stores that come with the layer, on disk: what docs/engine-spec.md §9 (World stores)
   obliges a store to, and worlds on top."
  (:require [clojure.core.async :as async]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [datahike.api :as d]
            [datahike.connections :as connections]
            [datahike.gc :as gc]
            [datahike.versioning :as versioning]
            [geschichte.repo :as repo]
            [konserve.core :as k]
            [org.replikativ.spindel.core :as sp :refer [task world]]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.datahike :as datahike]
            [org.replikativ.spindel.stores.git :as git :refer [git]]
            [org.replikativ.spindel.stores.killed :as killed]
            [org.replikativ.spindel.stores.programs :as programs]
            [org.replikativ.spindel.stores.store :as store])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

(defn- with-directory [f]
  (let [dir (.toFile (Files/createTempDirectory "spindel-stores" (make-array FileAttribute 0)))]
    (try (programs/closing #(f (str dir))) (finally (run! io/delete-file (reverse (file-seq dir)))))))
(defn- error-type [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))
(defn- value [h] (sp/value h 20000 ::timeout))

;; Each kind: a store on disk, with what a test does to it. `put` writes x, `all` reads
;; the set of what is there, `app-write!` is the application on the canonical branch,
;; `collect!` the store's collection, `cold` calls a function with a new store on the same data.

(defn- numbers [db] (into #{} (map first) (d/q '[:find ?n :where [_ :n ?n]] db)))
(defn- collect! [conn] (async/<!! (gc/gc-storage! @conn (java.util.Date. 0) {:min-age-ms 0})))
(defn- with-datahike [f]
  (with-directory
    (fn [dir]
      (let [config {:store {:backend :file :path (str dir "/db") :id (random-uuid)} :schema-flexibility :read :keep-history? false}
            _ (d/create-database config) conn (d/connect config)]
        (d/transact conn [{:n 0}])
        (try (programs/closing #(f {:store (datahike/datahike-store conn) :conn conn :all numbers
                                    :put (fn [x] (fn [c] (d/transact c [{:n x}]))) :app-write! (fn [x] (d/transact conn [{:n x}])) :collect! (fn [] (collect! conn))
                                    :cold (fn [g] (binding [connections/*connections* (atom {})]
                                                    (let [other (d/connect config)]
                                                      (is (not (identical? (:store @conn) (:store @other))))
                                                      (try (g (datahike/datahike-store other)) (finally (d/release other true))))))}))
             (finally (d/release conn true)))))))

(defn- commit-file! [dir x]
  (spit (io/file dir (str "f" x)) (str x)) (git dir "add" ".") (git dir "commit" "-q" "-m" (str x)))
(defn- with-git [f]
  (with-directory
    (fn [dir]
      (git dir "init" "-q" "-b" "main") (git dir "config" "user.name" "test") (git dir "config" "user.email" "test@example.org")
      (commit-file! dir 0)
      (f {:store (git/git-store dir "main") :dir dir :app-write! #(commit-file! dir %) :put (fn [x] #(commit-file! % x))
          :all (fn [{:keys [dir commit]}] (into #{} (map #(parse-long (subs % 1))) (str/split-lines (git dir "ls-tree" "--name-only" commit))))
          ;; allowed only while no world uses the repository, but what a branch has it keeps
          :collect! #(git dir "gc" "-q" "--prune=now") :cold (fn [g] (g (git/git-store dir "main")))}))))

(deftest worlds-on-real-stores
  (doseq [[kind with] {:datahike with-datahike :git with-git}]
    (testing kind
      (with
       (fn [{:keys [store all put app-write! collect! cold]}]
         (let [root (world) _ (stores/register! root "s" store) f (stores/fork! root) g (stores/fork! f)
               on (fn [w body] (value (sp/with-world w (body)))) seen #(stores/view-in % "s" all)
               before (store/-head store)]
           (is (= #{0 1} (on f #(task (stores/write "s" (put 1)) (stores/view "s" all)))))
           (testing "several writes at once, none lost"
             (run! value (sp/with-world g (mapv #(task (stores/write "s" (put %))) (range 10 16)))))
           (app-write! 2)
           (collect!)
           (is (= [#{0} #{0 1} (into #{0} (range 10 16))] (map seen [root f g])))
           (is (= {"s" before} (stores/versions root)))
           (testing "a cold store opens every version"
             (is (= (seen g) (let [version (get (stores/versions g) "s")] (cold #(store/-view % version all))))))
           (stores/refresh! root)
           (is (= #{0 2} (seen root)))
           (testing "a version that is gone is an error"
             (let [gone (get (stores/versions g) "s") k (stores/holder g)]
               (stores/close! g)
               (is (= {:status :deleted} (stores/await-closed k 20000)))
               (collect!)
               (is (= ::stores/version-gone (error-type (fn [] (cold #(store/-view % gone all))))))
               (is (= ::stores/version-gone (error-type (fn [] (cold #(store/-branch! % "x" gone))))))))
           (is (= #{0 1} (seen f)))
           (let [k (stores/holder root)]
             (stores/close! root)
             (is (= {:status :deleted} (stores/await-closed k 20000))))
           (is (empty? (stores/leftovers store)))
           (testing "removing again"
             (is (nil? (error-type #(store/-remove! store ["spindel-never" "x"])))))))))))

(deftest a-datahike-version-is-complete
  (with-datahike
    (fn [{:keys [store conn all]}]
      (testing "V7: transactions nobody waited for are in it, also when they began late"
        (dotimes [i 5]
          (let [b (str "b" i)]
            (store/-branch! store b (store/-head store))
            (let [[version] (store/-write! store b (fn [c] (dotimes [n 8] (d/transact! c [{:n (+ 100 n)}])) nil))]
              (is (= (into #{0} (range 100 108)) (store/-view store version all)))))))
      (testing "a write that changes nothing keeps the version"
        (store/-branch! store "same" (store/-head store))
        (is (= [(store/-head store) :read] (store/-write! store "same" (fn [_] :read)))))
      (testing "a reset branch"
        (let [first-version (store/-head store) first-db @conn]
          (d/transact conn [{:n 1}])
          (store/-branch! store "reset" (store/-head store))
          (is (= ::stores/incomplete
                 (error-type #(store/-write! store "reset" (fn [c] (versioning/force-branch! first-db (:branch (:config @c)) #{first-version}))))))))
      (testing "a database that cannot do it"
        (doseq [config [{:commit-graph? false} {:writer {:backend :datahike-server}}]]
          (is (= ::stores/unsupported (error-type #(datahike/datahike-store (atom {:config config}))))))))))

(deftest a-datahike-version-of-which-a-part-is-missing
  (with-datahike
    (fn [{:keys [store conn all cold]}]
      (d/transact conn (mapv #(hash-map :n %) (range 3000)))
      (let [version (store/-head store) missing (fn [data] #(throw (ex-info "missing" data)))]
        (testing "V3"
          (cold (fn [other]
                  (let [nodes (:store @(:conn other)) leaf? #(instance? org.replikativ.persistent_sorted_set.Leaf (k/get nodes % nil {:sync? true}))]
                    (run! #(k/dissoc nodes % {:sync? true}) (filter leaf? (map :key (k/keys nodes {:sync? true})))))))
          (is (= ::stores/version-gone (error-type (fn [] (cold #(store/-view % version all))))))
          (with-redefs-fn {#'versioning/commit-as-db (fn [& _] ((missing {:type :schema-meta-missing})))}
            #(is (= ::stores/version-gone (error-type (fn [] (store/-view store version all)))))))
        (testing "V5: an error of the function stays its own"
          (is (= :node-not-found (error-type #(store/-view store version (fn [_] ((missing {:type :node-not-found :address "building A"})))))))
          (is (= :node-not-found (error-type #(store/-view store version (fn [db] ((missing {:type :node-not-found :store (:store db)})))))))
          (let [same (ex-info "same" {:type ::same})]
            (store/-branch! store "same" version)
            (with-redefs-fn {#'versioning/fast-forward! (fn [& _] (throw same))}
              #(is (= ::same (error-type (fn [] (store/-write! store "same" (fn [_] (throw same))))))))))
        (testing "V9: a write that fails before its function leaves no connection"
          (store/-branch! store "early" version)
          (with-redefs-fn {#'d/commit-id (fn [_] (throw (ex-info "read" {:type ::read})))}
            #(is (= ::read (error-type (fn [] (store/-write! store "early" (fn [_])))))))
          (is (= [:db] (map (comp second first) (filter #(= (second (:identity store)) (get-in (:config @(:conn (val %))) [:store :id])) @connections/*connections*)))))
        (testing "the function's error, not that of the end of the write"
          (store/-branch! store "b" version)
          (with-redefs-fn {#'versioning/fast-forward! (fn [& _] (throw (ex-info "store" {:type ::store})))}
            #(is (= ::mine (error-type (fn [] (store/-write! store "b" (fn [_] (throw (ex-info "mine" {:type ::mine})))))))))
          (testing "V9: a writer that takes longer to end than Datahike waits"
            (let [release (var-get #'d/release) calls (atom 0)]
              (store/-branch! store "slow" version)
              (with-redefs-fn {#'d/release (fn [& args] (if (< (swap! calls inc) 3) (throw (ex-info "closing" {:type :datahike/connection-closing})) (apply release args)))}
                #(is (= ::mine (error-type (fn [] (store/-write! store "slow" (fn [_] (throw (ex-info "mine" {:type ::mine})))))))))
              (is (= 3 @calls)))))))))

(deftest a-datahike-collection-in-between
  (testing "V17: one that has read its list of branches keeps what is protected meanwhile"
    (with-datahike
      (fn [{:keys [store conn all put]}]
        (let [root (world) _ (stores/register! root "s" store) f (stores/fork! root)
              write! #(value (sp/with-world f (task (stores/write "s" (put %)))))
              _ (write! 1)
              lost (do (store/-branch! store "lost" (store/-head store)) (first (store/-write! store "lost" (put :lost))))
              _ (store/-remove! store ["lost"])
              reached (promise) go (promise)
              reachable (var-get #'gc/reachable-in-branch)]
          (with-redefs-fn {#'gc/reachable-in-branch (fn [& args] (deliver reached true) (deref go 20000 nil) (apply reachable args))}
            (fn []
              (let [collection (future (collect! conn))]
                (is (true? (deref reached 20000 ::timeout)))
                (write! 2) (write! 3)
                (deliver go true)
                @collection)))
          (is (= #{0 1 2 3} (stores/view-in f "s" all)))
          (is (= ::stores/version-gone (error-type #(store/-view store lost all))) "the collection did collect"))))))

(deftest a-geschichte-workspace-with-uncommitted-files
  (with-datahike
    (fn [{:keys [conn store]}]
      (let [put! (fn [c path text] (repo/write! c path (.getBytes ^String text)))
            text (fn [path] (fn [db] (some-> (repo/read (atom db) path) (String.))))
            _ (do (repo/init! conn) (put! conn "a" "one") (repo/stage-all! conn) (repo/commit! conn {:message "first" :author "t"}))
            root (world) _ (stores/register! root "files" store) f (stores/fork! root)]
        (value (sp/with-world f (task (stores/write "files" (fn [c] (put! c "a" "two") (put! c "draft" "new") nil)))))
        (is (= [["one" nil] ["two" "new"]] (for [w [root f]] (mapv #(stores/view-in w "files" (text %)) ["a" "draft"]))))
        (is (= "one" ((text "a") @conn)))))))

(deftest many-git-writes-at-once
  (with-git
    (fn [{:keys [store dir put all]}]
      (let [head (store/-head store)
            write! (fn [n]
                     (let [b (str "b" n)]
                       (store/-branch! store b head)
                       (let [[version] (store/-write! store b (put n))]
                         (when-not (= #{0 n} (store/-view store version all)) (throw (ex-info "another write's files" {:n n}))))
                       (store/-remove! store [b])))
            writes (mapv (fn [i] (future (run! write! (range (* 10 i) (+ 5 (* 10 i)))))) (range 1 13))]
        (is (= [] (keep #(try @% nil (catch Throwable t (ex-message t))) writes)))
        (is (= 1 (count (str/split-lines (git dir "worktree" "list")))))))))

(defn- check-after-the-kill [{:keys [store app-write! collect! all]} [ended & versions]]
  (let [version (last versions)]
    (testing "what was announced is there, and the canonical branch is as it was"
      (is (= 3 (count versions)))
      (is (= (into #{0} (range 1000 1012)) (store/-view store version all)))
      (is (= #{0} (store/-view store (store/-head store) all))))
    (is (= #{ended} (set (keys (stores/leftovers store)))))
    (stores/remove-session! store ended)
    (is (empty? (stores/leftovers store)))
    (app-write! 1)
    (collect!)
    (is (= #{0 1} (store/-view store (store/-head store) all)))
    (is (= ::stores/version-gone (error-type #(store/-view store version all))))))

(deftest a-killed-process
  (testing "V18"
    (let [git (future (with-git (fn [{:keys [dir] :as s}]
                                  (check-after-the-kill s (killed/killed-after 3 'org.replikativ.spindel.stores.killed/git dir))
                                  (is (= 1 (count (str/split-lines (git dir "worktree" "list"))))))))]
      (with-datahike
        (fn [{:keys [conn] :as s}]
          (let [config (select-keys (:config @conn) [:store :schema-flexibility :keep-history?])]
            (check-after-the-kill s (let [[ended & versions] (killed/killed-after 3 'org.replikativ.spindel.stores.killed/datahike config)] (cons ended (map parse-uuid versions)))))))
      @git)))

(deftest a-git-version-is-complete
  (with-git
    (fn [{:keys [store dir put all]}]
      (let [head (store/-head store)
            attempt (fn [b f] (store/-branch! store b head) (store/-write! store b f))]
        (is (= #{0 7} (store/-view store (first (attempt "ok" (put 7))) all)))
        ;; neither may hide what is not committed
        (git dir "config" "status.showUntrackedFiles" "no") (git dir "config" "core.ignoreStat" "true")
        (doseq [[b why f] [["dirty" :uncommitted #(spit (io/file % "new") "x")] ["changed" :uncommitted #(spit (io/file % "f0") "other")]
                           ["detached" :head #(do (git % "checkout" "-q" "--detach") (commit-file! % 8))]
                           ["orphan" :history #(git % "update-ref" "refs/heads/orphan" (git % "commit-tree" "-m" "new" "HEAD^{tree}"))]]]
          (is (= [::stores/incomplete why] (try (attempt b f) (catch clojure.lang.ExceptionInfo e ((juxt :type :why) (ex-data e))))) b))
        (testing "what the repository's configuration hides, for any Git"
          ;; an own process: `git` of the adapter overrides the first setting
          (let [plain (fn [dir & args] (is (zero? (.waitFor (.start (doto (ProcessBuilder. ^java.util.List (into ["git" "-C" (str dir)] args)) (.inheritIO)))))))
                refused? (fn [b f] (= [::stores/incomplete :uncommitted] (try (attempt b f) (catch clojure.lang.ExceptionInfo e ((juxt :type :why) (ex-data e))))))]
            (is (refused? "bits" #(do (spit (io/file % "f0") "once") (plain % "commit" "-q" "-am" "once")
                                      (spit (io/file % "f0") "twice") (spit (io/file % "other") "x")
                                      (plain % "add" ".") (plain % "commit" "-q" "-am" "twice"))))
            (git dir "config" "core.ignoreStat" "false")
            (when (= 2 (with-directory (fn [d] (run! #(spit (io/file d %) "") ["a" "A"]) (count (.list (io/file d))))))
              (git dir "config" "core.ignoreCase" "true")
              (is (refused? "case" #(do (spit (io/file % "F0") "x") (commit-file! % 9))))
              (git dir "config" "core.ignoreCase" "false"))
            (testing "and a sparse checkout has all files"
              (git dir "sparse-checkout" "set" "--no-cone" "/f1")
              (is (= #{0 6} (store/-view store (first (attempt "sparse" (put 6))) all)))
              (git dir "sparse-checkout" "disable"))))
        (testing "nothing but the branches is left, and the checkout is as before"
          (is (= 1 (count (str/split-lines (git dir "worktree" "list")))))
          (is (= [head ""] [(git dir "rev-parse" "main") (git dir "status" "--porcelain")])))
        (testing "a worktree that a killed process left goes with its branch"
          (git dir "worktree" "add" "-q" (str (io/file (:worktrees store) "ok")) "ok")
          (store/-remove! store ["ok" "dirty" "changed" "detached" "orphan" "bits" "case" "sparse"])
          (is (= ["main"] (store/-branches store)))
          (is (= 1 (count (str/split-lines (git dir "worktree" "list"))))))))))

(deftest a-git-branch-that-names-another
  (testing "V8: removing it removes nothing else"
    (with-git
      (fn [{:keys [store put]}]
        (let [root (world) _ (stores/register! root "s" store) a (stores/fork! root)
              write! (fn [w f] (try (value (sp/with-world w (task (stores/write "s" f)))) (catch clojure.lang.ExceptionInfo e ((juxt :type :why) (ex-data e)))))
              _ (write! a (put 1)) own (first (second (first (stores/leftovers store)))) b (stores/fork! a) k (stores/holder b)]
          (doseq [target [own "main"]]
            (is (= [::stores/incomplete :head]
                   (write! b #(git % "symbolic-ref" (str "refs/heads/" (git % "rev-parse" "--abbrev-ref" "HEAD")) (str "refs/heads/" target))))))
          (stores/close! b)
          (is (= {:status :deleted} (stores/await-closed k 10000)))
          (is (= #{"main" own} (set (store/-branches store))))
          (stores/close! root))))))

(deftest a-git-version-of-which-a-part-is-missing
  (with-git
    (fn [{:keys [store dir]}]
      (let [head (store/-head store) blob (git dir "rev-parse" "main:f0") read #(store/-view store head (fn [{:keys [dir commit]}] (git dir "show" (str commit ":f0"))))]
        (is (= ::git/failed (error-type #(store/-view store head (fn [{:keys [dir]}] (git dir "show" "nothing"))))) "an error of the function")
        (let [config (io/file dir ".git" "config") before (slurp config)]
          (spit config "[bad")
          (is (= ::git/failed (error-type read)) "Git cannot tell")
          (is (= ::mine (error-type #(do (spit config before) (store/-view store head (fn [_] (spit config "[bad") (throw (ex-info "mine" {:type ::mine}))))))))
          (spit config before))
        (testing "nor for an object that it may not read"
          (doseq [object [head blob] :let [directory (io/file dir ".git" "objects" (subs object 0 2))]]
            (.setExecutable directory false)
            (when-not (.canExecute directory) ; root may do anything
              (is (= ::git/failed (error-type read)) object))
            (.setExecutable directory true))
          (is (= "0" (read))))
        (io/delete-file (io/file dir ".git" "objects" (subs blob 0 2) (subs blob 2)))
        (is (= ::stores/version-gone (error-type read)))
        (testing "without the canonical branch"
          (git dir "update-ref" "-d" "refs/heads/main")
          (git dir "update-ref" "refs/heads/main/topic" head)
          (is (nil? (store/-head store)) "nor another one below its name")
          (git dir "branch" "refs/heads/main" head)
          (is (nil? (store/-head store)) "nor one that Git would try for it")
          (git dir "update-ref" "-d" "refs/heads/main/topic")
          (.delete (io/file dir ".git" "refs" "heads" "main"))
          (spit (io/file dir ".git" "refs" "heads" "main") "broken")
          (is (= ::git/failed (error-type #(store/-head store))) "a broken one is not absent")
          (doseq [object [(apply str (repeat 40 "1")) (git dir "rev-parse" (str head "^{tree}"))]]
            (spit (io/file dir ".git" "refs" "heads" "main") object)
            (is (= ::git/failed (error-type #(store/-head store))) "nor is one that names no commit"))
          (git dir "symbolic-ref" "refs/heads/alias" "refs/heads/main")
          (.delete (io/file dir ".git" "refs" "heads" "main"))
          (git dir "update-ref" "refs/heads/main" head)
          (is (= ::stores/unsupported (error-type #(store/-head (git/git-store dir "alias")))) "V1: another name of the same branch")
          (io/delete-file (io/file dir ".git" "HEAD"))
          (is (= ::git/failed (error-type #(store/-head store))) "but a failure is one"))))))

(deftest a-git-repository-without-all-its-objects
  (with-git
    (fn [{:keys [dir]}]
      (with-directory
        (fn [other]
          (git other "clone" "-q" "--shared" dir (str other "/shared"))
          (is (= ::stores/unsupported (error-type #(git/git-store (str other "/shared") "main"))))
          (git dir "config" "remote.origin.promisor" "true")
          (is (= ::stores/unsupported (error-type #(git/git-store dir "main")))))))))

(deftest a-git-process-has-ended
  (testing "V9: with what it started, when the call returns or throws"
    (with-git
      (fn [{:keys [dir]}]
        (let [file #(io/file dir %) slow (fn [n] ["-c" (str "alias.slow=!touch begun" n "; sleep 0.5; echo x; touch ended" n) "slow"])
              begun? (fn [n] (loop [i 0] (or (.exists (file (str "begun" n))) (when (< i 500) (Thread/sleep 10) (recur (inc i))))))
              t (doto (Thread. #(try (apply git dir (slow 1)) (catch Throwable _))) (.start))]
          (is (begun? 1))
          (.interrupt t) (.join t 5000)
          (is (.exists (file "ended1")))
          (with-redefs [slurp (fn [& _] (throw (java.io.IOException. "no")))]
            (is (thrown? java.io.IOException (apply git dir (slow 2)))))
          (is (and (begun? 2) (.exists (file "ended2")))))))))

(deftest a-git-store-in-its-environment
  (with-git
    (fn [{:keys [dir put all]}]
      (testing "V4: a write uses the worktree and the index of its own"
        (doseq [name ["GIT_INDEX_FILE" "GIT_WORK_TREE" "GIT_DIR"]]
          (with-redefs-fn {#'git/environment #(when (= name %) "/somewhere")}
            #(is (= ::stores/unsupported (error-type (fn [] (git/git-store dir "main"))))))))
      (testing "V10: worktrees in a directory relative to this process"
        (with-directory
          (fn [other]
            (let [here (.toAbsolutePath (.toPath (io/file "")))
                  store (git/git-store dir "main" {:worktrees (str (.relativize here (.toPath (io/file other))) "/w")})]
              (store/-branch! store "b" (store/-head store))
              (is (= #{0 1} (store/-view store (first (store/-write! store "b" (put 1))) all)))
              (is (= [] (vec (.list (io/file other "w")))))
              (is (= 1 (count (str/split-lines (git dir "worktree" "list"))))))))))))

;; Whatever `f` does and the repository's configuration says: a write is refused, or its version is
;; what is in the worktree, read here without Git.

(defn- plain-git "Git without the adapter's settings; whether it succeeded." [dir & args]
  (zero? (.waitFor (.start (doto (ProcessBuilder. ^java.util.List (into ["git" "-C" (str dir)] args))
                             (.redirectErrorStream true) (.redirectOutput (io/file "/dev/null")))))))

(def ^:private settings
  [["core.ignoreStat" "true"] ["core.fileMode" "false"] ["core.symlinks" "false"] ["core.ignoreCase" "true"] ["core.checkStat" "minimal"]
   ["core.trustctime" "false"] ["core.untrackedCache" "true"] ["core.splitIndex" "true"] ["core.fsmonitor" "/bin/true"] ["core.sparseCheckout" "true"]
   ["index.sparse" "true"] ["index.version" "4"] ["feature.manyFiles" "true"] ["status.showUntrackedFiles" "no"] ["diff.ignoreSubmodules" "all"]
   ["add.ignoreErrors" "true"] ["core.quotePath" "false"] ["status.relativePaths" "false"]])

(defn- in-the-worktree [dir]
  (into {} (for [file (file-seq (io/file dir)) :let [path (str (.relativize (.toPath (io/file dir)) (.toPath ^java.io.File file))) link? (Files/isSymbolicLink (.toPath ^java.io.File file))]
                 :when (and (or link? (.isFile ^java.io.File file)) (not= ".git" path) (not (str/ends-with? path ".ignored")))]
             [path (cond link? ["120000" (str (Files/readSymbolicLink (.toPath ^java.io.File file)))]
                         (contains? (Files/getPosixFilePermissions (.toPath ^java.io.File file) (make-array java.nio.file.LinkOption 0)) java.nio.file.attribute.PosixFilePermission/OWNER_EXECUTE) ["100755" (slurp file)]
                         :else ["100644" (slurp file)])])))
(defn- in-the-version [dir version]
  (into {} (for [line (str/split-lines (git dir "ls-tree" "-r" version)) :when (seq line)
                 :let [[_ mode object path] (re-matches #"(\d+) \w+ (\w+)\t(.*)" line)]]
             [path [mode (git dir "cat-file" "-p" object)]])))

(defn- random-edit! [^java.util.Random rng dir]
  (let [pick #(nth % (.nextInt rng (count %)))
        path (pick ["a" "A" "x" "link" "d/b" "new" "new2" "c.ignored"]) file (io/file dir path) there? #(or (.isFile file) (Files/isSymbolicLink (.toPath file)))]
    (case (pick [:write :write :write :delete :mode :mode :link :add :add :commit :commit-all :commit-all :bit])
      :write (do (when (there?) (when (Files/isSymbolicLink (.toPath file)) (.delete file))) (io/make-parents file) (spit file (str "v" (.nextInt rng 1000))))
      :delete (when (there?) (.delete file))
      :mode (when (.isFile file) (.setExecutable file (not (.canExecute file))))
      :link (do (when (there?) (.delete file)) (io/make-parents file)
                (Files/createSymbolicLink (.toPath file) (.toPath (io/file (str "t" (.nextInt rng 10)))) (make-array FileAttribute 0)))
      :add (plain-git dir "add" (pick ["." "-A" path]))
      :commit (plain-git dir "commit" "-q" "-m" "x")
      :commit-all (do (plain-git dir "add" "-A") (plain-git dir "commit" "-q" "-am" "x"))
      :bit (plain-git dir "update-index" (pick ["--assume-unchanged" "--skip-worktree"]) path))))

(defn- random-git-writes "How many writes were accepted and refused, or what an accepted one lost." [seed n]
  (with-git
    (fn [{:keys [dir]}]
      (spit (io/file dir ".gitignore") "*.ignored") (spit (io/file dir "a") "a") (spit (io/file dir "x") "x") (.setExecutable (io/file dir "x") true)
      (.mkdirs (io/file dir "d")) (spit (io/file dir "d/b") "b")
      (Files/createSymbolicLink (.toPath (io/file dir "link")) (.toPath (io/file "a")) (make-array FileAttribute 0))
      (git dir "add" ".") (git dir "commit" "-q" "-m" "start")
      (let [rng (java.util.Random. seed) store (git/git-store dir "main") head (store/-head store)]
        (reduce (fn [counts i]
                  (let [b (str "b" i) mine (filterv (fn [_] (zero? (.nextInt rng 5))) settings) seen (promise)]
                    (doseq [[k _] settings] (plain-git dir "config" "--unset-all" k))
                    (doseq [[k v] mine] (git dir "config" k v))
                    (store/-branch! store b head)
                    (let [clean? (and (empty? mine) (zero? (.nextInt rng 2)))
                          result (try (first (store/-write! store b (fn [w]
                                                                      (dotimes [_ (inc (.nextInt rng 7))] (random-edit! rng w))
                                                                      (when clean? (plain-git w "read-tree" "HEAD") (plain-git w "add" "-A") (plain-git w "commit" "-q" "-m" "all"))
                                                                      (deliver seen (in-the-worktree w)))))
                                      (catch clojure.lang.ExceptionInfo e (when-not (= [::stores/incomplete :uncommitted] ((juxt :type :why) (ex-data e))) (throw e))))]
                      (cond (and clean? (nil? result)) (reduced {:refused-without-reason [seed i]})
                            (nil? result) (update counts :refused inc)
                            (= @seen (in-the-version dir result)) (update counts :accepted inc)
                            :else (reduced {:lost [seed i mine (remove (set (in-the-version dir result)) @seen) (remove (set @seen) (in-the-version dir result))]})))))
                {:accepted 0 :refused 0} (range n))))))

(deftest no-git-write-loses-anything
  (testing "V7"
    (let [start (rand-int 1000000)
          results (mapv deref (mapv #(future (random-git-writes % 25)) (concat [1 2] (range start (+ start 4)))))]
      (is (= [] (filterv (some-fn :lost :refused-without-reason) results)))
      (testing "and the edits did something"
        (is (every? #(< 10 %) (vals (apply merge-with + results))) (pr-str start results))))))

(deftest a-mode-on-a-file-system-that-executes-nothing
  (testing "V7: it is stored all the same"
    (with-git
      (fn [{:keys [dir]}]
        (git dir "config" "core.fileMode" "false")
        (doseq [other ["/run/lock" "/dev/shm"] :when (.canWrite (io/file other))]
          (let [worktrees (.toFile (Files/createTempDirectory (.toPath (io/file other)) "spindel" (make-array FileAttribute 0)))
                store (git/git-store dir "main" {:worktrees (str worktrees)}) b (str "b" (hash other))]
            (try
              (store/-branch! store b (store/-head store))
              (is (= ::stores/incomplete
                     (error-type #(store/-write! store b (fn [w]
                                                           (.setExecutable (io/file w "f0") true)
                                                           (spit (io/file w "new") "") (git w "add" ".") (git w "commit" "-q" "-m" "x"))))) other)
              (finally (run! io/delete-file (reverse (file-seq worktrees)))))))))))

(deftest a-datahike-branch-that-was-deleted
  (testing "V1: has no head, though its connection still opens"
    (with-datahike
      (fn [{:keys [store conn]}]
        (versioning/branch! conn (store/-head store) :old)
        (versioning/delete-branch! conn :old)
        (let [old (d/connect (assoc (:config @conn) :branch :old))]
          (try (is (= ::stores/no-version (error-type #(stores/register! (world) "old" (datahike/datahike-store old)))))
               (finally (d/release old true))))))))

(deftest a-file-system-with-fixed-modes
  (testing "V7: is not asked for them"
    (with-directory
      (fn [dir]
        (let [keeps? #(@#'git/keeps-modes? (.toPath (doto (io/file dir "f") (spit ""))))]
          (is (keeps?))
          (with-redefs-fn {#'git/stored-modes (constantly #{java.nio.file.attribute.PosixFilePermission/OWNER_EXECUTE})}
            #(is (not (keeps?)))))))))
