(ns org.replikativ.spindel.stores.git
  "Git repositories as world stores. A version is a commit's name, and what belongs to it
   is what is committed, as Git stores it: a file that Git ignores does not, of a submodule or
   a file in LFS it is the reference, and the conversions of `.gitattributes` have been applied. `view` gets {:dir :commit} and reads the files of the commit with
   Git, as with `(git dir \"show\" (str commit \":path\"))`. `write` gets the path of a
   worktree of its own, in which it changes files and commits them.

   Git's collection does not know the operations of others: turn `gc.auto` off, and do not
   run `git gc` or `git prune` while a world uses the repository (V17)."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [org.replikativ.spindel.stores.store :as store])
  (:import [java.io File]
           [java.nio.file Files LinkOption Path]
           [java.nio.file.attribute FileAttribute PosixFilePermission]))

(set! *warn-on-reflection* true)

(defn- wait-for! "Until `process` has ended, whatever happens to this thread (V9)." [^Process process]
  (loop [interrupted? false]
    (if (try (.waitFor process) true (catch InterruptedException _ false))
      (when interrupted? (.interrupt (Thread/currentThread)))
      (recur true))))

(defn- with-temporary "Calls `f` with a new directory, which is removed afterwards." [f]
  (let [dir (.toFile (Files/createTempDirectory "spindel-git" (make-array FileAttribute 0)))]
    (try (f dir) (finally (run! #(.delete ^File %) (reverse (file-seq dir)))))))

(defn- run
  "Runs Git, with the input `:in` and the index `:index` if given, and returns {:exit :out :err}.
   It has ended when this returns or throws: it is not killed, since what it started would go
   on. All its streams are files, so that it never waits for this thread, nor ends because
   this thread has failed."
  ([dir args] (run dir args nil))
  ([dir args {:keys [in index]}]
   (with-temporary
     (fn [tmp]
       (let [[in-file out err] (map #(io/file tmp %) ["in" "out" "err"])
             ;; a repository's configuration must not hide or leave out files
             command (into ["git" "--no-replace-objects" "-c" "core.ignoreStat=false" "-c" "core.sparseCheckout=false" "-C" (str dir)] args)
             _ (spit in-file (str in))
             builder (doto (ProcessBuilder. ^java.util.List command)
                       (.redirectInput ^File in-file)
                       (.redirectOutput ^File out)
                       (.redirectError ^File err))
             _ (when index (.put (.environment builder) "GIT_INDEX_FILE" (str index)))
             process (.start builder)]
         (wait-for! process)
         {:exit (.exitValue process) :out (str/trim (slurp out)) :err (str/trim (slurp err))})))))

(defn- check [args {:keys [exit out err]}]
  (if (= 0 exit)
    out
    (throw (ex-info (str "git " (first args) " failed: " err) {:type ::failed :args (vec args) :exit exit}))))

(defn git "The output of `git args…` in `dir`, trimmed. Throws if it fails." [dir & args] (check args (run dir args)))
(defn- git? [dir & args] (zero? (:exit (run dir args))))

(defn- reference [branch] (str "refs/heads/" branch))
(defn- object-types
  "What Git finds under the names `objects`: a type, or nil if there is nothing. Throws if it
   cannot tell: it reports an object that it may not read as missing, and complains beside it."
  [dir objects]
  (let [args ["cat-file" "--batch-check=%(objecttype)"]
        {:keys [err] :as result} (run dir args {:in (str/join "\n" objects)})
        types (map #(when-not (str/ends-with? % " missing") %) (str/split-lines (check args result)))]
    (when-not (or (every? some? types) (= "" err)) (check args (assoc result :exit :unreadable)))
    types))
(defn- commit? [dir version] (= ["commit"] (object-types dir [version])))
(defn- incomplete? "Whether Git finds that something in the commit is missing." [dir version]
  (let [{:keys [exit out]} (run dir ["rev-list" "--objects" "--no-walk" "--missing=print" version])
        suspects (when (= 0 exit) (keep #(second (re-matches #"\?(\S+).*" %)) (str/split-lines out)))]
    (boolean (and (seq suspects) (try (some nil? (object-types dir suspects)) (catch clojure.lang.ExceptionInfo _ false))))))

;; Git reads the entries of all worktrees when it adds or removes one, and fails on one
;; that is half made. Files are written outside the lock.
(def ^:private worktrees-lock (Object.))

(defn- add-worktree! [dir path branch settings]
  (locking worktrees-lock (git dir "worktree" "add" "-q" "--no-checkout" (str path) branch))
  (apply git path (concat settings ["reset" "-q" "--hard"])))

(defn- remove-worktree! [dir path]
  (when (.exists (io/file path))
    (locking worktrees-lock (git dir "worktree" "remove" "--force" "--force" (str path)))))

(defn- stored-modes [^Path path] (set (Files/getPosixFilePermissions path (make-array LinkOption 0))))
(defn- keeps-modes?
  "Whether the file system stores that its owner can execute `path`, and that not. It can store
   it and yet execute no file, or show every file as one that can be executed."
  [^Path path]
  (let [stored #(stored-modes path)
        keeps? (fn [permissions] (Files/setPosixFilePermissions path permissions) (= permissions (stored)))]
    (and (keeps? (conj (stored) PosixFilePermission/OWNER_EXECUTE))
         (keeps? (disj (stored) PosixFilePermission/OWNER_EXECUTE)))))

(defn- file-settings
  "Settings by which Git sees all of a file that the file system of `dir` has, whatever the
   repository says: whether it can be executed, and whether it is a symbolic link."
  [dir]
  (.mkdirs (io/file dir))
  (let [probe (File/createTempFile "probe" nil (io/file dir)) link (io/file dir (str (.getName probe) ".link"))
        can? (fn [f] (try (boolean (f)) (catch Exception _ false)))
        modes? (can? #(keeps-modes? (.toPath probe)))
        links? (can? #(Files/createSymbolicLink (.toPath link) (.toPath probe) (make-array FileAttribute 0)))]
    (.delete link) (.delete probe)
    (cond-> [] modes? (into ["-c" "core.fileMode=true"]) links? (into ["-c" "core.symlinks=true"]))))

(defn- changed?
  "Whether the worktree at `path` has anything that is not committed. Its own index knows what
   is staged, but can be told to pass over changed files; a new `index` of the commit cannot."
  [path settings index]
  (let [args (concat settings ["-c" "core.ignoreCase=false" "-c" "core.fsmonitor=false" "-c" "core.untrackedCache=false"
                               "status" "--porcelain" "--untracked-files=all" "--ignore-submodules=none"])]
    (not= "" (check args (run path args {:index index})))))

(defrecord GitStore [identity dir canonical worktrees]
  store/Store
  (-identity [_] identity)
  (-head [_]
    ;; the pattern also names what is below it, and `rev-parse` tries other names
    (let [args ["for-each-ref" "--format=%(refname) %(objecttype) %(objectname) %(symref)" (reference canonical)]
          {:keys [err] :as result} (run dir args)
          [_ type commit other] (some #(when (= (reference canonical) (first %)) %) (map #(str/split % #" ") (str/split-lines (check args result))))]
      (when-not (if type (= "commit" type) (= "" err))
        (check args (assoc result :exit :no-commit)))
      (when other
        (throw (ex-info "The branch is another name of a branch"
                        {:type :org.replikativ.spindel.stores/unsupported :why :symbolic :branch canonical :of other})))
      commit))
  (-view [_ version f]
    (when-not (commit? dir version) (throw (store/gone version)))
    (try (f {:dir (str dir) :commit version})
         (catch Throwable t (throw (if (incomplete? dir version) (store/gone version t) t)))))
  (-attempt! [this root base f]
    (if (or (.exists (io/file worktrees root))
            (try (store/-branch! this root base) false
                 (catch Exception e
                   (if (git? dir "show-ref" "--verify" "--quiet" (reference root)) true (throw e)))))
      ::store/root-exists
      (store/-write! this root f)))
  (-remove! [_ branches]
    (run! #(remove-worktree! dir (io/file worktrees %)) branches)
    ;; `f` can have made its branch a symbolic one: only that goes, not what it names
    (check ["update-ref"] (run dir ["update-ref" "--no-deref" "--stdin"] {:in (apply str (map #(str "delete " (reference %) "\n") branches))}))
    nil)
  (-branches [_] (remove str/blank? (str/split-lines (git dir "for-each-ref" "--format=%(refname:lstrip=2)" "refs/heads"))))

  store/PrivateBranches
  (-branch! [_ branch version]
    (when-not (commit? dir version) (throw (store/gone version)))
    (git dir "update-ref" "--no-deref" (reference branch) version (apply str (repeat (count version) "0"))))
  (-write! [_ branch f]
    (let [path (io/file worktrees branch) own (reference branch) before (git dir "rev-parse" own) settings (file-settings worktrees)]
      (try
        (add-worktree! dir path branch settings)
        (let [value (f (str path)) version (git dir "rev-parse" own)
              refuse! (fn [why message] (throw (store/incomplete why message {:before before :after version})))]
          (when-not (= own (:out (run path ["symbolic-ref" "-q" "HEAD"])))
            (refuse! :head "The worktree is not on its branch any more"))
          (when (or (changed? path settings nil) (with-temporary #(let [index (io/file % "index")]
                                                                    (check ["read-tree"] (run path ["read-tree" version] {:index index}))
                                                                    (changed? path settings index))))
            (refuse! :uncommitted "The worktree has uncommitted files"))
          (when-not (git? dir "merge-base" "--is-ancestor" before version)
            (refuse! :history "The branch lost the version it began with"))
          [version value])
        (finally (remove-worktree! dir path))))))

(def ^:private selecting
  ["GIT_DIR" "GIT_WORK_TREE" "GIT_INDEX_FILE" "GIT_COMMON_DIR" "GIT_OBJECT_DIRECTORY" "GIT_ALTERNATE_OBJECT_DIRECTORIES" "GIT_NAMESPACE"])
(defn- environment [name] (System/getenv name))

(defn git-store
  "The repository at `dir`, `branch` being the canonical one. The worktrees of running
   writes are made in the repository's Git directory, or in the directory `:worktrees`.
   Refused are repositories whose objects are partly elsewhere: another one can remove
   them (alternates, `git clone --shared`), or they are only fetched when read (partial clones).
   So is a process whose environment names a repository, a worktree or an index: every Git that
   it starts, also in `f`, would use that one."
  ([dir branch] (git-store dir branch nil))
  ([dir branch {:keys [worktrees]}]
   (let [refuse! (fn [why message data] (throw (ex-info message (assoc data :type :org.replikativ.spindel.stores/unsupported :why why))))
         partly "The repository does not have all its objects itself"]
     (when-let [names (seq (filter environment selecting))] (refuse! :environment "The environment selects a repository" {:names (vec names)}))
     (let [common (git dir "rev-parse" "--path-format=absolute" "--git-common-dir")]
       (when (.exists (io/file common "objects" "info" "alternates")) (refuse! :alternates partly nil))
       (when (git? dir "config" "--get-regexp" "^(extensions\\.partialclone|remote\\..*\\.promisor)$") (refuse! :partial-clone partly nil))
       (->GitStore [:git (.getCanonicalPath (io/file common)) branch] (str dir) branch (.getAbsoluteFile (io/file (or worktrees (io/file common "spindel-worktrees")))))))))
