(ns org.replikativ.spindel.stores.git
  "Git repositories as world stores. A version is a commit's name, and what belongs to it
   is what is committed: a file that Git ignores does not, and of a submodule or a file in
   LFS it is the reference. `view` gets {:dir :commit} and reads the files of the commit with
   Git, as with `(git dir \"show\" (str commit \":path\"))`. `write` gets the path of a
   worktree of its own, in which it changes files and commits them.

   Git's collection does not know the operations of others: turn `gc.auto` off, and do not
   run `git gc` or `git prune` while a world uses the repository (V17)."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [org.replikativ.spindel.stores.store :as store])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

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
(defn- commit? [dir version] (git? dir "cat-file" "-e" (str version "^{commit}")))
(defn- complete? "Whether everything in the commit is there." [dir version]
  (git? dir "rev-list" "--quiet" "--objects" "--no-walk" version))

;; Git reads the entries of all worktrees when it adds or removes one, and fails on one
;; that is half made. Files are written outside the lock.
(def ^:private worktrees-lock (Object.))

(defn- add-worktree! [dir path branch]
  (locking worktrees-lock (git dir "worktree" "add" "-q" "--no-checkout" (str path) branch))
  (git path "reset" "-q" "--hard"))

(defn- remove-worktree! [dir path]
  (when (.exists (io/file path))
    (locking worktrees-lock (git dir "worktree" "remove" "--force" "--force" (str path)))))

(defn- changed?
  "Whether the worktree at `path` has anything that is not committed. Its own index knows what
   is staged, but can be told to pass over changed files; a new `index` of the commit cannot."
  [path index]
  (let [args ["-c" "core.ignoreCase=false" "-c" "core.fsmonitor=false" "-c" "core.untrackedCache=false"
              "status" "--porcelain" "--untracked-files=all" "--ignore-submodules=none"]]
    (not= "" (check args (run path args {:index index})))))

(defrecord GitStore [identity dir canonical worktrees]
  store/Store
  (-identity [_] identity)
  (-head [_]
    ;; the pattern also names what is below it, and `rev-parse` tries other names
    (let [args ["for-each-ref" "--format=%(refname) %(objectname)" (reference canonical)]
          {:keys [err] :as result} (run dir args)
          head (some (fn [line] (let [[name commit] (str/split line #" ")] (when (= name (reference canonical)) commit)))
                     (str/split-lines (check args result)))]
      (when-not (or head (= "" err)) (check args (assoc result :exit :broken)))
      head))
  (-view [_ version f]
    (when-not (commit? dir version) (throw (store/gone version)))
    (try (f {:dir (str dir) :commit version})
         (catch Throwable t (throw (if (complete? dir version) t (store/gone version t))))))
  (-branch! [_ branch version]
    (when-not (commit? dir version) (throw (store/gone version)))
    (git dir "update-ref" "--no-deref" (reference branch) version (apply str (repeat (count version) "0"))))
  (-write! [_ branch f]
    (let [path (io/file worktrees branch) own (reference branch) before (git dir "rev-parse" own)]
      (try
        (add-worktree! dir path branch)
        (let [value (f (str path)) version (git dir "rev-parse" own)
              refuse! (fn [why message] (throw (store/incomplete why message {:before before :after version})))]
          (when-not (= own (:out (run path ["symbolic-ref" "-q" "HEAD"])))
            (refuse! :head "The worktree is not on its branch any more"))
          (when (or (changed? path nil) (with-temporary #(let [index (io/file % "index")]
                                                           (check ["read-tree"] (run path ["read-tree" version] {:index index}))
                                                           (changed? path index))))
            (refuse! :uncommitted "The worktree has uncommitted files"))
          (when-not (git? dir "merge-base" "--is-ancestor" before version)
            (refuse! :history "The branch lost the version it began with"))
          [version value])
        (finally (remove-worktree! dir path)))))
  (-remove! [this branches]
    (run! #(remove-worktree! dir (io/file worktrees %)) branches)
    ;; `f` can have made its branch a symbolic one: only that goes, not what it names
    (check ["update-ref"] (run dir ["update-ref" "--no-deref" "--stdin"] {:in (apply str (map #(str "delete " (reference %) "\n") branches))}))
    nil)
  (-branches [_] (remove str/blank? (str/split-lines (git dir "for-each-ref" "--format=%(refname:lstrip=2)" "refs/heads")))))

(defn git-store
  "The repository at `dir`, `branch` being the canonical one. The worktrees of running
   writes are made in the repository's Git directory, or in the directory `:worktrees`.
   Refused are repositories whose objects are partly elsewhere: another one can remove
   them (alternates, `git clone --shared`), or they are only fetched when read (partial clones)."
  ([dir branch] (git-store dir branch nil))
  ([dir branch {:keys [worktrees]}]
   (let [common (git dir "rev-parse" "--path-format=absolute" "--git-common-dir")
         refuse! (fn [why] (throw (ex-info (str "The repository does not have all its objects itself: " why)
                                           {:type :org.replikativ.spindel.stores/unsupported :why why})))]
     (when (.exists (io/file common "objects" "info" "alternates")) (refuse! :alternates))
     (when (git? dir "config" "--get-regexp" "^(extensions\\.partialclone|remote\\..*\\.promisor)$") (refuse! :partial-clone))
     (->GitStore [:git common branch] (str dir) branch (or worktrees (io/file common "spindel-worktrees"))))))
