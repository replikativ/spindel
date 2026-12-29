(ns org.replikativ.spindel.stores.git
  "Git repositories as world stores. A version is a commit's name. `view` gets
   {:dir :commit} and reads the files of the commit with Git, as with
   `(git dir \"show\" (str commit \":path\"))`. `write` gets the path of a worktree of its
   own, in which it changes files and commits them.

   Git's collection does not know the operations of others: do not run `git gc` or
   `git prune` while a world uses the repository (V17)."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [org.replikativ.spindel.stores.store :as store]))

(set! *warn-on-reflection* true)

(defn- run [dir args & options] (apply shell/sh (concat ["git" "-C" (str dir)] args options)))

(defn git "The output of `git args…` in `dir`, trimmed. Throws if it fails." [dir & args]
  (let [{:keys [exit out err]} (run dir args)]
    (if (zero? exit)
      (str/trim out)
      (throw (ex-info (str "git " (first args) " failed: " (str/trim err)) {:type ::failed :args (vec args) :exit exit})))))

(defn- git? [dir & args] (zero? (:exit (run dir args))))
(defn- reference [branch] (str "refs/heads/" branch))
(defn- commit? [dir version] (git? dir "cat-file" "-e" (str version "^{commit}")))

;; Git reads the entries of all worktrees when it adds or removes one, and fails on one
;; that is half made. Files are written outside the lock.
(def ^:private worktrees-lock (Object.))

(defn- add-worktree! [dir path branch]
  (locking worktrees-lock (git dir "worktree" "add" "-q" "--no-checkout" (str path) branch))
  (git path "reset" "-q" "--hard"))

(defn- remove-worktree! [dir path]
  (when (.exists (io/file path))
    (locking worktrees-lock (git dir "worktree" "remove" "--force" "--force" (str path)))))

(defrecord GitStore [dir canonical worktrees]
  store/Store
  (-identity [_] [:git (git dir "rev-parse" "--path-format=absolute" "--git-common-dir") canonical])
  (-head [_] (when (git? dir "rev-parse" "-q" "--verify" (reference canonical)) (git dir "rev-parse" (reference canonical))))
  (-view [_ version f]
    (when-not (commit? dir version) (throw (store/gone version)))
    (f {:dir (str dir) :commit version}))
  (-branch! [_ branch version]
    (when-not (commit? dir version) (throw (store/gone version)))
    (git dir "update-ref" (reference branch) version (apply str (repeat (count version) "0"))))
  (-write! [_ branch f]
    (let [path (io/file worktrees branch) own (reference branch) before (git dir "rev-parse" own)]
      (try
        (add-worktree! dir path branch)
        (let [value (f (str path)) version (git dir "rev-parse" own)
              refuse! (fn [why message] (throw (store/incomplete why message {:before before :after version})))]
          (when-not (= own (:out (update (run path ["symbolic-ref" "-q" "HEAD"]) :out str/trim)))
            (refuse! :head "The worktree is not on its branch any more"))
          (when-not (= "" (git path "status" "--porcelain")) (refuse! :uncommitted "The worktree has uncommitted files"))
          (when-not (git? dir "merge-base" "--is-ancestor" before version)
            (refuse! :history "The branch lost the version it began with"))
          [version value])
        (finally (remove-worktree! dir path)))))
  (-remove! [this branches]
    (run! #(remove-worktree! dir (io/file worktrees %)) branches)
    (let [there (set (store/-branches this))
          {:keys [exit err]} (run dir ["update-ref" "--stdin"] :in (apply str (map #(str "delete " (reference %) "\n") (filter there branches))))]
      (when-not (zero? exit) (throw (ex-info (str "git update-ref failed: " (str/trim err)) {:type ::failed :exit exit})))))
  (-branches [_] (remove str/blank? (str/split-lines (git dir "for-each-ref" "--format=%(refname:lstrip=2)" "refs/heads")))))

(defn git-store
  "The repository at `dir`, `branch` being the canonical one. The worktrees of running
   writes are made in the repository's Git directory, or in the directory `:worktrees`."
  ([dir branch] (git-store dir branch nil))
  ([dir branch {:keys [worktrees]}]
   (->GitStore dir branch (or worktrees (io/file (git dir "rev-parse" "--path-format=absolute" "--git-common-dir") "spindel-worktrees")))))
