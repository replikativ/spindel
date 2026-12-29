(ns org.replikativ.spindel.stores.killed
  "A process that writes until it is killed (V18). It loads only the store it uses."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [org.replikativ.spindel.core :as sp :refer [task world]]
            [org.replikativ.spindel.stores :as stores]))

(defn datahike [config]
  (let [transact (requiring-resolve 'datahike.api/transact)]
    {:store ((requiring-resolve 'org.replikativ.spindel.stores.datahike/datahike-store) ((requiring-resolve 'datahike.api/connect) config))
     :put (fn [x] (fn [conn] (transact conn [{:n x}]) nil))}))

(defn git [dir]
  (let [git (requiring-resolve 'org.replikativ.spindel.stores.git/git)]
    {:store ((requiring-resolve 'org.replikativ.spindel.stores.git/git-store) dir "main")
     :put (fn [x] (fn [dir] (spit (io/file dir (str "f" x)) (str x)) (git dir "add" ".") (git dir "commit" "-q" "-m" (str x)) nil))}))

(defn write! "Writes 1000, 1001, … four at a time, and prints the version after each four." [{:keys [store put]}]
  (let [root (world) _ (stores/register! root "s" store) f (stores/fork! root)]
    (println "session" stores/session)
    (doseq [part (partition-all 4 (iterate inc 1000))]
      (run! #(sp/value % 20000 nil) (sp/with-world f (mapv #(task (stores/write "s" (put %))) part)))
      (println "version" (str (get (stores/versions f) "s"))))))

(defn killed-after
  "[session version…] of a process that writes to the store `(kind arg)`, killed when
   it has printed `n` versions."
  [n kind arg]
  (let [process (.start (.redirectError
                         (ProcessBuilder. ^java.util.List
                          [(str (System/getProperty "java.home") "/bin/java") "-Xmx400m" "-XX:TieredStopAtLevel=1"
                           "-cp" (System/getProperty "java.class.path") "clojure.main" "-e"
                           (pr-str (list 'do '(require 'org.replikativ.spindel.stores.killed)
                                         (list 'org.replikativ.spindel.stores.killed/write! (list kind arg))))])
                         java.lang.ProcessBuilder$Redirect/DISCARD))]
    (try (into [] (comp (map #(str/split % #" ")) (filter #(#{"session" "version"} (first %))) (map second) (take (inc n)))
               (line-seq (io/reader (.getInputStream process))))
         (finally (.destroyForcibly process) (.waitFor process)))))
