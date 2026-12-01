(ns org.replikativ.spindel.tests.aot-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core])
  (:import [clojure.lang Compiler DynamicClassLoader RT]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

(defn- body [effect n]
  (let [values (mapv #(symbol (str "value" %)) (range (inc n)))]
    (list 'let
          (into [(first values) 0]
                (mapcat (fn [[prior value]]
                          [value (list '+ prior (list effect (list 'if (list 'even? prior) 'a 'b)))])
                        (partition 2 1 values)))
          (peek values))))

(defn- source [ns-name kind n]
  (let [expr (body 'core/await n)
        wrapped (case kind
                  :task (list 'core/task expr)
                  :spin (list 'core/spin expr)
                  :aseq (list 'core/aseq '[state true] (list 'when 'state [expr nil])))]
    (str (pr-str (list 'ns ns-name '(:require [org.replikativ.spindel.core :as core]))) "\n"
         (pr-str (list 'defn 'body '[a b] wrapped)) "\n")))

(defn- compile-body! [ns-name source]
  (let [root (.toFile (Files/createTempDirectory "spindel-v2-aot-" (make-array FileAttribute 0)))
        src (io/file root "src")
        classes (io/file root "classes")
        file (io/file src (str (str/replace (str ns-name) "." "/") ".clj"))]
    (try
      (io/make-parents file)
      (spit file source)
      (.mkdir classes)
      (with-open [loader (DynamicClassLoader. (RT/baseLoader))]
        (.addURL loader (.toURL (.toURI src)))
        (with-bindings {Compiler/LOADER loader
                        #'*compile-path* (.getPath classes)}
          (compile ns-name)))
      (finally
        (when (find-ns ns-name) (remove-ns ns-name))
        (doseq [entry (reverse (file-seq root))]
          (io/delete-file entry))))))

;; partial-cps >= 0.1.74 bounds continuation nesting, so AOT class file names
;; stay under the 255-byte filesystem limit however long the body is.
(deftest long-effect-bodies-aot-compile
  (doseq [kind [:task :spin :aseq]]
    (testing (name kind)
      (let [ns-name (symbol (str "aot_repro." (name kind)))]
        (is (= ns-name (compile-body! ns-name (source ns-name kind 28))))))))
