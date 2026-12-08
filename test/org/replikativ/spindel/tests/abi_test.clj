(ns org.replikativ.spindel.tests.abi-test
  "The macro ABI seen from outside the library (design rev 3 §2): the
   external fixture `abi-consumer.fixture` uses every public macro. Its
   expansions may name only public vars; those that are not documented API
   are `^:no-doc` expansion targets, listed in
   `abi_consumer/expansion_targets.edn`. The fixture AOT-compiles and runs.

   This runs in the suite's JVM against the source tree, not in a fresh JVM
   against a staged jar: the artifact check of design §2 (staged jar, clean
   process) belongs to the step-10 artifact certification. The CLJS side is
   bin/run-abi-cljs."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.dom.render :as render]
            [org.replikativ.spindel.testing.dom :as tdom])
  (:import [clojure.lang Compiler DynamicClassLoader RT]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

(defn- fixture-forms []
  (with-open [r (java.io.PushbackReader. (io/reader (io/resource "abi_consumer/fixture.cljc")))]
    (binding [*read-eval* false]
      (doall (take-while #(not= ::eof %)
                         (repeatedly #(read {:eof ::eof :read-cond :allow :features #{:clj}} r)))))))

(defn- expansion-symbols []
  (require 'abi-consumer.fixture)
  (let [syms (atom #{})]
    (binding [*ns* (find-ns 'abi-consumer.fixture)]
      (doseq [f (rest (fixture-forms))]
        (walk/postwalk (fn [x]
                         (when (and (symbol? x) (some-> (namespace x) (str/starts-with? "org.replikativ.spindel")))
                           (swap! syms conj x))
                         x)
                       (walk/macroexpand-all f))))
    @syms))

(deftest expansions-name-only-public-vars
  (let [syms (expansion-symbols)
        targets (:clj (edn/read-string (slurp (io/resource "abi_consumer/expansion_targets.edn"))))]
    (is (seq syms))
    (doseq [s syms]
      (let [v (resolve s)]
        (is (some? v) (str s " resolves"))
        (is (not (:private (meta v))) (str s " is public"))))
    (testing "every undocumented target is a listed ^:no-doc expansion target"
      (is (= targets (into (sorted-set) (filter #(:no-doc (meta (resolve %)))) syms))))))

(defn- compile-fixture! []
  (let [root (.toFile (Files/createTempDirectory "spindel-abi-" (make-array FileAttribute 0)))
        classes (io/file root "classes")]
    (try
      (.mkdir classes)
      (with-open [loader (DynamicClassLoader. (RT/baseLoader))]
        (with-bindings {Compiler/LOADER loader #'*compile-path* (.getPath classes)}
          (compile 'abi-consumer.fixture)))
      (.exists (io/file classes "abi_consumer/fixture__init.class"))
      (finally
        (doseq [entry (reverse (file-seq root))] (io/delete-file entry))))))

(deftest the-fixture-aot-compiles-and-runs
  (is (true? (compile-fixture!)))
  (require 'abi-consumer.fixture)
  (let [bodies (resolve 'abi-consumer.fixture/bodies)
        control-bodies (resolve 'abi-consumer.fixture/control-bodies)
        view (resolve 'abi-consumer.fixture/view)
        batched! (resolve 'abi-consumer.fixture/batched!)
        w (core/world)]
    (try
      (doseq [[h expected] (concat (bodies w) (control-bodies w))]
        (is (= expected (core/value h 5000 ::timeout))))
      (let [[mock rows mount] (view w)
            d (:discharge mock)
            page #(tdom/dom d :container)
            settled? (fn [f] (loop [n 0] (cond (f) true (> n 400) false
                                               :else (do (Thread/sleep 5) (recur (inc n))))))]
        (is (settled? #(= 4 (count (get-in (page) [0 3])))))
        (is (= [:div {:class "app"} [:h1 {} "title"]] (subvec (first (page)) 0 3)))
        (batched! w rows)
        (is (settled? #(= [:ul {} [:li {} "b2"]] (get-in (page) [0 3]))))
        (render/unmount! mount))
      (is (= "<div id=\"x\"><b>static</b></div>" ((resolve 'abi-consumer.fixture/static-html))))
      (finally (core/release-world! w)))))

(deftest the-facade-consumer-runs
  (require 'abi-consumer.facade)
  (let [bodies (resolve 'abi-consumer.facade/bodies)
        w (core/world)]
    (try
      (doseq [[h expected] (bodies w)]
        (is (= expected (core/value h 5000 ::timeout))))
      (finally (core/release-world! w)))))
