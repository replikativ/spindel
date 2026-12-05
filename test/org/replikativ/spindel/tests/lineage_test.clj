(ns org.replikativ.spindel.tests.lineage-test
  "§8.1: a world reaches only rows it inherited: created by itself, or by an
   ancestor before the fork that leads to it."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(defn- lineage? [t] (= :lineage (:spindel/invalid (ex-data t))))

(defmacro refused? [form]
  `(try ~form false (catch clojure.lang.ExceptionInfo t# (lineage? t#))))

(deftest a-row-from-before-the-fork-is-inherited
  (let [root (core/current-world) s (core/signal 1) c (core/fork! root)]
    (try
      (is (= 1 @(core/in-world c s)))
      (finally (core/release-world! c)))))

(deftest a-row-created-after-the-fork-is-not
  (let [root (core/current-world) c (core/fork! root) s (core/signal 1)]
    (try
      (is (refused? (core/in-world c s)))
      (finally (core/release-world! c)))))

(deftest a-grandchild-inherits-from-every-ancestor-up-to-its-forks
  (let [root (core/current-world) a (core/signal :a) c (core/fork! root)
        b (core/with-world c (core/signal :b))
        g (core/fork! c)
        late (core/with-world c (core/signal :late))]
    (try
      (is (= :a @(core/in-world g a)))
      (is (= :b @(core/in-world g b)))
      (is (refused? (core/in-world g late)))
      (finally (core/release-world! g) (core/release-world! c)))))

(deftest a-siblings-row-older-than-the-fork-is-not-inherited
  (let [root (core/current-world) left (core/fork! root)
        d (core/with-world left (core/deferred))
        right (core/fork! root)]
    (try
      (is (refused? (core/in-world right d)) "d is older than right's fork point but was never in root")
      (finally (core/release-world! left) (core/release-world! right)))))

(deftest a-foreign-handle-is-refused-where-it-is-used
  (let [root (core/current-world) c (core/fork! root) s (core/signal 0)]
    (try
      (is (refused? (core/host-call! c #(engine/row-of s))))
      (finally (core/release-world! c)))))
