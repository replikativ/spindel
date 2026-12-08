(ns org.replikativ.spindel.tests.host-frame-test
  "A creation by host code starts from the thread's binding frame without
   `*world*` (engine `host-frame`). Creations in a loop under one
   `with-world` reuse one stripped frame."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.impl.engine :as engine]))

(def ^:dynamic *probe* :root)

(defn- body-view []
  [*probe* (some? @#'engine/*world*)])

(deftest a-task-sees-the-hosts-bindings-but-not-its-world
  (let [w (sp/world)]
    (try
      (binding [*probe* 7]
        (sp/with-world w
          (is (= [[7 false] [7 false]]
                 [(sp/value (sp/task (body-view)))
                  (sp/value (sp/task (body-view)))]))))
      (finally (sp/release-world! w)))))

(deftest creations-under-one-binding-walk-the-frame-once
  ;; the predecessor of a `with-world` frame is walked for the first
  ;; creation; the next ones hit the frame cache
  (let [w (sp/world)
        walks (atom 0)
        walk @#'engine/prev-plus-world]
    (try
      (with-redefs [engine/prev-plus-world (fn [f] (swap! walks inc) (walk f))]
        (binding [*probe* 1]
          (sp/with-world w
            ;; the cache holds the stripped frame weakly: hold it here, so a
            ;; GC between creations cannot clear it
            (let [held (#'engine/host-frame)
                  ts (vec (repeatedly 50 #(sp/task (body-view))))]
              (is (= (repeat 50 [1 false]) (map sp/value ts)))
              (is (identical? held (#'engine/host-frame)))))))
      (testing "one walk for the first of 51 creations"
        (is (= 1 @walks)))
      (finally (sp/release-world! w)))))
