(ns org.replikativ.spindel.tests.host-frame-test
  "A creation by host code starts from the thread's binding frame without
   `*world*` (engine `host-frame`). Creations in a loop under one
   `with-world` reuse one stripped frame."
  (:require [clojure.test :refer [deftest is]]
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

(deftest creations-under-one-binding-reuse-the-stripped-frame
  (let [w (sp/world)]
    (try
      (binding [*probe* 1]
        (sp/with-world w
          ;; Hold the weakly cached frame and take each sample outside `is`,
          ;; which binds the assertion location on Jolt.
          (let [held (#'engine/host-frame)
                ts (vec (repeatedly 50 #(sp/task (body-view))))
                after-create (#'engine/host-frame)
                values (mapv sp/value ts)
                after-read (#'engine/host-frame)]
            (is (identical? held after-create) "creating tasks reuses the frame")
            (is (= (repeat 50 [1 false]) values))
            (is (identical? held after-read) "reading task results preserves the cache"))))
      (finally (sp/release-world! w)))))
