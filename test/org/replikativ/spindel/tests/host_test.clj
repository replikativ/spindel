(ns org.replikativ.spindel.tests.host-test
  "The embedder host surface: executor, execute!, weak/deref-weak and
   schedule!/unschedule!."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.core :as sp]
            [org.replikativ.spindel.host :as host]))

(deftest execute-runs-later-on-the-executor
  (let [p (promise)]
    (is (nil? (host/execute! (host/executor) #(deliver p (Thread/currentThread)))))
    (let [t (deref p 2000 nil)]
      (is (some? t))
      (is (not= (Thread/currentThread) t)))))

(deftest a-scheduled-timer-fires-once-or-is-withdrawn
  (let [fired (promise)
        t (host/schedule! 10 #(deliver fired :fired))]
    (is (= :fired (deref fired 2000 nil)))
    (is (not (host/unschedule! t)) "a fired timer cannot be withdrawn"))
  (let [fired (atom false)
        t (host/schedule! 60000 #(reset! fired true))]
    (is (true? (host/unschedule! t)))
    (is (not (host/unschedule! t)) "withdrawn once")
    (is (false? @fired))))

(deftest weak-references-hold-their-referent-until-collected
  (let [x (Object.)
        r (host/weak x)]
    (is (identical? x (host/deref-weak r)))
    (is (nil? (host/deref-weak nil)))))

(deftest an-empty-fork-can-publish-completion
  (let [parent (sp/world)]
    (try
      (let [child (sp/fork! parent)]
        (try
          (is (sp/descendant? child parent))
          (finally (sp/release-world! child)))
        (is (true? (sp/await-complete child 5000 false)))
        (is (not (sp/released? parent))))
      (finally (sp/release-world! parent)))
    (is (true? (sp/await-complete parent 5000 false)))))
