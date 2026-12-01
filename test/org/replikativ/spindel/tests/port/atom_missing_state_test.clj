(ns org.replikativ.spindel.tests.port.atom-missing-state-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(deftest rebinding-within-the-lineage-is-silent
  (let [a (core/atom 1) child (core/fork! core/*world*) grandchild (core/fork! child)]
    (try
      (binding [core/*world* grandchild] (is (= 1 @a)) (swap! a inc) (is (= 2 @a)))
      (is (= 1 @a))
      (let [d (core/deferred) m (core/mailbox)
            ;; Sources created after a fork belong to a later basis: fork now.
            fresh-child (core/fork! core/*world*)]
        (try
          (is (= :v (core/deliver! (core/in-world fresh-child d) :v)))
          (let [cm (core/in-world fresh-child m)]
            (is (nil? (core/post! cm :msg))) (is (nil? (cm :msg))))
          (finally (core/release-world! fresh-child))))
      (finally (core/release-world! grandchild) (core/release-world! child)))))

(deftest access-from-outside-the-lineage-is-signalled
  (let [root core/*world* left (core/fork! root) right (core/fork! root)
        a (binding [core/*world* left] (core/atom 0))
        d (core/deferred left) m (core/mailbox left)]
    (try
      (doseq [w [right root]]
        (binding [core/*world* w]
          (is (thrown? Exception (deref a)))
          (is (thrown? Exception (swap! a inc)))
          (is (thrown? Exception (core/deliver! (core/in-world w d) :v)))
          (is (thrown? Exception (core/post! (core/in-world w m) :msg)))
          (is (thrown? Exception ((core/in-world w m) :msg)))))
      (binding [core/*world* left]
        (is (= 0 @a)) (is (= :v (core/deliver! d :v))) (is (nil? (m :msg))))
      (finally (core/release-world! left) (core/release-world! right)))))

;; dropped: the old default :warn missing-state mode. the runtime always throws
;; {:spindel/missing-state id} (design R6); both consumers' tests already ran
;; with -Dspindel.missing-state=throw.