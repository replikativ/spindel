(ns org.replikativ.spindel.tests.port.atom-missing-state-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]]))

(use-fixtures :each checked-fixture)

(deftest rebinding-within-the-lineage-is-silent
  (let [a (core/atom 1) child (core/fork! (core/current-world)) grandchild (core/fork! child)]
    (try
      (core/with-world grandchild (is (= 1 @a)) (swap! a inc) (is (= 2 @a)))
      (is (= 1 @a))
      (let [d (core/deferred) m (core/mailbox {:capacity 2})
            ;; Sources created after a fork belong to a later basis: fork now.
            fresh-child (core/fork! (core/current-world))]
        (try
          (is (true? (core/deliver! (core/in-world fresh-child d) :v)))
          (let [cm (core/in-world fresh-child m)]
            (is (true? (core/post! cm :msg))) (is (true? (cm :msg))))
          (finally (core/release-world! fresh-child))))
      (finally (core/release-world! grandchild) (core/release-world! child)))))

(deftest access-from-outside-the-lineage-is-signalled
  (let [root (core/current-world) left (core/fork! root) right (core/fork! root)
        a (core/with-world left (core/atom 0))
        d (core/deferred left) m (core/mailbox left {:capacity 1})]
    (try
      (doseq [w [right root]]
        (core/with-world w
          (is (thrown? Exception (deref a)))
          (is (thrown? Exception (swap! a inc)))
          (is (thrown? Exception (core/deliver! (core/in-world w d) :v)))
          (is (thrown? Exception (core/post! (core/in-world w m) :msg)))
          (is (thrown? Exception ((core/in-world w m) :msg)))))
      (core/with-world left
        (is (= 0 @a)) (is (true? (core/deliver! d :v))) (is (true? (m :msg))))
      (finally (core/release-world! left) (core/release-world! right)))))

;; dropped: the old default :warn missing-state mode. the runtime always throws
;; ::invalid :missing-state (design R6); both consumers' tests already ran
;; with -Dspindel.missing-state=throw.