(ns org.replikativ.spindel.stores.op-join-oracle-test
  "Exercise the result-first schedule with an actual task and controller."
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as sp :refer [task]]
            [spindel.op-join :as model]))

(deftest result-before-return
  (doseq [joined? [false true]]
    (testing (if joined? "joined wait" "ordinary wait")
      (let [w (sp/world)
            settled (promise)
            return (promise)
            resumed (promise)
            op (fn [resolve _]
                 (resolve :value)
                 (deliver settled true)
                 (deref return 10000 nil))]
        (try
          (let [t (sp/with-world w
                    (task
                     (let [v (sp/await-op op {:join-before-resume? joined?})]
                       (deliver resumed true)
                       v)))]
            (is (= true (deref settled 3000 false)))
            (let [expected (model/op-deliverable joined? false true)]
              (is (= expected (deref resumed (if expected 3000 100) false))))
            (deliver return true)
            (is (= :value (sp/value t 3000 ::timeout)))
            (is (= (model/op-deliverable joined? true true) (realized? resumed))))
          (finally
            (deliver return true)
            (sp/release-world! w)
            (is (true? (sp/await-complete w 3000 false)))))))))
