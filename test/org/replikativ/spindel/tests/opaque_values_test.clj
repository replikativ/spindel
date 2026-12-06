(ns org.replikativ.spindel.tests.opaque-values-test
  "Opaque values (design note §3, B1): the raw publication's lookup, the
   savepoint session, `next-seed!` and `trace/anchor-id`."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.engine :as engine]))

(defn- settle [] (Thread/sleep 50))

(defn- error-data [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest a-publication-answers-only-its-public-keys
  (let [w (core/world)
        pubs (atom [])]
    (try
      (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
      (let [t (core/with-world w (task (inc (core/savepoint :s 1))))]
        (settle)
        (let [p (first @pubs)]
          (is (= :s (:site p)))
          (is (= 1 (:payload p)))
          (is (nil? (:address p)))
          (is (identical? w (:world p)))
          (doseq [k [:basis :state :act :fork-local]]
            (is (= ::absent (get p k ::absent)) (str k " is not in the lookup")))
          (testing "the operations read the publication's fields"
            (let [i (doto (core/instantiate p) (core/activate! 2))]
              (is (= 3 (core/value (core/in-world i t) 2000 ::timeout)))
              (core/release-world! i))
            (core/resume! p 41)
            (is (= 42 (core/value t 2000 ::timeout))))))
      (testing "a value that is not a publication is refused by kind"
        (doseq [[op f] [[:resume #(core/resume! {:state (atom :pending)} 1)]
                        [:abandon #(core/abandon! {})]
                        [:instantiate #(core/instantiate {:basis w})]
                        [:dispose #(core/dispose! {})]]]
          (is (= {:type ::core/invalid :reason op :expected :publication}
                 (select-keys (error-data f) [:type :reason :expected]))
              (str op))))
      (finally (core/release-world! w)))))
