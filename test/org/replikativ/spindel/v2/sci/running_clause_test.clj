(ns org.replikativ.spindel.v2.sci.running-clause-test
  "B3/B8: a running lexical finalizer can suspend only on a declared cleanup operation."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.v2.core :as v2]
            [org.replikativ.spindel.v2.running-clause-test :refer [balanced-finally?]]
            [org.replikativ.spindel.v2.sci.support :as s :refer [checked ev]]
            [org.replikativ.spindel.v2.verify :as verify]))

(deftest a-running-clause-refuses-track-and-settled-await
  (checked
   (let [w (s/vworld)
         sig (v2/signal w 0)
         d (v2/deferred w)
         p (s/interpreter {:bindings {'sig sig 'd d}})]
     (v2/deliver! d :ready)
     (doseq [body ["(spin (try :body (finally (track sig))))"
                   "(spin (try :body (finally (await d))))"]]
       (is (= :finalizer (try (v2/value (ev w p body) 2000 ::timeout)
                              (catch Exception e (:spindel/invalid (ex-data e)))))))
     (is (balanced-finally? (verify/log w)))
     (v2/release-world! w)
     (is (true? (v2/await-complete w 5000 ::timeout))))))

(deftest sealed-wait-resumes-the-sci-finalizer
  (checked
   (let [w (s/vworld)
         child (v2/fork! w)
         ready (promise)
         op (v2/cleanup-operation w child (fn [ok _] (deliver ready ok) nil))
         p (s/interpreter {:bindings {'op op}})
         t (ev w p "(task (try :body (finally (await-finalization op))))")
         finish (deref ready 2000 nil)]
     (try
       (is (some? finish))
       (when finish (finish nil))
       (is (= :body (v2/value t 2000 ::timeout)))
       (finally (v2/release-world! child) (v2/release-world! w))))))
