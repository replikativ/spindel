(ns org.replikativ.spindel.v2.incremental.swap-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.incremental :as ic]))

(deftest source-writes-carry-the-chosen-deltas
  (let [w (v2/world {:slice-ms nil})]
    (binding [v2/*world* w]
      (let [s (v2/signal [])
            last-interval (atom nil)
            root (spin (track s))
            stop (v2/observe! root (fn [i _] (reset! last-interval i)))]
        (try
          (is (= [:a] (swap! s conj :a)))
          (is (nil? (:deltas @last-interval)))
          (is (= [:a :b] (ic/swap! s conj :b)))
          (is (= [{:delta :add :path [1] :value :b}] (:deltas @last-interval)))
          (is (= [] (v2/swap-deltas! s (fn [_] [[] [:clear]]))))
          (is (= [:clear] (:deltas @last-interval)))
          (finally (stop) (v2/release-world! w)))))))
