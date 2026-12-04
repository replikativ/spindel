(ns org.replikativ.spindel.tests.timer-cljc-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [async deftest is]])
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.host :as host]))

(deftest cancelling-a-sleep-joins-its-task
  (let [w (core/world)
        entered (atom false)
        joined (atom false)
        t (binding [core/*world* w] (task (reset! entered true) (core/sleep 2000)))]
    (try
      (is @entered)
      (core/on-joined t #(reset! joined true))
      (core/cancel-task! t)
      (is @joined)
      (is (core/idle? w))
      (finally (core/release-world! w)))))

(deftest releasing-a-world-joins-its-timer
  (let [w (core/world)
        entered (atom false)]
    (binding [core/*world* w]
      (task (reset! entered true) (core/sleep 2000)))
    (is @entered)
    (core/release-world! w)
    (is (core/complete? w))))

#?(:cljs
   (deftest a-fired-timer-cannot-be-withdrawn
     (async done
            (let [token (volatile! nil)
                  fire (fn []
                         (is (not (host/unschedule! @token)))
                         (done))]
              (vreset! token (host/schedule! 0 fire))))))
