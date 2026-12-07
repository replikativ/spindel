;; From the repository root:
;; clojure -Sdeps '{:paths ["src" "test"]}' -M formal/test/spindel/oracle/gen/idle-cycle.clj
(ns idle-cycle
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as s :refer [spin await track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.testing.verify :as v]
            [spindel.oracle.gen-support :as gs]))
(defn capture [dest]
  (let [w (s/world {:verify? true :slice-ms nil :hook (v/projecting-hook)})]
    (try
      (s/with-world w
        (let [toggle (s/signal false)
              cached (atom nil)
              a (spin (if (iv/get-new (track toggle)) (await @cached) 17))
              b (spin (await a))
              _ (reset! cached b)
              a-first (promise) a-rerun (promise) b-first (promise)
              stop-a (s/observe! a (fn [v e] (deliver (if (realized? a-first) a-rerun a-first) [v e])))]
          (try
            (assert (= [17 false] (deref a-first 5000 ::timeout)))
            (let [stop-b (s/observe! b #(deliver b-first [%1 %2]))]
              (try (assert (= [17 false] (deref b-first 5000 ::timeout)))
                   (finally (stop-b))))
            (s/host-call! w (constantly nil))
            (s/write! toggle true)
            (let [[err error?] (deref a-rerun 5000 [nil false])]
              (assert error?)
              (assert (= [4 5] (:rows (ex-data err)))))
            (s/host-call! w (constantly nil))
            (let [entries (v/log w)]
              (gs/expect-item! entries #(and (= :complete (first %)) (= 2 (nth % 2 nil))) "idle-cycle: a's rerun completes with the cycle error")
              (spit dest (v/recording-edn entries true)))
            (finally (stop-a)))))
      (finally (s/release-world! w) (assert (= true (s/await-complete w 5000 ::timeout)))))))
(capture "formal/test/spindel/oracle/idle-cycle.edn")
(shutdown-agents)
