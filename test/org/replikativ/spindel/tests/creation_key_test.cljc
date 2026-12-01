(ns org.replikativ.spindel.tests.creation-key-test
  "§5.2 creation keys: a computation's body-created sources are keyed by
   site and per-run ordinal; a run re-entered after a breakpoint restores the
   ordinals of the creations it keeps and readopts the later ones by key."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            #?(:clj [org.replikativ.spindel.tests.port.helpers :refer [checked-fixture]])))

;; no time slice: an inline operation completes before it returns however
;; slow the host is (#363's default 5 ms slice can spill a slow turn, and a
;; synchronous read would see it pending)
(use-fixtures :each
  #?(:clj checked-fixture
     :cljs (fn [f] (let [w (core/world {:slice-ms nil})]
                     (try (binding [core/*world* w] (f)) (finally (core/release-world! w)))))))

(defn- now
  "The settled value of `h`. CLJS inline worlds without a time
   slice settle synchronously."
  [h]
  #?(:clj (core/value h 1000 ::timeout)
     :cljs (let [a (atom ::pending)]
             (core/value-async h (fn [v _err?] (reset! a v)))
             @a)))

(defn- values [hs] (mapv now hs))

(deftest a-source-created-after-a-re-entered-breakpoint-keeps-its-own-key
  ;; Body sources use site -1, so their keys are negative. Two creations before
  ;; the track give the kept prefix an ordinal above 0, which the restored
  ;; count for site -1 must continue from.
  (let [top (core/signal 0)
        mid (core/signal 0)
        c (spin (track top)
                (let [a (core/signal :a) b (core/signal :b)]
                  (track mid)
                  [a b (core/signal :x)]))
        stop (core/observe! c (fn [_ _]))]
    (try
      (let [[_ _ x] (now c)]
        (core/write! x :written)
        (core/write! mid 1)              ; re-enters at the track of mid, keeps a and b
        (is (= [:a :b :written] (values (now c)))
            "re-entry readopts the third source, not the second")
        (core/write! top 1)              ; runs again from the start, readopting all three
        (is (= [:a :b :written] (values (now c)))
            "a later full run still finds the third source by its key"))
      (finally (stop)))))
