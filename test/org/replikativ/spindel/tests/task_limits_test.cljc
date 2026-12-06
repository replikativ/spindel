(ns org.replikativ.spindel.tests.task-limits-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [task task-with]]
            [org.replikativ.spindel.impl.host :as host]
            [org.replikativ.spindel.impl.rows :as rw]))

(defn- admission-state [w]
  (let [next (rw/g w rw/W-NEXT)
        log (rw/g w rw/W-LOG)
        r (#'engine/processing-run*)]
    [#?(:clj (.get ^java.util.concurrent.atomic.AtomicLong next) :cljs (aget next 0))
     (count (host/mvals (rw/g w rw/W-REG)))
     #?(:clj (.size ^java.util.ArrayList log) :cljs (.-length log))
     (when r [(rw/g r rw/R-EIDX) (rw/g r rw/R-CURSOR)])]))

(def ^:private rejected-options
  [[{:limits {:work-units 0}} {:reason :limits-unavailable}]
   [{:fork-local? true :limits {:retained-units 9007199254740991 :timeout-ms 0}} {:reason :limits-unavailable}]
   [{:limits {}} {:reason :invalid-limits}]
   [{:limits []} {:reason :invalid-limits}]
   [{:limits false} {:reason :invalid-limits}]
   [{:limits {:timeout-ms nil}} {:reason :invalid-limits}]
   [{:limits {:timeout-ms 0.5}} {:reason :invalid-limits}]
   [{:limits {:work-units -1}} {:reason :invalid-limits}]
   [{:limits {:retained-units 9007199254740992}} {:reason :invalid-limits}]
   [{:fork-local? true :limits {:unknown 1}} {:reason :invalid-limits}]
   [{:unknown 1 :limits {:work-units 0}} {:reason :unknown-option :key :unknown}]
   ;; Q2: the old spelling is an unknown option, not a silent no-op
   [{:fork-local true} {:reason :unknown-option :key :fork-local}]])

(defn- check-refusals [w]
  (doseq [[opts refusal] rejected-options]
    (let [before (admission-state w)
          started (atom false)
          actual (try (task-with opts (reset! started true))
                      (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e (ex-data e)))]
      (is (= (merge {:spindel/invalid :task-with} refusal) actual) (pr-str opts))
      (is (= before (admission-state w)) (pr-str opts))
      (is (false? @started) (pr-str opts)))))

(deftest limits-reservation-precedes-task-admission
  (let [w (core/world {:verify? true :slice-ms 0})]
    (core/with-world w
      (check-refusals w)
      (let [checks (task
                    (check-refusals w)
                    (let [base (task-with {} :omitted)
                          child (task-with {:fork-local? true :limits nil} :nil)]
                      [(core/fork-local? base) (core/fork-local? child)]))
            omitted (task-with {} :omitted)
            nil-limit (task-with {:limits nil} :nil)
            values (atom [])]
        (doseq [h [checks omitted nil-limit]]
          (core/value-async h (fn [v failed?] (swap! values conj [v failed?]))))
        (is (= [[[false true] false] [:omitted false] [:nil false]] @values))))
    (core/release-world! w)))
