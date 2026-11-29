(ns org.replikativ.spindel.v2.task-limits-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.v2.core :as v2 :refer [task task-with]]
            [org.replikativ.spindel.v2.host :as host]
            [org.replikativ.spindel.v2.rows :as rw]))

(defn- admission-state [w]
  (let [next (rw/g w rw/W-NEXT)
        log (rw/g w rw/W-LOG)
        r (v2/active-run)]
    [#?(:clj (.get ^java.util.concurrent.atomic.AtomicLong next) :cljs (aget next 0))
     (count (host/mvals (rw/g w rw/W-REG)))
     #?(:clj (.size ^java.util.ArrayList log) :cljs (.-length log))
     (when r [(rw/g r rw/R-EIDX) (rw/g r rw/R-CURSOR)])]))

(def ^:private rejected-options
  [[{:limits {:work-units 0}} :limits-unavailable]
   [{:fork-local true :limits {:retained-units 9007199254740991 :timeout-ms 0}} :limits-unavailable]
   [{:limits {}} :invalid-limits]
   [{:limits []} :invalid-limits]
   [{:limits false} :invalid-limits]
   [{:limits {:timeout-ms nil}} :invalid-limits]
   [{:limits {:timeout-ms 0.5}} :invalid-limits]
   [{:limits {:work-units -1}} :invalid-limits]
   [{:limits {:retained-units 9007199254740992}} :invalid-limits]
   [{:fork-local true :limits {:unknown 1}} :invalid-limits]
   [{:unknown 1 :limits {:work-units 0}} nil]])

(defn- check-refusals [w]
  (doseq [[opts reason] rejected-options]
    (let [before (admission-state w)
          started (atom false)
          actual (try (task-with opts (reset! started true))
                      (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e (ex-data e)))]
      (is (= (cond-> {:spindel/invalid :task-with} reason (assoc :reason reason)) actual) (pr-str opts))
      (is (= before (admission-state w)) (pr-str opts))
      (is (false? @started) (pr-str opts)))))

(deftest limits-reservation-precedes-task-admission
  (let [w (v2/world {:verify? true :slice-ms 0})]
    (binding [v2/*world* w]
      (check-refusals w)
      (let [checks (task
                    (check-refusals w)
                    (let [base (task-with {} :omitted)
                          child (task-with {:fork-local true :limits nil} :nil)]
                      [(v2/fork-local? base) (v2/fork-local? child)]))
            omitted (task-with {} :omitted)
            nil-limit (task-with {:limits nil} :nil)
            values (atom [])]
        (doseq [h [checks omitted nil-limit]]
          (v2/value-async h (fn [v failed?] (swap! values conj [v failed?]))))
        (is (= [[[false true] false] [:omitted false] [:nil false]] @values))))
    (v2/release-world! w)))
