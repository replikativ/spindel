(ns org.replikativ.spindel.v2.running-clause-test
  "B3/B8: a running lexical finalizer can suspend only on a declared cleanup operation."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.v2.core :as v2 :refer [spin task track await]]
            [org.replikativ.spindel.v2.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld [] (v2/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook *divergences*))}))

(defmacro ^:private checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn balanced-finally?
  "Every run's accepted finally items in `log` follow the model's stack: an
   exit needs an open region on top, a leave a running clause."
  [log]
  (let [step (fn [st tag]
               (case tag
                 :finally-enter (conj st :open)
                 (:finally-exit :finalizer-enter) (when (= :open (peek st)) (conj (pop st) :running))
                 (:finally-leave :finalizer-exit) (when (= :running (peek st)) (pop st))))
        stacks (reduce (fn [acc {[tag r] :item ok :accepted}]
                         (if (and ok (#{:finally-enter :finally-exit :finally-leave :finalizer-enter :finalizer-exit} tag))
                           ;; a run once broken stays nil
                           (assoc acc r (some-> (get acc r []) (step tag)))
                           acc))
                       {} log)]
    (not-any? nil? (vals stacks))))

(deftest a-running-clause-refuses-track-and-settled-await
  (checked
   (let [w (vworld)]
     (binding [v2/*world* w]
       (let [s (v2/signal 0)
             d (v2/deferred)
             _ (v2/deliver! d :ready)]
         (doseq [h [(spin (try :body (finally (track s))))
                    (spin (try :body (finally (await d))))]]
           (is (= :finalizer (try (v2/value h 2000 ::timeout)
                                  (catch Exception e (:spindel/invalid (ex-data e)))))))))
     (is (balanced-finally? (verify/log w)))
     (v2/release-world! w)
     (is (true? (v2/await-complete w 5000 ::timeout))))))

(deftest a-leave-without-a-running-clause-is-refused
  (checked
   (let [w (vworld)]
     (binding [v2/*world* w]
       (let [t (task (v2/leave-finalizer!) :unreached)]
         (is (= :finally-leave (try (v2/value t 2000 ::timeout)
                                    (catch clojure.lang.ExceptionInfo e (:spindel/invalid (ex-data e))))))
         (is (some #(and (= :finally-leave (first (:item %))) (false? (:accepted %))) (verify/log w))
             "a refused log entry")))
     (v2/release-world! w))))
