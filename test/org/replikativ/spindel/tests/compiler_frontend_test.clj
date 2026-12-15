(ns org.replikativ.spindel.tests.compiler-frontend-test
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.compiler.control :as control]
            [org.replikativ.spindel.compiler.frontend :as front]
            [org.replikativ.spindel.core :as sp]))

(sp/defeffect sensor [[x] _] [:value x])
(defmacro forbidden [& _] (throw (AssertionError. "Expanded opaque macro")))
(defmacro probe [& _] (throw (AssertionError. "Expanded effect")))
(sp/register-effect! `probe (fn [[x] _] [:value x]))

(defn- inspect [form]
  (front/resolve-form (the-ns 'org.replikativ.spindel.tests.compiler-frontend-test) '[x] form))

(deftest lexical-resolution
  (is (= [:effect `sensor [[:ref 'x]]] (inspect '(sensor x))))
  (is (= [:effect `probe [[:ref 'x]]] (inspect '(probe x))))
  (is (= :opaque-macro (first (inspect '(forbidden (sensor x))))))
  (is (= :task (first (inspect '(sp/task (sensor x))))))
  (is (= [:let [[0 'sensor [:ref 'x]]]
          [:do nil [[:call [nil 'sensor [:ref 0]] [[:ref 'x]]]]]]
         (inspect '(let [sensor x] (sensor x)))))
  (is (= [:quote '(sensor x)] (inspect '(quote (sensor x))))))

(deftest ordinary-task-structure
  (let [normalize (control/normalizer
                   (fn [id] (throw (ex-info "Unexpected input" {:id id})))
                   (fn [op data args operand]
                     (case op
                       :effect [:effect data (mapv operand args)]
                       :call [:call (first data) (mapv operand args)])))
        body (normalize {'x [:arg 0]} (inspect '(let [a (sensor (inc x))]
                                                  (if x (sensor a) a))))
        program {:params '[x] :body body}]
    (is (= [:block [[:bind 0 [:call 'clojure.core/inc [[:arg 0]]]]
                    [:bind 1 [:effect `sensor [[:use 0]]]]
                    [:bind 3 [:branch [:arg 0]
                              [:block [[:bind 2 [:effect `sensor [[:use 1]]]]] [:return [:use 2]]]
                              [:block [] [:return [:use 1]]]]]]
            [:return [:use 3]]] body))
    (is (= 4 (:next-id (control/verify! program last nil))))
    (is (= :unbound
           (try (control/verify! (assoc-in program [:body 2 1] [:use 2]) last nil)
                (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))))

(defmacro inspect-when [] (list 'quote (inspect '(when true 1))))
(defmacro same-form [] &form)
(defmacro locals-here [] (contains? &env 'x))

(deftest inspection-scope
  (let [when identity]
    (is (= :if (first (inspect-when)))))
  (let [expand #(front/resolve-form (the-ns 'org.replikativ.spindel.tests.compiler-frontend-test)
                                    '[x] % {:inspect-macro? (constantly true)})]
    (is (= [:literal true] (last (expand '(locals-here)))))
    (is (= :opaque-macro (first (last (expand '(same-form)))))))
  (is (= [:effect 'org.replikativ.spindel.impl.engine/append!]
         (subvec (inspect '(sp/append! x 1)) 0 2)))
  (doseq [source ['(try nil (catch Exception sensor (sensor 3)))
                  '(. x (sensor 1))]]
    (is (not-any? #(and (vector? %) (= :effect (first %)))
                  (tree-seq coll? seq (inspect source))))))

(defmacro fresh-cycle [] (list 'fresh-cycle))

(deftest non-evaluating-inspection
  (let [calls (atom 0)
        delayed (lazy-seq (swap! calls inc) [1 2])]
    (inspect (list 'when false (list 'quote delayed)))
    (is (zero? @calls)))
  (let [program (front/resolve-form (the-ns 'org.replikativ.spindel.tests.compiler-frontend-test)
                                     [] '(fresh-cycle) {:inspect-macro? (constantly true)})]
    (is (= :opaque-macro (first (nth (iterate last program) 64)))))
  (doseq [name '[catch finally]]
    (let [program (inspect (list 'let [name 'identity] (list name '(sensor 1))))]
      (is (= [:call [nil name [:ref 0]] [[:effect `sensor [[:literal 1]]]]]
             (get-in program [2 2 0]))))))
