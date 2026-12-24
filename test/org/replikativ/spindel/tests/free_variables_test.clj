(ns org.replikativ.spindel.tests.free-variables-test
  "The enclosing locals a body macro records (impl.cps `free-variables`).
   Tests call `free-variables` directly: `free-variables-or-all` would hide an
   analyzer failure by returning every enclosing local."
  (:require [clojure.test :refer [deftest is]]
            [org.replikativ.spindel.impl.cps :as ms]))

(defmacro ^:private frees
  "The enclosing locals `body` references, as a set of symbols."
  [& body]
  `'~(ms/free-variables &env (cons 'do body)))

(deftest only-referenced-locals-are-captured
  (let [x 1 y 2 unused 3]
    (is (= '#{x y} (frees (let [z 1] (+ x z)) (fn [] y))))
    (is (= #{} (frees (+ 1 2))))))

(deftest a-local-that-shadows-a-var-is-captured
  (let [name "n" count 2]
    (is (= '#{name count} (frees [name count])))))

(deftest a-local-in-call-position-is-captured
  (let [f inc x 1]
    (is (= '#{f x} (frees (f x))))))

(deftest a-binding-inside-the-body-shadows-an-enclosing-local
  (let [x 1 y 2]
    (is (= '#{y} (frees (let [x y] x))))
    (is (= '#{x} (frees (let [x (inc x)] x))))))
