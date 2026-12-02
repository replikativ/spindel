(ns spindel.oracle.completion-evidence-test
  "T12 completion evidence (§11.4, gen/samples-completion.clj): the item carries the raw
  produced result; host = is evidence only where stated (:host-equal)."
  (:require [clojure.test :refer [deftest is]]
            [spindel.oracle :as oracle]
            [spindel.oracle.i15 :as i15]))

(defn- log [f] (oracle/read-log (str "test/spindel/oracle/" f)))
(defn- divergences [f] (:divergences (oracle/replay (log f) :logged-only? true)))

(deftest honest-completions-replay
  (is (empty? (divergences "completion-trusted.edn")) "an unequal trusted result advances")
  (is (empty? (divergences "completion-lazy.edn")) "a lazy result kept by = with :host-equal")
  (is (empty? (divergences "completion-nan.edn")) "two NaNs are never ="))

(deftest a-wrongly-kept-trusted-result-diverges
  ;; the fault-injection control: the cutoff kept [1 2] for an unequal [1 3]; the raw result
  ;; is logged without evidence, so the model's own comparison disagrees
  (is (seq (divergences "completion-trusted-fault.edn"))))

(deftest i15-uses-the-item-evidence
  (is (empty? (i15/check-log (log "completion-lazy-i15.edn") nil))))
