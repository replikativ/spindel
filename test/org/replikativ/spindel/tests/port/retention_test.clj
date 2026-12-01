(ns org.replikativ.spindel.tests.port.retention-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.combinators :as comb :refer [parallel]]
            [org.replikativ.spindel.tests.port.support :refer
             [checking vworld with-world outcome check-result observed-value wait-until required-api]]))

(use-fixtures :each checking)

;; All old tests in this namespace inspect engine implementation details.
;; See .internal/port-report.md for the per-test disposition.
