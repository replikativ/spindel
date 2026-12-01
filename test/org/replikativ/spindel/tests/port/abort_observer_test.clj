(ns org.replikativ.spindel.tests.port.abort-observer-test
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [org.replikativ.spindel.core :as core :refer [spin task await track]]
            [org.replikativ.spindel.combinators :as comb]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.tests.port.support2 :as h]))

(use-fixtures :each h/fixture)

;; abort-invalidates-reactive-observer is dropped: it invokes the internal
;; abort-spin-chain! transition before completion publication, inspecting
;; dirty flags and completion subscriptions. The runtime has no such public operation.
