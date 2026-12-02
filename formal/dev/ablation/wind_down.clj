;; Ablations of T21's wind-down rules and of layer 2's `pub-pending` (docs/readings.md R3.1-6, L2-3): the rule
;; is patched into the compiled model, then the oracle gate runs. From formal/, with the oracle classpath:
;;   java -Xss16m -Dspindel.check-writes=true -cp "$(clojure -Spath -A:oracle)" clojure.main \
;;        dev/ablation/wind_down.clj VARIANT '{:fragments [:wind-down] :seed 20261233 :count 96}'
;; VARIANT: none, live (closes cancel inline, kept re-read between them: equivalent), live-descent (kept read
;; while a close descends: diverges), no-done (kept = in a finally only: diverges), pending-true (every
;; publication pending: the pub-op check fails).
(require 'spindel.oracle.generated)
(ns wd-ablate (:require [spindel.engine :as en] [spindel.rule :as ru] [spindel.state :as s]))
(def variant (keyword (first *command-line-args*)))
;; (c) kept = in a finally only: a done run's run scope is closed again
(defn kept-finally-only [r] (en/run-in-finally r))
;; (b) kept read live, as if each close cancelled the tasks it owns at once (the engine's close-scope! order)
(defn raw-live [w]
  (let [ss (cons s/root-scope-id (en/wind-scopes w))
        w1 (en/wind-start w)
        w2 (reduce (fn [v x]
                     (if (and (s/scope-has v x) (or (= x s/root-scope-id) (some #{x} (en/wind-scopes v))))
                       (let [sub (en/scope-subtree-keep v x (en/kept-scopes v))]
                         (ru/run-cascade (ru/t16-close-with-subtree v sub) (ru/cancel-jobs (ru/owned-runs v sub))))
                       v))
                   w1 ss)]
    (ru/run-cascade w2 (ru/cancel-jobs (map :id (:runs w))))))
(require 'spindel.layer2.sys)
(case variant
  ;; a check that the pub-pending comparison fires: the model calls every publication pending
  :pending-true (alter-var-root (resolve 'spindel.layer2.sys/pub-pending) (constantly (fn [& _] true)))
  :no-done (alter-var-root #'en/wind-kept (constantly kept-finally-only))
  :live (alter-var-root #'en/release-world-raw (constantly raw-live))
  ;; kept read live while a close descends: every run its close cancels is done when its run scope is reached,
  ;; so every run scope is kept
  :live-descent (alter-var-root #'en/wind-kept (constantly (fn [r] true)))
  :none nil)
(println "ABLATION" variant)
(apply spindel.oracle.generated/-main (rest *command-line-args*))
