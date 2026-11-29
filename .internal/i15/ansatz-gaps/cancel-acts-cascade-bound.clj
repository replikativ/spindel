;; From formal/ using the worktree's formal/deps.edn and the campaign JVM wrapper:
;; bash ../.internal/i15/jvm.sh clojure -J-Xss16m -M -i ../.internal/i15/ansatz-gaps/cancel-acts-cascade-bound.clj
;; 0.2.683 stops at h3 in cancel-acts-cascade-bound. The goal contains
;; cancel-acts (World.mk ...) after simplification, whereas hrun mentions
;; cancel-acts (run-upd ...). See .internal/i15/formal-final.log.
(ns i15.gap.cascade (:require [spindel.v2.progress.casc]))
