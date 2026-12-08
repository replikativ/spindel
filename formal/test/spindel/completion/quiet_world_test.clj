(ns spindel.completion.quiet-world-test
  (:require [clojure.test :refer [deftest is]]
            [ansatz.core :as a]
            [spindel.state :as s]
            [spindel.proof.state]
            [spindel.engine :as en]
            [spindel.proof.engine]
            [spindel.completion.quiet :as q]
            [spindel.proof.completion.quiet]
            [spindel.completion.quiet-world :as qw]
            [spindel.proof.completion.quiet-world]
            [spindel.completion.open-scopes]
            [spindel.proof.completion.open-scopes]
            [spindel.completion.savepoint-owner :as svo]
            [spindel.proof.completion.savepoint-owner]
            [spindel.inv.routers-live :as rl]
            [spindel.proof.inv.routers-live]
            [spindel.engine-test :as et]))

(def theorems '[step-cleanup-runs-exist step-cleanup-runs-exist-rest cleanup-runs-exist-empty step-quiet-world-inv quiet-world-inv-empty quiet-rows transition-quiet quiet-refused quiet-step quiet-stays
                quiet-no-open live-root quiet-root-only quiet-task-complete quiet-scope-complete qh-forks quiet-no-router-root
                step-routers-live routers-live-empty routers-live-workers-distinct routers-live-rest-set-unborn])

(deftest theorems-kernel-checked
  (doseq [t theorems]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str t)))) (str t))))

;; the Q5 trace (engine_test c1-no-roots-after-release): after the cleanup slice exits the world is
;; quiet, K, cleanup-runs-exist and I3 hold, it holds only scopes, and items of every kind are refused
(deftest quiet-world-runtime
  (let [w0 s/empty-world
        c (:next-id w0)
        w (:world (en/world-step w0 (et/create-comp-top et/root c 1 1)))
        w (:world (en/world-step w (et/observe c 1 (:next-id w))))
        w (:world (en/world-step w (et/start c (:next-id w))))
        r (:run (et/find-row w :comps c))
        w (:world (en/world-step w (et/schedule r)))
        w (:world (en/world-step w (et/release-world)))
        w (:world (en/world-step w (et/slice-exit r)))]
    (is (true? (en/world-quiet w)))
    (is (true? (q/host-roots-revoked-rest w)) "K")
    (is (true? (q/savepoints-revoked-rest w)) "K's savepoint clause")
    (is (true? (q/routers-revoked-rest w)) "K's router clause")
    (is (true? (rl/routers-live-rest w)) "routers-live")
    (is (true? (svo/savepoint-owner-alive-rest w)) "savepoint owners")
    (is (true? (qw/cleanup-runs-exist-rest w)) "every cleanup entry has its run")
    (is (true? (qw/i3 w)) "I3")
    (is (true? (spindel.completion.open-scopes/open-scopes-have-runs-rest w)) "C1c: every open non-root scope has a run (none open: no run)")
    (is (= [s/root-scope-id] (map :id (:scopes w))) "C1c: the root scope only")
    (is (every? empty? ((juxt :comps :tasks :runs :sources :edges :acts :res :cleanup :pubs :forks) w)) "only scopes")
    (doseq [it [(et/start c (:next-id w)) (et/handle-new c) (et/close-scope et/root) (et/append* 3 1 0)
                (et/create-comp-top et/root (:next-id w) 1 1) (et/schedule r) (et/release-world) (et/write 3 1)]]
      (is (= {:accepted false :world w} (into {} (en/world-step w it))) (pr-str it)))
    ;; C1c stage B: a fork marker (an owned fork still counted) keeps the world from being quiet
    (let [wm (assoc w :forks [(s/->ForkRow (:next-id w) 0 s/root-scope-id)])]
      (is (false? (en/world-quiet wm)) "a marker: not quiet")
      (is (false? (qw/qh wm)) "a marker: not qh"))))
