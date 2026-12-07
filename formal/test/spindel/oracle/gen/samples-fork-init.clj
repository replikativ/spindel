;; Host forks with `:init-state` (spec §8.1 F, sample 66): each world's own log.
;;
;; 66  root: a signal, an observed computation, a task parked on a deferred. Then
;;     (1) a host fork whose initializer throws: the child id it was given stays unused (an
;;         allocator gap), no item;
;;     (2) an ordinary allocation (a signal);
;;     (3) a host fork with an initializer (:child); the child writes the signal and delivers
;;         the deferred, so its copy of the task completes;
;;     (4) from inside one host item of the root: a task spawned, then a host fork of the root
;;         (H1, the held-gate path, :held); the held child runs its copy of the new task and
;;         completes its copy of the parked one on its own delivery.
;;     The replay checks the family's allocator alignment around the refused fork (1)-(3):
;;     every world replays with no divergence and no resync.
;;
;; 67  publication order of the `(fork)` effect and of a savepoint basis: a task forks with the
;;     effect (its child, `:effect`, built privately and published after `[:fork r c]`); the
;;     parent's copy parks on a deferred, so its run scope counts the child (C1c) until it ends.
;;     Then a task publishes at a savepoint while a sibling is still runnable (the basis is
;;     unborn: it never runs the sibling); an instance of it (`:instance`) is activated and runs
;;     the sibling's and the resumed run's copies.
;;
;; From the worktree root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -M:bench -i formal/test/spindel/oracle/gen/samples-fork-init.clj
(ns samples-fork-init
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [task spin await track]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l]
  (spit path (verify/recording-edn l))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))

;; 66
(let [acc (atom []) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1)
          c (spin (* 2 (iv/get-new (track s))))
          _ (core/observe! c (fn [_ _]))
          d (core/deferred)
          t (task (await d))
          refused (try (core/fork! w {:init-state (fn [_ _] (throw (ex-info "init failed" {})))})
                       (catch Exception e (ex-message e)))
          _ (core/signal 2)
          child (core/fork! w {:init-state (fn [s _] (assoc s :k 1))})
          _ (core/write! (core/in-world child s) 5)
          _ (core/deliver! (core/in-world child d) :child)
          held (core/host-call! w (fn []
                                    (core/with-world w (task (+ 1 2)))
                                    (core/fork! w {:init-state (fn [s _] (assoc s :k 2))})))]
      (prn :66-refused refused)
      (gs/expect! (= "init failed" refused) "66: the throwing initializer refuses the fork")
      (let [v (core/with-world child [(core/value (core/in-world child t) 2000 :timeout)
                                      (core/value (core/in-world child c) 2000 :timeout)
                                      (core/world-state child)])]
        (prn :66-child v)
        (gs/expect! (= [:child 10 {:k 1}] v) "66: the initialized child completes its copy of the task on its delivery"))
      (core/deliver! (core/in-world held d) :held)
      (let [v (core/with-world held [(core/value (core/in-world held t) 2000 :timeout)
                                     (core/world-state held)])]
        (prn :66-held v)
        (gs/expect! (= [:held {:k 2}] v) "66: the held-gate fork completes its copy on its own delivery"))
      (core/deliver! d :root)
      (let [v (core/value t 2000 :timeout)]
        (prn :66-root [v (core/world-state w)])
        (gs/expect! (= :root v) "66: the root's task completes on the root's delivery"))
      (Thread/sleep 100)
      (gs/expect! (= 2 (count (gs/entries (verify/log w) :fork-host true))) "66: the refused fork logs nothing; two forks commit")
      (gs/expect-agrees! acc "66")
      (prn (dump! (str dir "log-sample-66-root.edn") (verify/log w)))
      (prn (dump! (str dir "log-sample-66-child.edn") (verify/log child)))
      (prn (dump! (str dir "log-sample-66-held.edn") (verify/log held)))
      (prn :66-divergences @acc))))

;; 67
(let [acc (atom []) w (vworld acc) pubs (atom []) kid (promise)]
  (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
  (core/with-world w
    (let [s (core/signal 1)
          gate (core/deferred)
          t (task (let [[side child] (core/fork)]
                    (core/write! s (if (= side :child) 20 10))
                    (when (= side :parent) (deliver kid child) (await gate))
                    side))
          effect (deref kid 2000 nil)
          ve (core/value (core/in-world effect t) 2000 :timeout)
          _ (prn :67-effect ve)
          _ (gs/expect! (= :child ve) "67: the effect's child resumes with :child")
          _ (core/host-call! w (fn []
                                 (core/with-world w
                                   (task (inc (core/savepoint :s 1)))
                                   (task (core/write! s 30) :sibling))))
          p (first @pubs)
          inst (doto (core/instantiate p) (core/activate! 41))]
      (prn :67-instance (core/with-world inst (core/value (core/signal 0) 200 nil)))
      (core/deliver! gate :done)
      (let [v (core/value t 2000 :timeout)]
        (prn :67-root v)
        (gs/expect! (= :parent v) "67: the parent continues with :parent"))
      (core/abandon! p)
      (Thread/sleep 100)
      (gs/expect-item! (verify/log w) :fork "67: the fork effect commits")
      (gs/expect-item! (verify/log inst) :resource-fire "67: the instance is activated")
      (gs/expect-item! (verify/log inst) :write "67: the instance runs the sibling's copy")
      (gs/expect-agrees! acc "67")
      (prn (dump! (str dir "log-sample-67-root.edn") (verify/log w)))
      (prn (dump! (str dir "log-sample-67-effect.edn") (verify/log effect)))
      (prn (dump! (str dir "log-sample-67-instance.edn") (verify/log inst)))
      (prn :67-divergences @acc))))
