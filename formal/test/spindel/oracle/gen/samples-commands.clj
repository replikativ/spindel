;; Command decision samples (spindel 0.2 API cut, §4.4): refused commands with their reasons in both replay
;; classes, and the stamped handle evidence.
;;
;; Worlds :root, :left = (fork! root), :right = (fork! root) after left created `sl`.
;; In :root:
;;   deliver! twice            the second refused :final (model-checked)
;;   close! twice, append!     refused :closed (model-checked: a closed stream)
;;   release-permit! at max    refused :over-release (Q9, model-checked)
;;   a pending handle bound to a signal, then deliver!   refused :kind (model-checked)
;;   deliver! queued, then release! of its handle        refused-local :released-handle
;;   write! whose handle is released just after the probe's snapshot (forced inside the item): committed, its
;;     probe stamp below the flip's
;;   deliver! on a deferred whose creation is still queued, by the gate holder: queued behind the creation
;;     (§5.0, nothing on an unbound handle runs inline), committed after it
;;   swap! whose updater throws after the probe accepted: no commit, no refusal, `[:h-abort hid s]`
;;   compare-and-set! that misses: no change, the diagnostic `[:cas-stale s v]` with its probe (§2.5)
;;   a task parks at a savepoint; a signal `late` is created after; the instance resumes the task, which
;;     writes `late` (created after the instance's cut)
;; In :right: a body writes `sl` (left's row, never inherited): refused-local :lineage.
;; In :inst (the savepoint's instance): the resumed write of `late`: refused-local :lineage, the instance's cuts
;;   being the basis's.
;; In :third = (fork! root): T21 queued before a signal creation (refused, its handle unbound for good); a
;;   sleeping task's finalizer (cancelled by T21) then writes that handle: refused-local :unbound :refused.
;; In :child = (fork! root): root resolves an alias of a queued signal's pending ref; its drainer binds the
;;   creation's handle, then pauses before binding the alias while a child task writes through the alias:
;;   the alias is pending (§5.0 rule A: its own cell is unbound, its creation not refused), so the body is
;;   refused ::invalid :unbound at the call, nothing journaled. Probe-time :unbound with :pending evidence is
;;   unreachable by design (bodies refuse at the call, gate holders append, free callers queue); :third is
;;   the one legal probe-time :unbound witness.
;;
;; Output: log-sample-commands.edn, {:spec {world {:log :kind :from :at :engine-id :proj-format}} :handle-events [...]}.
;; From the worktree root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -M:bench -i formal/test/spindel/oracle/gen/samples-commands.clj
(ns samples-commands
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task spin await]]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [clojure.pprint]))

(def path "formal/test/spindel/oracle/log-sample-commands.edn")
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- queued [w] (count (seq (rw/g w rw/W-INGRESS))))

(defn- held
  "Holds `w`'s gate while `(submit)` enqueues `n` items from other threads, then drains."
  [w n submit]
  (let [lk (rw/g w rw/W-LOCK)]
    (hs/lock! lk)
    (let [r (try (let [r (submit)] (assert (wait-until #(= n (queued w)))) r)
                 (finally (hs/unlock! lk)))]
      (#'impl/process! w)
      (mapv #(if (future? %) (deref % 2000 ::timeout) %) r))))

(defn- fork-at [log n]
  (nth (keep-indexed (fn [i e] (when (= :fork-host (first (:item e))) i)) log) n))

(let [acc (atom [])
      r (vworld acc)
      out (atom {})]
  (core/with-world r
    (let [d (core/deferred) st (core/stream) sem (core/semaphore 1) s (core/signal 0)
          d2 (core/deferred) keep2 (core/in-world r d2)
          keep-s (core/in-world r s)
          keep2-s (core/signal 0)
          left (core/fork! r)
          sl (core/signal left 0)
          right (core/fork! r)]
      (swap! out assoc
             :final [(core/deliver! d 1) (core/deliver! d 2)]
             :closed [(core/close! st) (core/close! st) (core/append! st 1)]
             :over-release (core/release-permit! sem)
             :kind (held r 2 #(let [h (deref (future (core/signal r 0)))] [(future (core/deliver! h 1))]))
             :released-handle (held r 1 #(let [f (future (core/deliver! d2 1))]
                                           (assert (wait-until (fn [] (= 1 (queued r)))))
                                           (core/release! d2)
                                           [f])))
      (let [orig @#'impl/closed?
            armed (atom true)]
        (with-redefs-fn {#'impl/closed? (fn [x]
                                          (when (and @armed (= (rw/g x rw/ID) (rw/g (impl/row-of keep-s) rw/ID)))
                                            (reset! armed false)
                                            @(future (core/release! keep-s)))
                                          (orig x))}
          #(swap! out assoc :after-snapshot (core/write! keep-s 1))))
      (let [lk (rw/g r rw/W-LOCK)]
        (hs/lock! lk)
        (try (let [h (deref (future (core/deferred r)))]
               (assert (= 1 (queued r)))
               (swap! out assoc :queued-unbound (core/deliver! h 1))
               (assert (= 2 (queued r))))
             (finally (hs/unlock! lk)))
        (#'impl/process! r))
      (swap! out assoc :lineage (core/value (core/with-world right (task (core/write! sl 1))) 2000 ::timeout))
      (swap! out assoc :abort (try (swap! keep2-s (fn [_] (throw (ex-info "updater" {})))) (catch Exception e (ex-message e))))
      (swap! out assoc :cas-stale (compare-and-set! keep2-s :wrong 1))
      (let [pubs (atom [])
            late (atom nil)
            _ (core/install-handlers! r {:sp (fn [p] (swap! pubs conj p))})
            t (task (do (core/savepoint :sp nil) (core/write! @late 1)))]
        (assert (wait-until #(seq @pubs)))
        (reset! late (core/signal r 0))
        (core/value (core/signal r 0) 200 nil)
        (let [i (core/instantiate (first @pubs))]
          (core/activate! i :go)
          (swap! out assoc :inst [i (try (core/value (core/in-world i t) 2000 ::timeout) (catch Exception e (:type (ex-data e))))])))
      (let [third (core/fork! r)
            hbox (atom nil)
            started (promise)
            _ (core/with-world third (task (try (deliver started true) (core/sleep 60000)
                                                (finally (swap! out assoc :unbound-refused (core/write! @hbox 1))))))
            _ (deref started 2000 nil)
            lk (rw/g third rw/W-LOCK)]
        (hs/lock! lk)
        (try (let [rel (future (core/release-world! third))]
               (assert (wait-until #(= 1 (queued third))))
               (reset! hbox (deref (future (core/signal third 0))))
               (assert (= 2 (queued third)))
               (swap! out assoc :third third :rel rel))
             (finally (hs/unlock! lk)))
        (#'impl/process! third)
        (assert (wait-until #(contains? @out :unbound-refused))))
      (let [child (core/fork! r)
            go (core/deferred child)
            abox (atom nil)
            done (promise)
            _ (core/with-world child (task (do (await go) (deliver done (try (core/write! @abox 1) :written
                                                                             (catch clojure.lang.ExceptionInfo e
                                                                               (:reason (ex-data e))))))))
            orig @#'impl/bind-alias!
            armed (atom true)]
        (with-redefs-fn {#'impl/bind-alias! (fn [h row gen w]
                                              (when (and @armed (identical? h @abox))
                                                (reset! armed false)
                                                @(future (core/deliver! go true))
                                                (deref done 2000 nil))
                                              (orig h row gen w))}
          #(held r 1 (fn [] (reset! abox (core/resolve-ref r (core/world-ref (deref (future (core/signal r 0))))))
                       [])))
        (swap! out assoc :child child :pending-alias (deref done 2000 ::timeout))
        (assert (= :unbound (:pending-alias @out)) (str "the body's write is refused at the call: " (:pending-alias @out)))
        (assert (not-any? #(= :refused-local (first (:item %))) (verify/log child)) "nothing journaled"))
      ;; the scenarios: each refusal with its reason, in the world it belongs to
      (let [reasons (fn [w] (frequencies (keep #(when (false? (:accepted %)) (:reason %)) (verify/log w))))]
        (gs/expect! (= {:final 1 :closed 2 :over-release 1 :kind 1 :released-handle 1} (reasons r))
                    "commands: the root's refusals (:final, :closed x2, :over-release, :kind, :released-handle)" {:reasons (reasons r)})
        (gs/expect! (= {:lineage 1} (reasons right)) "commands: :right's write of left's row is refused-local :lineage")
        (gs/expect! (= {:lineage 1} (reasons (first (:inst @out)))) "commands: the instance's write of `late` is refused-local :lineage")
        (gs/expect! (= {:unbound 1} (reasons (:third @out))) "commands: :third's write of the refused creation's handle is refused-local :unbound")
        (gs/expect-item! (verify/log (:third @out)) :create-source-top "commands: :third's creation after T21 is refused" false))
      (gs/expect! (= "updater" (:abort @out)) "commands: the swap!'s updater throws")
      (gs/expect! (some #(= :h-abort (first %)) (verify/handle-events r)) "commands: the aborted swap! leaves [:h-abort hid s]")
      (gs/expect! (false? (:cas-stale @out)) "commands: the compare-and-set! misses")
      (gs/expect-item! (verify/log r) :cas-stale "commands: the missed compare-and-set! logs [:cas-stale s v]" nil)
      (gs/expect-agrees! acc "commands")
      (core/value (core/signal 0) 200 nil)
      (Thread/sleep 100)
      (let [rl (verify/log r)
            spec {:root {:log rl :kind :root :engine-id (core/world-id r) :proj-format verify/proj-format}
                  :left {:log (verify/log left) :kind :fork-host :from :root :at (fork-at rl 0) :engine-id (core/world-id left) :proj-format verify/proj-format}
                  :right {:log (verify/log right) :kind :fork-host :from :root :at (fork-at rl 1) :engine-id (core/world-id right) :proj-format verify/proj-format}
                  :inst {:log (verify/log (first (:inst @out))) :kind :instance :from :root
                         :at (first (keep-indexed (fn [i e] (when (= [:arm :savepoint] [(first (:item e)) (nth (:item e) 2 nil)]) i)) rl))
                         :engine-id (core/world-id (first (:inst @out))) :proj-format verify/proj-format}
                  :third {:log (verify/log (:third @out)) :kind :fork-host :from :root :at (fork-at rl 2) :engine-id (core/world-id (:third @out)) :proj-format verify/proj-format}
                  :child {:log (verify/log (:child @out)) :kind :fork-host :from :root :at (fork-at rl 3) :engine-id (core/world-id (:child @out)) :proj-format verify/proj-format}}]
        (spit path (with-out-str (clojure.pprint/pprint {:spec spec :handle-events (verify/handle-events r)})))
        (prn :outcomes (dissoc @out :third :rel :child))
        (prn :divergences @acc)
        (prn :refused (for [[k {:keys [log]}] spec, e log :when (false? (:accepted e))] [k (:item e) (:reason e)]))
        (core/release-world! left) (core/release-world! right) (core/release-world! (:child @out))))))
(shutdown-agents)
(System/exit 0)
