;; Refusal-focused log samples for the oracle (samples 43-50), from the formal reviewer's coverage
;; report of 2026-11-18 (few refused items, item kinds never driven, pins never populated).
;;
;; 43  T21 with host items queued before it (worlds :root, :hostfork = (fork! root), :effect = the
;;     `(fork)` child of a root task). Sixteen host operations are admitted while the root's gate
;;     is held, then T21 runs first (`release-world*` under the gate, as formal_review_test
;;     host-items-queued-before-release-are-refused). Refused in the root's log, one each:
;;     write, spawn-top, create-comp-top, deliver, post, release, append, close, cancel (the task's
;;     run retired at T21), unpin (T21 dropped the pins), handle-drop (T21 zeroed the handles).
;;     A queued pin and observe are revoked without an item (shut-roots!), a value-async gets
;;     ::released without an item. NOT included: a queued `(signal ..)` / host `(aseq ..)`; the
;;     engine accepts those after T21 (.internal/repro-create-source-after-release.clj).
;; 44  await cycle: computation a awaits b, b awaits a (b's await closes the cycle). Refused:
;;     await x1 (b's run; `[:await r ds mode a]`, the activation id the refused T6 would have taken);
;;     both fail with ::cycle.
;; 45  a blocked chain deeper than 64: 66 tasks, each awaiting the next, the last a deferred,
;;     then the delivery. No refusal. (66, not 100: every entry carries the projection, so the
;;     log grows quadratically; this log is written compactly, one entry per line.)
;; 46  pins and handles: pin x2 / unpin x2 / unpin at count 0 (refused unpin x1) on a computation,
;;     pin / unpin of a signal, host-unawait (value-async withdrawn before the deferred is
;;     delivered), handle-drop by `release!` (a second release! makes no item), and handle-new:
;;     a computation body's inner `(spin ..)` handle is collected (handle-drop by the Cleaner),
;;     the outer computation reruns and readopts it (`[:handle-new c]` then `[:create-comp r c ..]`).
;;     The forced collections also drop host handles no longer used (more handle-drop items).
;; 47  creations inside bodies: create-comp in a task body (owned by the run scope), create-link in a
;;     task body (an aseq and a seq/map over it), create-link in a computation body; link-demand
;;     and link-realize as the elements are read. No refusal.
;; 48  resources and the semaphore: timer, offload and external fire (resource-fire + resource-ack);
;;     an external cancelled while its operation ignores the cancel (cancel fn returns nil): its
;;     late completion is refused (refused resource-fire x1); a semaphore served to a parked
;;     acquirer by a release, a release back to the maximum, and one over the maximum (refused
;;     release x1, refused: release-permit! returns false, :over-release, Z#62).
;; 49  await-all fail-fast (Z#61): `(await-all [ok slow bad])`, bad fails while slow is pending:
;;     the awaiting task fails at once with bad's error; slow is delivered afterwards. No refusal.
;; 50  one slice holder at a time (D0, engine 47f0609): (a) a task body awaits an idle computation
;;     that needs a run (c ran while observed, was unobserved, then its signal was written: idle and
;;     invalid), so the await dispatches c again (T11, `[:dispatch c r]`) after the task's run parked, then `[:schedule r]`; (b) a task body calls
;;     observe! on one fresh computation and value-async on another of its own world: both are
;;     demanded while the task's run holds the slice, so their runs are queued and start
;;     (`[:start ..]` + `[:schedule ..]`) only after the task's `[:complete ..]`. No refusal.
;;
;; Not generated (unreachable through the public API as logs):
;;   B8 creations in a cancelled run's cleanup slice: spawn and create-comp return nil and a
;;     body create-source throws, all before any item (valid-run is nil once the run is done);
;;     track/await/take there fail through `unwinding-finalizer-refusal`, also without an item.
;;     So in-cleanup / cur-closed never see an item.
;;   stale effect tokens: every effect checks `valid-run` on the running thread; a run that moved
;;     on is not the active run, and a done run drops the effect (unwind!) without an item.
;;   [:fire e tag val] (T9): the engine never emits it (cross-world fires are resource fires).
;;   pubs / pending-act: no layer-1 item populates them (a savepoint is an `arm`, layer 2 keeps the
;;     publication); the engine projection has `:pubs {}` and `:pending-act nil`.
;;
;; Sidecar (every sample, `log-sample-N-observations.edn`): a vector of checkpoints
;;   {:step i10-task-view :log-length {world n} :obs {world obs}}; each world is read under its gate without a
;;   turn (as samples-c1c-b.clj). Per world, obs:
;;     :complete? :released? :runs :kids :token   as samples-c1c-b.clj (C1)
;;     :tasks :scopes :pending-joins             as samples-c1c-b.clj (C1c stage A; every task and
;;                                               scope met at an earlier checkpoint stays listed)
;;     :owned :normalize                         as samples-c1c-b.clj (C1c stage B)
;;     :owned-by  the id of the world whose obligation this world is (its accepted kid token's
;;                owner, `owner-world`), nil for a root world. Once the token is :done (the world
;;                completed) the owner is no longer readable: the last value read at an earlier
;;                checkpoint is carried.
;;     :holders   {owner-scope-id n}: W-OWNED, the live fork holders (not released, child not
;;                collected) per owner scope of this world; scopes with n = 0 are left out.
;;     :comps     {comp-id {:epoch :done-epoch :idle? :validity}} for every computation row present:
;;                C-EPOCH, C-DONE-EPOCH (nil = never completed), C-IDLE, and C-VALIDITY
;;                (nil, :invalid, or [[debtor-id version] ...] of an idle computation).
;;
;; Generated on fix/v2-no-nested-host-slice (47f0609: a host operation inside a slice starts no
;; nested slice). From the worktree root (one -Xmx1g JVM):
;;   clojure -J-Xmx1g -M:bench -i formal/test/spindel/oracle/gen/samples-refusals.clj
(ns samples-refusals
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [task spin await await-all track acquire!]]
            [org.replikativ.spindel.seq :as aseq]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle.gen-support :as gs]
            [org.replikativ.spindel.incremental.interval :as iv]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")
(defn dump! [path l & [compact?]]
  (spit path (verify/recording-edn l compact?))
  [path (count l) (frequencies (map (comp first :item) l))])
(defn vworld [acc] (core/world {:verify? true :hook (verify/projecting-hook (verify/checking-hook acc))}))
(defn- f [^objects row i] (aget row (int i)))
(defn- wait-until [g] (loop [n 400] (or (g) (when (pos? n) (Thread/sleep 5) (recur (dec n))))))
(defn- queued [w] (count (seq (f w rw/W-INGRESS))))
(defn- try-val [h] (try (core/value h 2000 :timeout) (catch Throwable e [:err (ex-message e)])))
(defn- refused [w] (mapv :item (remove :accepted (verify/log w))))

(defn- under-gate
  "`(g)` while holding `w`'s gate, without running a turn; queued work is
   handed off afterwards (H2)."
  [w g]
  (let [lk (f w rw/W-LOCK)]
    (hs/lock! lk)
    (try (g) (finally (hs/unlock! lk) (#'impl/handoff! w)))))

(defn- validity [v] (verify/validity-projection v))

(defn- obs
  "The world's observations. `seen` (an atom {world-id {id row}}) keeps every task and scope row
   met so far; `owners` (an atom {world-id owner-id}) the last owner read."
  [^objects w seen owners]
  (under-gate
   w
   (fn []
     (let [live (into {} (f w rw/W-REG))
           wid (f w rw/ID)
           _ (swap! seen update wid merge
                    (into {} (filter (fn [[_ row]] (#{rw/T-TASK rw/T-SCOPE} (f row rw/TYPE)))) live))
           ;; a finished world has relinquished its lineage (SF2): it views the rows it holds and
           ;; its own; a seen inherited row it no longer holds reads as removed (`removed-rows`)
           finished? (f w rw/W-FINISHED)
           own? (fn [row] (= wid (rw/epoch-world (rw/stamp row))))
           rows (into {} (keep (fn [[id row]] (when (or (not finished?) (contains? live id) (own? row))
                                                [id (#'impl/peek-row w row)])))
                      (get @seen wid))
           present? (fn [row] (contains? live (f row rw/ID)))
           _ (when-let [o (#'impl/owner-world w)] (swap! owners assoc wid (f o rw/ID)))]
       {:complete? (core/complete? w)
        :released? (boolean (f w rw/W-RELEASED))
        :runs (long (or (f w rw/W-RUNS) 0))
        :kids (when-let [k (f w rw/W-KIDS)] (hs/kids-count k))
        :token (when-let [^java.util.concurrent.atomic.AtomicReference c (f w rw/W-KID-TOKEN)]
                 (let [v (.get c)] (cond (nil? v) :none (= :done v) :done :else :installed)))
        :tasks (into (sorted-map)
                     (for [[id row] rows :when (= rw/T-TASK (f row rw/TYPE))]
                       [id {:done? (boolean (f row rw/K-DONE))
                            :retired? (nil? (f row rw/K-RUN))
                            :materialized? (some? (f row rw/K-SROW))
                            :srow-present? (boolean (when-let [s (f row rw/K-SROW)] (present? s)))
                            :complete? (boolean (f row rw/K-COMPLETE))}]))
        :scopes (into (sorted-map)
                      (for [[id row] rows :when (= rw/T-SCOPE (f row rw/TYPE))]
                        [id {:open? (boolean (f row rw/S-OPEN))
                             :present? (present? row)
                             :complete? (boolean (f row rw/S-COMPLETE))}]))
        :pending-joins (count (filter (comp hs/flag? first) (mapcat val (f w rw/W-JOIN-SUBS))))
        :owned (into (sorted-map) (map (fn [[sid [_ n]]] [sid n])) (f w rw/W-OWNED-N))
        :normalize (into (sorted-set) (keys (f w rw/W-NORMALIZE)))
        :owned-by (get @owners wid)
        :holders (into (sorted-map)
                       (keep (fn [[sid ^objects e]]
                               (let [n (count (remove #'impl/holder-dead? (aget e 0)))]
                                 (when (pos? n) [sid n]))))
                       (some-> (f w rw/W-OWNED) hs/mentries))
        :comps (into (sorted-map)
                     (for [[id row0] live :when (= rw/T-COMP (f row0 rw/TYPE))
                           :let [row (#'impl/peek-row w row0)]]
                       [id {:epoch (f row rw/C-EPOCH) :done-epoch (f row rw/C-DONE-EPOCH)
                            :idle? (boolean (f row rw/C-IDLE)) :validity (validity (f row rw/C-VALIDITY))}]))}))))

(defn- sidecar [] {:sc (atom []) :seen (atom {}) :owners (atom {})})

(defn- removed-rows
  "Observation `o` of world `n` with the task and scope rows seen at the previous checkpoint and no
   longer held read as removed. Only a finished world drops a seen row from its view: it has
   relinquished its lineage (SF2, spec §8.1 F5), so an inherited row no longer resolves, and the
   ledger reads a row the world does not hold as removed (a task done, retired and complete; a scope
   gone and complete)."
  [sc n o]
  (let [p (get (:obs (peek sc)) n)
        gone (fn [m k f] (reduce (fn [m [id e]] (if (contains? m id) m (assoc m id (f e)))) m (get p k)))]
    (cond-> o
      p (update :tasks gone :tasks #(assoc % :done? true :retired? true :srow-present? false :complete? true))
      p (update :scopes gone :scopes (fn [_] {:open? false :present? false :complete? true})))))

(defn checkpoint! [{:keys [sc seen owners]} worlds step]
  (Thread/sleep 60)
  (swap! sc conj {:step step
                  :log-length (into (sorted-map) (map (fn [[n w]] [n (count (verify/log w))])) worlds)
                  :obs (into (sorted-map) (map (fn [[n w]] [n (removed-rows @sc n (obs w seen owners))])) worlds)}))

(defn finish! [n worlds {:keys [sc]} acc & [compact?]]
  (gs/expect-agrees! acc (str n))
  (doseq [[nm w] worlds]
    (prn (dump! (str dir "log-sample-" n "-" (name nm) ".edn") (verify/log w) compact?))
    (prn :sample n nm :refused (refused w)))
  (spit (str dir "log-sample-" n "-observations.edn") (with-out-str (clojure.pprint/pprint @sc)))
  (prn :sample n :divergences @acc))

;; 43
(let [acc (atom []) sc (sidecar) w (vworld acc) kid (promise)]
  (core/with-world w
    (let [s (core/signal 1) d (core/deferred) m (core/mailbox) sem (core/semaphore 1)
          st (core/stream) h2 (core/signal 5) c (spin 7)
          t (task (await (core/deferred)))
          hostfork (core/fork! w)
          ft (task (let [[side child] (core/fork)]
                     (if (= side :child)
                       (await (core/deferred))
                       (do (deliver kid child) (await (core/deferred))))))
          effect (deref kid 2000 nil)
          ws {:root w :hostfork hostfork :effect effect}
          _ (core/pin! s)
          _ (checkpoint! sc ws :before)
          lk (f w rw/W-LOCK)
          n (atom 0)
          q! (fn [g] (let [fu (future (core/with-world w (try (g) nil (catch Throwable e (ex-message e)))))]
                       (swap! n inc)
                       (when-not (wait-until #(= @n (queued w))) (prn :43-not-queued @n))
                       fu))]
      (hs/lock! lk)
      (let [ops [(q! #(core/write! s 2))
                 (q! #(task :never))
                 (q! #(spin 9))
                 (q! #(core/deliver! d 1))
                 (q! #(core/post! m 1))
                 (q! #(core/release-permit! sem))
                 (q! #(core/append! st 1))
                 (q! #(core/close! st))
                 (q! #(core/cancel-task! t))
                 (q! #(core/unpin! s))
                 (q! #(core/release! h2))
                 (q! #(core/pin! c))
                 (q! #(core/observe! c (fn [_ _])))
                 (q! #(core/value-async c (fn [_ _])))]]
        (core/release-world! w)                  ; T21 first
        (hs/unlock! lk)
        (#'impl/process! w)
        (prn :43-ops (mapv #(deref % 2000 :timeout) ops)))
      (let [done (mapv #(core/await-complete % 2000 :timeout) [effect hostfork w])]
        (prn :43-complete done)
        (gs/expect! (= [true true true] done) "43: every world completes"))
      (checkpoint! sc ws :released)
      (let [v (try-val ft)]
        (prn :43 v)
        (gs/expect! (= [:err "world released"] v) "43: the forking task ends with the release"))
      (gs/expect! (= #{:write :spawn-top :create-comp-top :deliver :post :release :append :close :cancel :unpin :handle-drop}
                     (set (map first (refused w))))
                  "43: each queued host operation is refused after T21" {:refused (refused w)})
      (finish! 43 ws sc acc))))

;; 44
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [cell (clojure.core/atom nil)
          a (spin (await (clojure.core/deref cell)))
          b (spin (inc (await a)))
          _ (reset! cell b)
          ws {:w w}]
      (checkpoint! sc ws :created)
      (let [va (try-val a) vb (try-val b)]
        (prn :44 va vb)
        (gs/expect! (= [[:err "dependency cycle"] [:err "dependency cycle"]] [va vb]) "44: both fail with the cycle"))
      (checkpoint! sc ws :failed)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (= [:await] (map first (refused w))) "44: one refused await closes the cycle" {:refused (refused w)})
      (finish! 44 ws sc acc))))

;; 45
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [gate (core/deferred)
          ts (loop [i 0 prev gate acc []]
               (if (= i 66) acc
                   (let [t (let [p prev] (task (await p)))] (recur (inc i) t (conj acc t)))))
          top (peek ts)
          ws {:w w}]
      (let [blocked (wait-until #(core/host-call! w (fn [] (#'impl/blocked? w (#'impl/row-of top) 0))))]
        (prn :45-blocked blocked)
        (gs/expect! blocked "45: the chain of 66 is blocked"))
      (checkpoint! sc ws :blocked)
      (core/deliver! gate :go)
      (let [v (try-val top)]
        (prn :45 v)
        (gs/expect! (= :go v) "45: the delivery reaches the top of the chain"))
      (checkpoint! sc ws :delivered)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (= 66 (count (gs/entries (verify/log w) :spawn-top true))) "45: 66 tasks")
      (gs/expect! (empty? (refused w)) "45: no refusal" {:refused (refused w)})
      (finish! 45 ws sc acc true))))

;; 46
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1)
          c (spin (* 2 (iv/get-new (track s))))
          d (core/deferred)
          got (promise)
          ws {:w w}]
      (core/pin! c) (core/pin! c)
      (checkpoint! sc ws :pinned)
      (core/unpin! c) (core/unpin! c) (core/unpin! c)            ; the third at count 0: refused
      (core/pin! s)
      (let [un (core/value-async d (fn [v e] (deliver got [v e])))]
        (un)                                              ; host-unawait before the delivery
        (core/deliver! d 5))
      (let [h (core/signal 9)] (core/release! h) (core/release! h))
      (checkpoint! sc ws :dropped)
      (core/unpin! s)
      (let [g (deref got 100 :none) vc (try-val c)]
        (prn :46-unawaited g :c vc)
        (gs/expect! (= [:none 2] [g vc]) "46: the withdrawn await is not delivered"))
      ;; handle-new: p's inner computation keeps its row (p's basis) but its body handle is collected
      (let [x (core/signal 1)
            p (spin (let [n (iv/get-new (track x))
                          inner (spin 10)]
                      (+ n (await inner))))
            stop (core/observe! p (fn [_ _]))]
        (try-val p)
        (let [inner (nth (:item (last (filter #(= :create-comp (first (:item %))) (verify/log w)))) 2)]
          (let [dropped (loop [i 0]
                          (verify/gc-settle! w)
                          (cond (some #(= [:handle-drop inner] (:item %)) (verify/log w)) true
                                (> i 20) false
                                :else (recur (inc i))))]
            (prn :46-inner-dropped inner dropped)
            (gs/expect! dropped "46: the inner computation's body handle is collected")))
        (checkpoint! sc ws :inner-dropped)
        (core/write! x 2)
        (let [v (try-val p)]
          (prn :46-p v)
          (gs/expect! (= 12 v) "46: p reruns on the write"))
        (checkpoint! sc ws :readopted)
        (stop))
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (= [[:unpin 4]] (map #(take 2 %) (refused w))) "46: one unpin at count 0 is refused" {:refused (refused w)})
      (gs/expect-item! (verify/log w) :host-unawait "46: the host await is withdrawn")
      (gs/expect-item! (verify/log w) :handle-new "46: p's rerun readopts the inner computation")
      (finish! 46 ws sc acc))))

;; 47
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [t (task (let [c (spin 41)
                        xs (core/aseq [n 0] (when (< n 2) [n (inc n)]))
                        ys (aseq/map inc xs)
                        [y0 nx] (await ys)
                        [y1 _] (await nx)]
                    [(await c) y0 y1]))
          q (spin (let [zs (core/aseq [n 5] (when (< n 6) [n (inc n)]))]
                    (first (await zs))))
          ws {:w w}]
      (let [vt (try-val t) vq (try-val q)]
        (prn :47 vt vq)
        (gs/expect! (= [[41 1 2] 5] [vt vq]) "47: the bodies read their creations"))
      (checkpoint! sc ws :read)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (doseq [k [:create-comp :create-link :link-demand :link-realize]]
        (gs/expect-item! (verify/log w) k (str "47: " (name k) " from a body")))
      (gs/expect! (empty? (refused w)) "47: no refusal" {:refused (refused w)})
      (finish! 47 ws sc acc))))

;; 48
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [sem (core/semaphore 1)
          cp (promise)
          t (task [(core/sleep 20)
                   (core/offload (fn [] :off))
                   (core/external (fn [complete!] (deliver cp complete!) nil))])
          _ (future ((deref cp 2000 nil) :ext))
          _ (let [v (try-val t)] (prn :48-resources v) (gs/expect! (= [nil :off :ext] v) "48: timer, offload and external fire"))
          late (promise)
          u (task (core/external (fn [complete!] (deliver late complete!) (fn [] nil))))
          ws {:w w}
          _ (deref late 2000 nil)
          _ (checkpoint! sc ws :external-armed)
          _ (core/cancel-task! u)
          _ (checkpoint! sc ws :cancelling)
          _ ((deref late 2000 nil) :too-late)            ; refused fire, then the ack
          _ (let [v (try-val u)] (prn :48-cancelled v) (gs/expect! (= [:err "cancelled"] v) "48: the external's run is cancelled"))
          t1 (task (acquire! sem) :t1)
          _ (try-val t1)
          t2 (task (acquire! sem) :t2)
          _ (wait-until #(= 2 (count (filter (fn [e] (= :take (first (:item e)))) (verify/log w)))))
          _ (checkpoint! sc ws :acquirer-parked)
          _ (core/release-permit! sem)                         ; served to t2
          _ (let [v (try-val t2)] (prn :48-t2 v) (gs/expect! (= :t2 v) "48: the release serves the parked acquirer"))
          _ (core/release-permit! sem)                         ; back to the maximum
          over (core/release-permit! sem)]                    ; a command: false when refused (§4.4)
      (prn :48-over over :permits (core/permits sem))
      (gs/expect! (false? over) "48: the release at the maximum is refused (:over-release)")
      (gs/expect! (= 1 (core/permits sem)) "48: the semaphore stays at its maximum")
      (checkpoint! sc ws :over-released)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (= #{:resource-fire :release} (set (map first (refused w)))) "48: the late fire and the over-release are refused" {:refused (refused w)})
      (finish! 48 ws sc acc))))

;; 49
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [gate (core/deferred) slow (core/deferred)
          bad (task (await gate) (throw (ex-info "boom" {})))
          ok (task :ok)
          t (task (await-all [ok slow bad]))
          ws {:w w}]
      (wait-until #(some (fn [e] (= :all (nth (:item e) 3 nil))) (verify/log w)))
      (checkpoint! sc ws :awaiting)
      (core/deliver! gate :go)
      (let [v (try-val t)]
        (prn :49 v)
        (gs/expect! (= [:err "boom"] v) "49: the all fails fast with bad's error"))
      (checkpoint! sc ws :failed-fast)
      (core/deliver! slow :late)
      (checkpoint! sc ws :slow-delivered)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect! (empty? (refused w)) "49: no refusal" {:refused (refused w)})
      (finish! 49 ws sc acc))))

;; 50
(let [acc (atom []) sc (sidecar) w (vworld acc)]
  (core/with-world w
    (let [s (core/signal 1)
          c (spin (* 2 (iv/get-new (track s))))
          stop (core/observe! c (fn [_ _]))
          _ (try-val c)
          _ (stop)                                        ; c idle
          _ (core/write! s 2)                               ; ... and invalid: it needs a run
          ws {:w w}
          _ (checkpoint! sc ws :idle-invalid)
          t (task (inc (await c)))
          _ (let [v (try-val t)] (prn :50a v) (gs/expect! (= 5 v) "50: the await reruns the idle, invalid computation"))
          _ (checkpoint! sc ws :awaited)
          seen-o (promise) seen-v (promise)
          d1 (spin 10) d2 (spin 20)
          u (task (let [stop (core/observe! d1 (fn [v _] (deliver seen-o v)))
                        un (core/value-async d2 (fn [v _] (deliver seen-v v)))]
                    [stop un]))
          [stop-o _] (try-val u)]
      (let [vs [(deref seen-o 2000 :timeout) (deref seen-v 2000 :timeout)]]
        (prn :50b (first vs) (second vs))
        (gs/expect! (= [10 20] vs) "50: both computations demanded from the body run"))
      (checkpoint! sc ws :observed-from-body)
      (stop-o)
      (core/release-world! w)
      (core/await-complete w 2000 :timeout)
      (checkpoint! sc ws :released)
      (gs/expect-item! (verify/log w) :dispatch "50: the await dispatches the idle computation")
      (gs/expect! (empty? (refused w)) "50: no refusal" {:refused (refused w)})
      (finish! 50 ws sc acc))))

(shutdown-agents)
