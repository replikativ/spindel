(ns spindel.oracle.generated
  "Engine/model oracle and replay determinism gate (engine-spec §11.4). From formal/:
   clojure -M:oracle '{:seed 20261129 :count 10000}'
   clojure -M:oracle '{:determinism? true :count 1000}'
   clojure -M:oracle '{:pool :cycle :count 32}'
   clojure -M:oracle '{:await-allocator? true}'
   clojure -M:oracle '{:store-query? true}'
   clojure -M:oracle '{:fork-write? true}'
   clojure -M:oracle '{:inline-replay? true}'
   `:pool` picks the program generator's fragment pool: :default
   (`program/fragments`), :cycle (`program/cycle-fragments`) or :savepoint
   (`program/savepoint-fragments`, also in the default pool), :router
   (`program/router-fragments`, also in the default pool); `:fragments`
   names fragments directly. `:families? true` runs every program over two
   root families whose world and row ids collide (`program/generate-families`):
   interleaved fragments, transfers, and cross-family operations that must be
   refused; each family's journal is replayed on its own. `:within? true`
   also interleaves the fragments of one family.
   clojure -M:oracle '{:families? true :count 32}'"
  (:require [clojure.data :as data]
            [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.pprint :as pp]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.testing.verify :as verify]
            [spindel.oracle :as oracle]
            [spindel.oracle.generated.driver :as driver]
            [spindel.oracle.generated.program :as program]
            [spindel.layer2.sys :as sys]))

(def ^:private defaults
  {:seed 20261129 :offset 0 :count 10000 :size 4 :seconds 4800
   :progress 250 :reducer-seconds 90})

(def ^:private failure-dir "test/spindel/oracle/failures")

(defn- allocator-trace
  "Carry the family's actual commit order into per-world replay. A savepoint
   allocates its frozen basis after the arm commit. An instance allocates one
   id outside a world commit. All other allocations belong to an item."
  [family trace]
  (let [worlds (into {} (map (fn [[k v]] [(:engine-id v) k])) family)]
    (reduce
     (fn [{:keys [next-id] :as state} {:keys [world index item instance-id refused-await?] post :next-id :as event}]
       (cond
         instance-id
         (if (= next-id instance-id)
           (update state :next-id inc)
           (reduced (assoc state :failure {:kind :freshness :event :instantiate
                                           :expected next-id :actual instance-id})))

         refused-await?
         (assoc-in state [:family (worlds world) :log index :allocator-before] next-id)

         (not (and (integer? post) (<= next-id post)))
         (reduced (assoc state :failure (assoc event :kind :freshness :event (first item) :before next-id)))

         :else
         (-> state
             (assoc-in [:family (worlds world) :log index :allocator-before] next-id)
             (assoc :next-id (if (and (= :arm (first item)) (= :savepoint (nth item 2)))
                               (inc post)
                               post)))))
     {:family family :next-id 3}
     trace)))

(defn- log-coverage [family]
  (frequencies (map (comp first :item) (mapcat :log (vals family)))))

;; L2-3: before each S2/S7/S9 call the engine's publication was `:pending` exactly when the model's `pub-pending`
;; holds of the publishing world at that commit (its savepoint resource armed), so the layer-2 guards of
;; `sys-resume`, `sys-abandon` and SysReach's `dispose` act exactly when the engine does
(defn- pub-op-failure [model pub-ops]
  (some (fn [{:keys [world log-length act pending? op]}]
          (let [{:keys [res init]} (model world)
                w (if (zero? log-length) init (nth (:worlds res) (dec log-length)))
                cell (sys/->Cell w true 0 0 [] false 0 [] false [] [] false false w false true)
                model? (sys/pub-pending (constantly cell) (constantly (sys/->Pub 0 act 0 w true true)) 0)]
            (when (not= pending? model?)
              {:kind :model-replay :event op :world world :commit log-length :engine-pending pending? :model-pending model?})))
        pub-ops))

(defn- replay-failure [family observations checked-step close-events pub-ops handle-events]
  (or
   (some (fn [[k {:keys [log from at]}]]
           (or (when (and from (not (nat-int? at)))
                 {:kind :tooling :event :missing-boundary :world k})
               (some (fn [[i {:keys [item accepted proj allocator-before]}]]
                       (cond
                         (and accepted (or (nil? proj) (:projection-error proj) (nil? allocator-before)))
                         {:kind :tooling :event :projection :world k :commit i :item item :projection proj}

                         (and (false? accepted) (= :await (first item)) (nil? allocator-before))
                         {:kind :tooling :event :missing-refusal-cut :world k :commit i :item item}))
                     (map-indexed vector log))))
         family)
   (let [model (binding [oracle/*legacy-absent* #{} oracle/*legacy-cut-handles* false]
                 (oracle/replay-family family :strict? true
                                       :fail-fast? true :logged-only? true :i15? true
                                       :checked-step checked-step :close-events close-events))]
     (or
      (some (fn [[k {:keys [res]}]]
              (or (when-let [d (first (:divergences res))]
                    (assoc d :kind :model-replay :event (first (:item d)) :world k))
                  (when-let [tag (first (keys (:skipped res)))]
                    {:kind :tooling :event :unmodelled-item :tag tag :world k})
                  ;; a re-synced world is not reachable by steps, so `reach-inv` would not cover it
                  ;; (a skipped item also re-syncs; it is reported above as what it is)
                  (when (pos? (:resyncs res 0))
                    {:kind :tooling :event :resync :world k :resyncs (:resyncs res)})))
            model)
      (pub-op-failure model pub-ops)
      (oracle/check-close-events close-events family model)
      (oracle/check-handle-evidence family handle-events)
      (when-let [obs (first (oracle/check-observations family model observations))]
        (assoc obs :kind :host-model :event (:field obs)))))))

(defn- reported-exception [event e]
  (or (:failure (ex-data e))
      {:kind :tooling :event event :message (ex-message e) :data (ex-data e)}))

(defn- check-family
  [{:keys [family observations trace close-events pub-ops handle-events]} checked-step]
  (let [allocation (allocator-trace family trace)]
    {:failure (or (:failure allocation)
                  (replay-failure (:family allocation) observations checked-step close-events pub-ops handle-events))
     :commits (log-coverage family)}))

(defn check-run
  "Check one recorded engine execution, including journals exported by Node.
   A run of several root families (`:families`, ids colliding across them)
   replays each family's journal on its own, strictly."
  [{:keys [failures families] :as run} checked-step]
  (if families
    (let [checked (mapv (fn [[root sub]] [root (check-family sub checked-step)]) families)]
      (assoc run
             :failure (or (some (fn [[root {:keys [failure]}]] (when failure (assoc failure :root root))) checked)
                          (first failures))
             :commits (apply merge-with + (map (comp :commits second) checked))))
    (let [{:keys [failure commits]} (check-family run checked-step)]
      (assoc run :failure (or failure (first failures)) :commits commits))))

(defn run-case
  ([p s deadline] (run-case p s deadline oracle/step-checked))
  ([p s deadline checked-step]
   (try
     (let [run (driver/run-program p s deadline)]
       (try
         (check-run run checked-step)
         (catch Exception e
           (assoc run :failure (reported-exception :replay-exception e)))))
     (catch Exception e
       {:failure (reported-exception :harness-exception e)}))))

(defn- run-logs
  "{[root world] log} of a run, one root for a single-family run."
  [run]
  (into {} (for [[root {:keys [family]}] (or (:families run) {:root run})
                 [k {:keys [log]}] family]
             [[root k] {:log log}])))

(defn- first-log-difference [a b]
  (some (fn [world]
          (let [a (get-in a [world :log])
                b (get-in b [world :log])]
            (some (fn [i]
                    (let [x (get a i) y (get b i)]
                      (when (not= x y)
                        (let [[left right] (data/diff x y)]
                          {:event :log :world world :commit i
                           :tag (first (:item (or x y))) :first left :second right}))))
                  (range (max (count a) (count b))))))
        (distinct (concat (keys a) (keys b)))))

(defn- without-handle-evidence
  "A run without its §4.4 handle evidence: commit entries' :probe fields, a
   handle-local refusal's handle, stamp and evidence, and the families'
   handle events. Their identities and stamps are taken on host threads
   too, in an order a schedule does not fix; the evidence pass checks
   them, determinism does not compare them."
  [run]
  (let [entry (fn [e] (cond-> (dissoc e :probe)
                        (= :refused-local (first (:item e))) (update :item #(subvec % 0 3))))
        part (fn [r] (cond-> (dissoc r :handle-events)
                       (:family r) (update :family (fn [fam] (into (empty fam) (map (fn [[k w]] [k (update w :log #(mapv entry %))])) fam)))))]
    (if (:families run)
      (update run :families (fn [fs] (into (empty fs) (map (fn [[k v]] [k (part v)])) fs)))
      (part run))))

(defn run-determinism-case [p schedule deadline]
  (try
    (let [a0 (driver/run-program p schedule deadline)
          b0 (driver/run-program p schedule deadline)
          ;; The controlled programs produce no host UUIDs. The verification
          ;; log already interns opaque values. All engine IDs, including
          ;; allocator and refusal snapshots, compare as recorded; the
          ;; handle evidence does not (`without-handle-evidence`).
          a (without-handle-evidence a0)
          b (without-handle-evidence b0)
          diff (when (not= a b)
                 (or (first-log-difference (run-logs a) (run-logs b))
                     (let [[left right] (data/diff a b)]
                       {:event :run :first left :second right})))]
      (assoc a0 :commits (log-coverage (run-logs a))
             :failure (or (first (:failures a))
                          (first (:failures b))
                          (when diff (assoc diff :kind :determinism)))))
    (catch Exception e
      {:failure (reported-exception :harness-exception e)})))

(defn- signature [{:keys [kind event accepted failed-flags diffs]}]
  [kind event
   (when (and accepted (not= (:engine accepted) (:model accepted))) accepted)
   (set failed-flags)
   (set (map (juxt :table :field) diffs))])

(defn- ddmin
  "Remove contiguous chunks, increasing granularity until single removals."
  [candidate parts remove-parts keep? expired?]
  (loop [current candidate n 2]
    (let [xs (parts current)
          width (count xs)]
      (if (or (zero? width) (expired?))
        current
        (let [chunks (partition-all (quot (+ width n -1) n) xs)
              next (some (fn [chunk]
                           (let [trial (remove-parts current (set chunk))]
                             (when (and (not (expired?)) (keep? trial)) trial)))
                         chunks)]
          (cond
            next (recur next (max 2 (dec n)))
            (< n width) (recur current (min width (* 2 n)))
            :else current))))))

(defn- shrink [runner p s initial seconds]
  (let [deadline (+ (System/nanoTime) (* 1000000000 seconds))
        expired? #(>= (System/nanoTime) deadline)
        target (signature (:failure initial))
        best (volatile! initial)
        keeps? (fn [[p s]]
                 (let [r (runner p s deadline)]
                   (when (= target (signature (:failure r)))
                     (vreset! best r)
                     true)))
        remove-instructions (fn [[p s] ids] [(program/without-instructions p ids) s])
        remove-choices (fn [[p s] ids]
                         [p (update s :choices (fn [xs] (into [] (keep-indexed #(when-not (ids %1) %2)) xs)))])]
    (loop [curr [p s]]
      (let [pmin (ddmin curr #(mapv :id (:instructions (first %))) remove-instructions keeps? expired?)
            smin (ddmin pmin #(range (count (:choices (second %)))) remove-choices keeps? expired?)
            [p s] smin
            simple {:inline? true :budget 64 :choices []}
            reduced (if (and (not= s simple) (not (expired?)) (keeps? [p simple])) [p simple] smin)]
        (if (or (= curr reduced) (expired?))
          {:program (first reduced) :schedule (second reduced) :run @best :timed-out? (expired?)}
          (recur reduced))))))

(defn- elapsed [start] (/ (- (System/nanoTime) start) 1e9))

(defn- persist! [determinism? seed index p schedule result seconds]
  (let [path (io/file failure-dir (str (when determinism? "determinism-") "seed-" seed "-program-" index ".edn"))
        runner (if determinism? run-determinism-case run-case)
        reduced (shrink runner p schedule result seconds)]
    (io/make-parents path)
    (with-open [w (io/writer path)]
      (binding [*out* w]
        (pp/pprint {:seed seed :index index :determinism? determinism? :original {:program p :schedule schedule
                                                                                  :failure (:failure result)}
                    :reduced reduced})))
    (str path)))

(defn- engine-paths
  "{engine-id {path count}}: the paths each comp, task or world actually took
   in one run, read from its accepted commits and close events."
  [{:keys [family close-events]}]
  (let [add (fn [m id path] (if id (update-in m [id path] (fnil inc 0)) m))
        stale? (fn [p rid]
                 (when-let [{:keys [of epoch]} (get-in p [:runs rid])]
                   (when-let [current (get-in p [:comps of :epoch])]
                     (< epoch current))))
        cancelled [:err 1]
        world-paths (fn [paths {:keys [log]}]
                      (:paths
                       (reduce
                        (fn [{:keys [paths first-read done] :as st} [prev {:keys [item accepted proj witnesses]}]]
                          (if-not accepted
                            st
                            (let [[tag x] item
                                  pre (:proj prev)
                                  of (fn [r] (or (get-in pre [:runs r :of]) (get-in proj [:runs r :of])))
                                  basis (fn [p c] (set (map first (get-in p [:comps c :basis]))))]
                              (case tag
                                :start (update st :paths add x :start)
                                :dispatch
                                (let [c x]
                                  (assoc st :paths
                                         (cond-> (add paths c :dispatch)
                                           (some #(and (= cancelled (get-in proj [:tasks % :result]))
                                                       (not= cancelled (get-in pre [:tasks % :result])))
                                                 (basis pre c))
                                           (add c :interrupted-task)
                                           (seq (get-in pre [:comps c :adoption :basis])) (add c :adoption-dispatch)
                                           (some #(and (= c (:of %)) (= :parked (:act %))) (vals (:runs pre)))
                                           (add c :parked-redispatch))))
                                :rerun (update st :paths add x (if (get-in pre [:comps x :idle]) :rerun-idle :rerun-live))
                                :track (update-in st [:first-read x] #(or % (nth item 2)))
                                :await (cond-> st
                                         (and (= :parked (get-in proj [:runs x :act])) (stale? proj x))
                                         (update :paths add (of x) :stale-await))
                                :complete
                                (let [c (of x)]
                                  (if (stale? pre x)
                                    (update st :paths add c :stale-complete)
                                    (let [now {:basis (basis proj c) :read (get first-read x)}
                                          before (get done c)]
                                      (assoc st
                                             :done (assoc done c now)
                                             :paths (cond-> paths
                                                      (and (seq (:basis before)) (seq (:basis now))
                                                           (not-any? (:basis before) (:basis now)))
                                                      (add c :vanished-key)
                                                      (and (:read before) (:read now) (not= (:read before) (:read now)))
                                                      (add c :reshaped-reads)
                                                      (let [{:keys [of epoch]} (get-in pre [:runs x])]
                                                        (and of (= epoch (get-in witnesses [of :epoch]))))
                                                      (add c :producer-witness))))))
                                :await-finalization (cond-> st
                                                      (:close-operation? (peek item)) (update :paths add (of x) :close-join))
                                :cleanup-complete (update st :paths add (of (nth item 2))
                                                          ({:forked :forked-cleanup :error :failed-cleanup
                                                            :value :cleanup-value} (nth item 5)))
                                st))))
                        {:paths paths :first-read {} :done {}}
                        (partition 2 1 (cons nil log)))))]
    (reduce (fn [paths [tag owner _ debt route]]
              (if (and (= :reserve tag) (= :foreign route))
                (add paths owner (if debt :foreign-reserved :foreign-refused))
                paths))
            (reduce world-paths {} (vals family))
            close-events)))

(def ^:private executed?
  "The evidence that a requested fragment ran its intended path."
  {:rerun #(and (:rerun-live %) (:rerun-idle %))
   :vanished-key :vanished-key
   :reshaped-reads :reshaped-reads
   :interrupted :interrupted-task
   :redispatch-chain #(<= 2 (get % :dispatch 0))
   :stale-adoption :stale-await
   :stale-result :stale-complete
   :world-close :close-join
   :cleanup #(or (:forked-cleanup %) (:cleanup-value %))
   :close-reservation #(or (:foreign-reserved %) (:foreign-refused %))})

(defn- fragment-coverage
  "Per requested fragment: its paths (each counted once per schedule) and
   whether it executed, attributed through the engine ids of its handles and
   worlds."
  [{:keys [spans]} {:keys [family ids] :as run}]
  (let [paths (engine-paths run)
        eid (merge ids (into {} (keep (fn [[k {:keys [engine-id]}]] (when (number? k) [k engine-id]))) family))]
    (reduce (fn [acc [kind start end]]
              (let [seen (apply merge-with + (keep #(some-> (eid %) paths) (range start end)))
                    ok? (when-let [f (executed? kind)] (boolean (f (or seen {}))))]
                (cond-> (update-in acc [:fragment-paths kind] #(merge-with + % (zipmap (keys seen) (repeat 1))))
                  (some? ok?) (update-in [:requested kind] (fnil inc 0))
                  ok? (update-in [:executed kind] (fnil inc 0)))))
            {:paths (frequencies (mapcat keys (vals paths)))}
            spans)))

(defn- run-coverage
  "fragment-coverage of a run; per family for a run of several, each with the
   spans of its own fragments."
  [p run]
  (if-let [families (:families run)]
    (reduce (fn [acc [root sub]]
              (merge-with (partial merge-with (fn [a b] (if (map? a) (merge-with + a b) (+ a b))))
                          acc
                          (fragment-coverage (update p :spans (fn [spans] (filterv #(= root (nth % 3 nil)) spans))) sub)))
            {} families)
    (fragment-coverage p run)))

(defn- coverage [stats p run]
  (let [{:keys [paths fragment-paths requested executed]} (run-coverage p run)]
    (-> stats
        (update :schedules inc)
        (update :outcomes #(merge-with + % (:outcomes run)))
        (update :commit-tags #(merge-with + % (:commits run)))
        ;; S2/S7/S9 calls by kind and the engine's pending state before them; [:cancel _] commits by acceptance
        ;; a run of several families keeps them per family
        (update :pub-ops #(merge-with + % (frequencies (map (juxt :op :pending?)
                                                            (or (:pub-ops run) (mapcat (comp :pub-ops val) (:families run)))))))
        (update :cancel-commits #(merge-with + % (frequencies (for [[_ {:keys [log]}] (run-logs run) e log
                                                                    :when (= :cancel (first (:item e)))]
                                                                (if (:accepted e) :accepted :refused)))))
        (update :paths #(merge-with + % paths))
        (update :fragment-paths #(merge-with (partial merge-with +) % fragment-paths))
        (update :requested-schedules #(merge-with + % requested))
        (update :executed-schedules #(merge-with + % executed))
        (update :max-fork-depth max (get-in run [:limits :fork-depth]))
        (update :max-scope-depth max (get-in run [:limits :depth]))
        (update :max-dependency-depth max
                (reduce max 0
                        (vals (reduce (fn [depth {:keys [id op args]}]
                                        (case op
                                          :track (assoc depth id 1)
                                          :derive (assoc depth id (inc (depth (first args))))
                                          depth))
                                      {} (:instructions p)))))
        (update :max-join-width max (get-in run [:limits :width]))
        (update :executor-turns + (count (:decisions run)))
        (update :executor-contended-turns + (count (filter #(< 1 (first %)) (:decisions run)))))))

(defn gate [options]
  (let [{:keys [seed offset size seconds progress reducer-seconds determinism? families?] n :count} (merge defaults options)
        generate (if families?
                   #(program/generate-families %1 %2 %3 %4 (:within? options))
                   program/generate)
        pool (or (:fragments options)
                 (case (:pool options :default)
                   :default program/fragments
                   :cycle program/cycle-fragments
                   :savepoint program/savepoint-fragments
                   :router program/router-fragments))
        start (System/nanoTime)
        deadline (+ start (* seconds 1000000000))
        summary (fn [done stats status]
                  (let [t (elapsed start)]
                    (merge stats {:status status :programs done :requested n :seed seed :offset offset :size size
                                  :seconds t :programs-per-second (/ done t)}
                           (when determinism? {:determinism? true})
                           (when families? {:families? true}))))]
    (when-not (and (integer? seed) (nat-int? offset) (every? pos-int? [n size seconds progress reducer-seconds]))
      (throw (ex-info "expected integer seed, nonnegative offset and positive count, size and budgets" options)))
    (loop [done 0
           stats {:fragments {} :commit-tags {} :paths {} :fragment-paths {} :requested-schedules {}
                  :executed-schedules {} :schedules 0 :executor-turns 0 :executor-contended-turns 0
                  :max-fork-depth 0 :max-scope-depth 0 :max-join-width 0 :max-dependency-depth 0}]
      (cond
        (= n done) (summary done stats :pass)
        (>= (System/nanoTime) deadline) (summary done stats :time-budget)
        :else
        (let [index (+ offset done)
              p (generate seed index size pool)
              ;; Schedules often reach the same model world with the same item.
              ;; Every commit still compares its own projection and acceptance.
              checked-step (memoize oracle/step-checked)
              runner (if determinism? run-determinism-case #(run-case %1 %2 %3 checked-step))
              outcome (reduce (fn [stats schedule]
                                (let [r (runner p schedule deadline)]
                                  (if-let [failure (:failure r)]
                                    (reduced {:failure failure :schedule schedule :run r :stats stats})
                                    (coverage stats p r))))
                              stats (program/schedules seed index size))]
          (if (:failure outcome)
            (let [{:keys [failure schedule run stats]} outcome
                  expired? (>= (System/nanoTime) deadline)]
              (if (and expired? (= {:kind :scheduler :event :budget} failure))
                (summary done stats :time-budget)
                (let [path (persist! determinism? seed index p schedule run reducer-seconds)]
                  (assoc (summary done stats :divergence) :index index :failure failure :fixture path))))
            (let [stats (update outcome :fragments #(merge-with + % (frequencies (:fragments p))))]
              (when (zero? (mod (inc done) progress))
                (prn (select-keys (summary (inc done) stats :running) [:status :programs :schedules :seconds :programs-per-second])))
              (recur (inc done) stats))))))))

(defn- check-delivered-duplicate-await []
  (let [w (core/world {:verify? true :slice-ms nil :budget 4096
                       :hook (verify/projecting-hook)})]
    (try
      (let [result (core/with-world w
                     (let [d (core/deferred)]
                       (core/deliver! d 7)
                       (core/value (task (core/await-all [d d])) 2000 ::timeout)))]
        (core/host-call! w (constantly nil))
        (let [log (verify/log w)
              awaits (filter #(= :await (first (:item %))) log)
              ;; The single world owns its allocator from the first commit.
              {:keys [divergences skipped resyncs skipped-ids]}
              (oracle/replay log :strict? true :logged-only? true :fail-fast? true)]
          (cond
            (not= [7 7] result) {:reason :result :actual result}
            (not (and (= 1 (count awaits))
                      (:accepted (first awaits))
                      (get-in (first awaits) [:proj :next-id])))
            {:reason :missing-await-projection :awaits (vec awaits)}
            (seq divergences) {:reason :replay :divergence (dissoc (first divergences) :diffs-all)}
            (or (seq skipped) (pos? resyncs) (pos? skipped-ids))
            {:reason :incomplete-replay :skipped skipped :resyncs resyncs :skipped-ids skipped-ids})))
      (finally
        (core/release-world! w)
        (core/await-complete w 2000 ::timeout)))))

(defn- run-check! [arg]
  (let [options (if arg (edn/read-string arg) {})
        summary (cond
                  (:traversal? options)
                  ((requiring-resolve 'spindel.oracle.traversal-test/check))

                  (:stream-credit? options)
                  ((requiring-resolve 'spindel.oracle.stream-test/check))

                  (:mailbox? options)
                  ((requiring-resolve 'spindel.oracle.mailbox-test/check))

                  (:store-query? options)
                  ((requiring-resolve 'spindel.oracle.store-query-test/check))

                  (:fork-write? options)
                  ((requiring-resolve 'spindel.oracle.fork-write/check))

                  (:inline-replay? options)
                  ((requiring-resolve 'spindel.oracle.inline-replay/check))

                  (:journals options)
                  (let [runs (edn/read-string (slurp (:journals options)))
                        failure (some (fn [[i run]]
                                        (when-let [failure (:failure (check-run run (memoize oracle/step-checked)))]
                                          (assoc failure :index i)))
                                      (map-indexed vector runs))]
                    (if failure {:status :divergence :failure failure}
                        {:status :pass :schedules (count runs)}))

                  (:replay options)
                  (let [path (:replay options)
                        {:keys [reduced determinism?]} (edn/read-string (slurp path))
                        {:keys [program schedule]} reduced
                        runner (if determinism? run-determinism-case run-case)
                        r (runner program schedule (+ (System/nanoTime) 30000000000))]
                    {:status (if (:failure r) :divergence :pass)
                     :failure (:failure r) :commits (:commits r)})
                  :else
                  (if-let [failure (check-delivered-duplicate-await)]
                    {:status :divergence :case :delivered-duplicate-await :failure failure}
                    (if (:await-allocator? options)
                      {:status :pass :case :delivered-duplicate-await}
                      (gate options))))]
    (prn summary)
    (when-not (= :pass (:status summary))
      (System/exit 1))))

(defn -main [& args]
  (doseq [arg (or (seq args) [nil])]
    (run-check! arg)))
