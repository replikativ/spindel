(ns spindel.v2.oracle.generated
  "Engine/model oracle and D1 repeatability gate. From formal/:
   clojure -M:oracle '{:seed 20261129 :count 10000}'
   clojure -M:oracle '{:determinism? true :count 1000}'"
  (:require [clojure.data :as data]
            [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.pprint :as pp]
            [spindel.v2.oracle :as oracle]
            [spindel.v2.oracle.generated.driver :as driver]
            [spindel.v2.oracle.generated.program :as program]))

(def ^:private defaults
  {:seed 20261129 :offset 0 :count 10000 :size 4 :seconds 4800
   :progress 250 :reducer-seconds 90})

(def ^:private failure-dir "test/spindel/v2/oracle/failures")

(defn- allocator-trace
  "Carry the family's actual commit order into per-world replay. A savepoint
   allocates its frozen basis after the arm commit. An instance allocates one
   id outside a world commit. All other allocations belong to an item."
  [family trace]
  (let [worlds (into {} (map (fn [[k v]] [(:engine-id v) k])) family)]
    (reduce
     (fn [{:keys [next-id] :as state} {:keys [world index item instance-id] post :next-id :as event}]
       (cond
         instance-id
         (if (= next-id instance-id)
           (update state :next-id inc)
           (reduced (assoc state :failure {:kind :freshness :event :instantiate
                                           :expected next-id :actual instance-id})))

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

(defn- replay-failure [family observations checked-step close-events]
  (or
   (some (fn [[k {:keys [log from at]}]]
           (or (when (and from (not (nat-int? at)))
                 {:kind :tooling :event :missing-boundary :world k})
               (some (fn [[i {:keys [item accepted proj allocator-before]}]]
                       (when (and accepted (or (nil? proj) (:projection-error proj) (nil? allocator-before)))
                         {:kind :tooling :event :projection :world k :commit i :item item :projection proj}))
                     (map-indexed vector log))))
         family)
   (let [model (oracle/replay-family family :fail-fast? true :logged-only? true :checked-step checked-step :close-events close-events)]
     (or
      (some (fn [[k {:keys [res]}]]
              (or (when-let [d (first (:divergences res))]
                    (assoc d :kind :model-replay :event (first (:item d)) :world k))
                  (when-let [tag (first (keys (:skipped res)))]
                    {:kind :tooling :event :unmodelled-item :tag tag :world k})))
            model)
      (when-let [obs (first (oracle/check-observations family model observations))]
        (assoc obs :kind :host-model :event (:field obs)))))))

(defn- reported-exception [event e]
  (or (:failure (ex-data e))
      {:kind :tooling :event event :message (ex-message e) :data (ex-data e)}))

(defn run-case
  ([p s deadline] (run-case p s deadline oracle/step-checked))
  ([p s deadline checked-step]
   (try
     (let [{:keys [family observations failures trace close-events] :as run} (driver/run-program p s deadline)]
       (assoc run :failure (try
                             (let [allocation (allocator-trace family trace)]
                               (or (:failure allocation)
                                   (oracle/check-close-events close-events (set (map :engine-id (vals family))))
                                   (replay-failure (:family allocation) observations checked-step close-events)
                                   (first failures)))
                             (catch Exception e (reported-exception :replay-exception e)))
              :commits (log-coverage family)))
     (catch Exception e
       {:failure (reported-exception :harness-exception e)}))))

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

(defn run-determinism-case [p schedule deadline]
  (try
    (let [a (driver/run-program p schedule deadline)
          b (driver/run-program p schedule deadline)
          ;; The controlled programs produce no host UUIDs. The verification
          ;; log already interns opaque values. All engine IDs, including
          ;; allocator and refusal snapshots, compare as recorded.
          diff (when (not= a b)
                 (or (first-log-difference (:family a) (:family b))
                     (let [[left right] (data/diff a b)]
                       {:event :run :first left :second right})))]
      (assoc a :commits (log-coverage (:family a))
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
  (let [path (io/file failure-dir (str (when determinism? "d1-") "seed-" seed "-program-" index ".edn"))
        runner (if determinism? run-determinism-case run-case)
        reduced (shrink runner p schedule result seconds)]
    (io/make-parents path)
    (with-open [w (io/writer path)]
      (binding [*out* w]
        (pp/pprint {:seed seed :index index :determinism? determinism? :original {:program p :schedule schedule
                                                                                  :failure (:failure result)}
                    :reduced reduced})))
    (str path)))

(defn- coverage [stats p run]
  (-> stats
      (update :schedules inc)
      (update :commit-tags #(merge-with + % (:commits run)))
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
      (update :executor-contended-turns + (count (filter #(< 1 (first %)) (:decisions run))))))

(defn gate [options]
  (let [{:keys [seed offset size seconds progress reducer-seconds determinism?] n :count} (merge defaults options)
        start (System/nanoTime)
        deadline (+ start (* seconds 1000000000))
        summary (fn [done stats status]
                  (let [t (elapsed start)]
                    (merge stats {:status status :programs done :requested n :seed seed :offset offset :size size
                                  :seconds t :programs-per-second (/ done t)}
                           (when determinism? {:determinism? true}))))]
    (when-not (and (integer? seed) (nat-int? offset) (every? pos-int? [n size seconds progress reducer-seconds]))
      (throw (ex-info "expected integer seed, nonnegative offset and positive count, size and budgets" options)))
    (loop [done 0
           stats {:fragments {} :commit-tags {} :schedules 0 :executor-turns 0 :executor-contended-turns 0
                  :max-fork-depth 0 :max-scope-depth 0 :max-join-width 0 :max-dependency-depth 0}]
      (cond
        (= n done) (summary done stats :pass)
        (>= (System/nanoTime) deadline) (summary done stats :time-budget)
        :else
        (let [index (+ offset done)
              p (program/generate seed index size)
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

(defn -main [& [arg]]
  (let [options (if arg (edn/read-string arg) {})
        summary (if-let [path (:replay options)]
                  (let [{:keys [reduced determinism?]} (edn/read-string (slurp path))
                        {:keys [program schedule]} reduced
                        runner (if determinism? run-determinism-case run-case)
                        r (runner program schedule (+ (System/nanoTime) 30000000000))]
                    {:status (if (:failure r) :divergence :pass)
                     :failure (:failure r) :commits (:commits r)})
                  (gate options))]
    (prn summary)
    (when-not (= :pass (:status summary))
      (System/exit 1))))
