(ns spindel.host.explore
  "Exhaustive exploration of a host-model scenario: every interleaving of
   its threads. Checks safety (violations recorded by the model, plus
   deadlocks: no thread can move but the goal is not reached) and that the
   goal stays reachable from every reachable state (AG EF goal: nothing can
   get stuck for good).

   Visited states are kept as 64-bit fingerprints (hasheq and Java
   hashCode), as TLC does; only the BFS frontier holds full states. Traces
   are rebuilt by replaying the recorded steps from the initial state."
  (:require [spindel.host.model :as m]))

(defn- world0 [{:keys [exec inline owner owned kids] :or {inline true kids 0}}]
  {:gate nil :ingress [] :sched false :after []
   :word {:count 0 :want false :rel false :closed false}
   :released false :runs 0 :kids kids :owner owner :owned (vec owned)
   :complete false :outcome false :acked false :close-subs [] :pub-close []
   :subs [] :pub-taken [] :finished false :exec exec :inline inline})

(defn init
  "Scenario: {:worlds {w opts} :execs {e workers} :threads {t [ops...]}
              :items {...} :subs {...} :budget n}"
  [{:keys [worlds execs threads]}]
  {:worlds (into (sorted-map) (for [[w o] worlds] [w (world0 o)]))
   :execs (into (sorted-map) (for [[e n] execs] [e {:workers n :queue []}]))
   :threads (into {} (for [[t ops] threads] [t {:k (apply list ops) :gates []}]))
   :items {} :delivered {}})

(defn goal?
  "Every thread finished, every queue empty, every released world finished
   and its completion announced."
  [s]
  (and (empty? (:threads s))
       (every? (fn [[_ x]] (and (empty? (:ingress x))
                                (or (not (:released x)) (and (:finished x) (= :announced (:subs x))))))
               (:worlds s))
       (every? (fn [[_ e]] (empty? (:queue e))) (:execs s))
       ;; every completion subscription that was registered got delivered
       (every? (fn [[iid {:keys [st]}]]
                 (let [d (get-in m/*defs* [:items iid])]
                   (or (not= :reg-complete (:kind d)) (not= :ran st)
                       (pos? (get-in s [:delivered (:sub d)] 0)))))
               (:items s))))

(defn- fp ^long [s]
  (bit-or (bit-shift-left (long (hash s)) 32) (bit-and (long (.hashCode ^Object s)) 0xffffffff)))

(defn- defs [scenario] (select-keys scenario [:items :subs :budget :bugs :blocking-inline]))

(defn replay
  "The states along `labels` from the scenario's initial state."
  [scenario labels]
  (binding [m/*defs* (defs scenario)]
    (doall (reductions (fn [s [t _]] (m/canonical (m/step s t))) (init scenario) labels))))

(defn explore
  "BFS over all interleavings. Returns {:states n :edges e :violations [...]},
   each violation with its shortest trace and final state."
  [scenario & {:keys [max-states] :or {max-states 5000000}}]
  (binding [m/*defs* (defs scenario)]
    (let [ids (java.util.HashMap.)
          parent (java.util.ArrayList.)          ; [pid label] per id
          goal (java.util.BitSet.)
          offs (java.util.ArrayList.)            ; edge offset per id
          edges (atom (int-array 1024))
          nedges (atom 0)
          q (java.util.ArrayDeque.)              ; [id state]
          violations (atom [])
          add! (fn [s pid label]
                 (let [f (fp s)]
                   (if-let [i (.get ids f)]
                     (int i)
                     (let [i (.size parent)]
                       (.put ids f (int i)) (.add parent [pid label])
                       (when (goal? s) (.set goal i))
                       (.add q [i s])
                       i))))
          push-edge! (fn [j]
                       (let [n @nedges ^ints a @edges]
                         (when (= n (alength a))
                           (reset! edges (java.util.Arrays/copyOf a (* 2 n))))
                         (aset ^ints @edges n (int j))
                         (reset! nedges (inc n))))]
      (add! (init scenario) nil nil)
      (loop []
        (when-let [[i s] (.poll q)]
          (when (Thread/interrupted) (throw (InterruptedException. "explore")))
          (when (> (.size parent) max-states) (throw (ex-info "state limit" {:states (.size parent)})))
          (.add offs @nedges)                    ; ids are polled in order
          (if (:violations s)
            (swap! violations conj {:kind (:violations s) :at i})
            (let [nexts (try (doall (m/successors s))
                             (catch InterruptedException e (throw e))
                             (catch Exception e
                               (swap! violations conj {:kind [:exception (ex-message e) (ex-data e)] :at i})
                               []))]
              (doseq [[label s'] nexts] (push-edge! (add! s' i label)))
              (when (and (empty? nexts) (not (goal? s)))
                (swap! violations conj {:kind [:deadlock] :at i}))))
          (recur)))
      (.add offs @nedges)
      ;; AG EF goal: backward reachability from the goal states
      (let [n (.size parent)
            ^ints es @edges
            off (int-array (map int offs))
            deg (int-array n)
            _ (dotimes [i n] (loop [k (aget off i)]
                               (when (< k (aget off (inc i)))
                                 (let [j (aget es k)] (aset deg j (inc (aget deg j))))
                                 (recur (inc k)))))
            pstart (int-array (inc n))
            _ (dotimes [j n] (aset pstart (inc j) (+ (aget pstart j) (aget deg j))))
            fill (int-array n)
            preds (int-array (max 1 @nedges))
            _ (dotimes [i n] (loop [k (aget off i)]
                               (when (< k (aget off (inc i)))
                                 (let [j (aget es k)]
                                   (aset preds (+ (aget pstart j) (aget fill j)) i)
                                   (aset fill j (inc (aget fill j))))
                                 (recur (inc k)))))
            ok (java.util.BitSet. n)
            bq (java.util.ArrayDeque.)]
        (loop [i (.nextSetBit goal 0)] (when (>= i 0) (.set ok i) (.add bq i) (recur (.nextSetBit goal (inc i)))))
        (loop [] (when-let [j (.poll bq)]
                   (loop [k (aget pstart j)]
                     (when (< k (aget pstart (inc j)))
                       (let [i (aget preds k)] (when-not (.get ok i) (.set ok i) (.add bq (int i))))
                       (recur (inc k))))
                   (recur)))
        (let [stuck (let [i (.nextClearBit ok 0)] (when (< i n) i))
              labels (fn [i] (loop [i i acc ()]
                               (let [[p l] (.get parent i)]
                                 (if p (recur p (cons l acc)) (vec acc)))))
              vs (cond-> @violations
                   (and stuck (empty? @violations)) (conj {:kind [:stuck] :at stuck}))]
          {:states n :edges @nedges
           :violations (mapv (fn [{:keys [at] :as v}]
                               (let [ls (labels at)]
                                 (assoc v :trace ls :state (last (replay scenario ls)))))
                             (take 3 (sort-by #(count (labels (:at %))) vs)))})))))

(defn summary [{:keys [states edges violations]}]
  {:states states :edges edges
   :violations (mapv (fn [{:keys [kind trace]}] {:kind kind :steps (count trace)}) violations)})

(defn simulate
  "Seeded random walks for configurations too large to exhaust: `runs` walks
   to a terminal state each (or `max-steps`). Checks safety violations and
   deadlocks; not AG EF goal. Returns {:runs n :violations [...]}."
  [scenario & {:keys [runs seed max-steps] :or {runs 10000 seed 1 max-steps 2000}}]
  (binding [m/*defs* (defs scenario)]
    (let [rnd (java.util.Random. seed)
          s0 (init scenario)]
      (loop [r 0 vs []]
        (if (or (= r runs) (>= (count vs) 3))
          {:runs r :violations vs}
          (do (when (Thread/interrupted) (throw (InterruptedException. "simulate")))
              (let [v (loop [s s0 labels [] n 0]
                        (cond
                          (:violations s) {:kind (:violations s) :trace labels}
                          (= n max-steps) {:kind [:too-long] :trace labels}
                          :else
                          (let [nexts (vec (m/successors s))]
                            (if (empty? nexts)
                              (when-not (goal? s) {:kind [:deadlock] :trace labels})
                              (let [[l s'] (nth nexts (.nextInt rnd (count nexts)))]
                                (recur s' (conj labels l) (inc n)))))))]
                (recur (inc r) (cond-> vs v (conj (assoc v :run r)))))))))))
