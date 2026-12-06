(ns spindel.oracle.completion-evidence-test
  "Recorded comparison outcomes (§11.4, gen/samples-completion.clj). Value IDs are identities;
  a T12 completion of a current computation run, an adoption (T3) and a re-spawn (T4) end with
  the engine's outcome of its comparison (:equal / :changed). Replay consumes the outcome in the
  table format and never compares values; what follows from the outcome is checked. T12 items are
  `[:complete r tag v ctl ev]` (ctl: the control channel, ev also :none for a task or stale run)
  or, in older logs, `[:complete r tag v ev]` and `[:complete r tag v]`; ev is always last."
  (:require [clojure.test :refer [deftest is testing]]
            [spindel.oracle :as oracle]
            [spindel.oracle.i15 :as i15]
            [spindel.proof.all]))

(defn- log [f] (oracle/read-log (str "test/spindel/oracle/" f)))
(defn- replay [l] (oracle/replay l :logged-only? true))
(defn- outcome
  "A T12 / T3 / T4 item's recorded outcome (its last field in every format), or nil."
  [item]
  (#{:equal :changed :none} (peek item)))
(defn- marked? [entry] (contains? #{:equal :changed} (outcome (:item entry))))

(def ^:private honest
  {"completion-unequal.edn" [:changed :changed]
   "completion-lazy.edn" [:changed :equal]
   "completion-nested-lazy.edn" [:changed :equal]
   "completion-sorted.edn" [:changed :equal]
   "completion-nan.edn" [:changed :changed]
   "completion-lazy-i15.edn" [:changed :equal]
   "completion-nested-i15.edn" [:changed :equal]
   "creation-captures.edn" [:changed :changed :changed :changed :changed :equal :equal :equal]
   ;; distinct control signals sharing their reserved value ID: the decision is the item's
   "completion-closed.edn" [:changed :changed]
   "completion-cancelled.edn" [:changed :changed]
   ;; a comparison that throws is a failed cutoff: the result publishes as changed
   "completion-throwing-lazy.edn" [:changed :changed]
   "completion-throwing-equals.edn" [:changed :changed]})

(deftest marked-items-replay-in-the-table-format-with-zero-skips
  (doseq [[f outcomes] honest]
    (testing f
      (let [l (log f)
            r (replay l)]
        (is (= :table (oracle/log-format l)))
        (is (= outcomes (mapv (comp outcome :item) (filter marked? l))) "the recorded outcomes")
        (is (empty? (:skipped r)) "every item reached the model")
        (is (= (count l) (+ (:checked r) (:markers r))))
        (is (empty? (:divergences r)))))))

(defn- divergent-fields [r i]
  (set (for [d (:divergences r) :when (= i (:commit d)) x (:diffs-all d)] [(:table x) (:field x)])))

(defn- completion-at
  "The index of the n-th T12 item with outcome ev, the computation it completes (the run's :of
  in the projection before) and its raw result."
  [l ev n]
  (let [i (nth (keep-indexed #(when (and (= :complete (first (:item %2))) (= ev (outcome (:item %2)))) %1) l) n)
        [_ rid _ v] (:item (nth l i))]
    [i (get-in (nth l (dec i)) [:proj :runs rid :of]) v]))

(deftest an-equal-outcome-with-a-replaced-cache-diverges
  ;; control: the lazy rerun's raw result is genuinely = to the cached one and the item says
  ;; :equal, but the projected cache holds the raw result (the cutoff replaced it). Equal values
  ;; have distinct identities, so the replaced cache is visible.
  (let [l (log "completion-lazy.edn")
        [i c v] (completion-at l :equal 0)
        r (replay (assoc-in l [i :proj :comps c :result] [:ok v]))]
    (is (not= v (second (get-in l [i :proj :comps c :result]))) "honest: the cache kept its value")
    (is (contains? (divergent-fields r i) [:comps :result]))))

(deftest a-changed-outcome-with-a-kept-cache-diverges
  ;; control: the unequal rerun says :changed, but the projected cache still holds the old result
  (let [l (log "completion-unequal.edn")
        [i c _] (completion-at l :changed 1)
        old (get-in l [(dec i) :proj :comps c :result])
        r (replay (assoc-in l [i :proj :comps c :result] old))]
    (is (contains? (divergent-fields r i) [:comps :result]))))

(deftest i15-uses-the-recorded-outcome
  (doseq [f ["completion-lazy-i15.edn" "completion-nested-i15.edn" "completion-closed.edn" "completion-cancelled.edn"]]
    (is (empty? (i15/check-log (log f) nil)) f)))

(deftest control-signals-travel-on-their-channel
  ;; a fresh engine signal per run: two distinct objects with the reserved value ID; both
  ;; completions are :changed and the model bumps the version on the recorded decision
  (doseq [[f ctl] {"completion-closed.edn" 2 "completion-cancelled.edn" 1}]
    (testing f
      (let [cs (filter #(= :complete (first (:item %))) (log f))]
        (is (= [ctl ctl] (map #(nth (:item %) 4) cs)) "ctl")
        (is (= [:changed :changed] (map (comp outcome :item) cs)))))))

(deftest a-replaced-cache-under-an-equal-outcome-is-reported
  ;; fault injection (gen/samples-completion.clj): the engine replaced the cache by the equal raw
  ;; result before logging the :equal rerun. The I15 witness is the cache before T12, the model
  ;; keeps it: I15 and replay both report the completion.
  (let [l (log "completion-replaced-cache.edn")
        [i _ _] (completion-at l :equal 0)]
    (is (seq (i15/check-log l nil)) "I15 reports the replaced cache")
    (is (contains? (divergent-fields (replay l) i) [:comps :result]))))

;; ---- the T12 adapter: the model item `complete st tag val chg`

(defn- model-item [fmt w item] (:item (oracle/adapt fmt {:w w :post nil} item)))
(def ^:private complete-idx (delay (oracle/ctor-idx :complete)))

(deftest the-complete-adapter-takes-the-recorded-decision
  (let [c @complete-idx]
    (testing "current items [:complete r tag v ctl ev]"
      (is (= [c 9 1 57 true] (model-item :table nil [:complete 9 1 57 0 :changed])))
      (is (= [c 9 1 57 false] (model-item :table nil [:complete 9 1 57 0 :none])) "a task or stale run")
      (is (= [c 9 2 2 true] (model-item :table nil [:complete 9 2 57 2 :changed])) "the closed signal: value 2")
      (is (= [c 9 2 1 false] (model-item :table nil [:complete 9 2 57 1 :none])) "the cancelled signal: value 1"))
    (testing "round-3 marked items [:complete r tag v ev] (ctl 0)"
      (is (= [c 9 1 57 true] (model-item :table nil [:complete 9 1 57 :changed]))))
    (testing "unmarked items [:complete r tag v]: chg false, legacy tags normalized"
      (is (= [c 9 1 57 false] (model-item :table nil [:complete 9 1 57])))
      (is (= [c 9 1 57 false] (model-item :legacy nil [:complete 9 1 57])))
      (is (= [c 9 1 57 false] (model-item :legacy nil [:complete 9 :ok 57])))
      (is (= [c 9 2 57 false] (model-item :legacy nil [:complete 9 :err 57]))))
    (testing ":equal: the cached value of r's computation in the model world before the item"
      (let [l (log "completion-lazy.edn")
            r (oracle/replay l :logged-only? true :worlds? true)
            i (first (keep-indexed #(when (= :equal (outcome (:item %2))) %1) l))
            [_ rid tag v] (:item (nth l i))
            w (nth (:worlds r) (dec i))
            cached (get-in (nth l (dec i)) [:proj :comps (get-in (nth l (dec i)) [:proj :runs rid :of]) :result 1])]
        (is (not= v cached) "the raw result is another object than the cached one")
        (is (= [c rid tag cached false] (model-item :table w [:complete rid tag v :equal])))
        (is (= [c rid tag cached false] (model-item :table w [:complete rid tag v 0 :equal])))))))

(deftest a-recorded-outcome-in-a-legacy-log-is-a-format-error
  (let [l (log "completion-lazy.edn")
        i (first (keep-indexed #(when (= :equal (outcome (:item %2))) %1) l))
        keyword-tag (assoc-in l [i :item 2] :ok)
        e (try (oracle/replay keyword-tag :logged-only? true :format :legacy) nil
               (catch clojure.lang.ExceptionInfo e e))]
    (is (some? e) "a marked item read as :legacy is refused")
    (is (re-find #"table-format feature" (ex-message e)))
    (is (= :legacy (:format (ex-data e))))
    (testing "the same items without their outcomes replay in the legacy format"
      (let [r (oracle/replay (mapv #(cond-> % (marked? %) (update :item pop)) keyword-tag) :logged-only? true :format :legacy)]
        (is (empty? (:skipped r)))
        (is (= (count l) (+ (:checked r) (:markers r))))))))

;; ---- T8 initial delivery by kind (spec T8, Z#15)

(defn- observe-edge-seen
  "The seen version of the observe edge item `[:observe d cb e]` creates, in the engine projection
  of that commit and of the log's last commit."
  [l]
  (let [i (first (keep-indexed #(when (= :observe (first (:item %2))) %1) l))
        e (peek (:item (nth l i)))]
    [(get-in (nth l i) [:proj :edges e :seen]) (get-in (peek l) [:proj :edges e :seen])]))

(deftest t8-initial-delivery-by-kind
  (doseq [[f [at-observe at-end]] {"observe-task-done.edn" [:some :some]
                                   "observe-deferred-open.edn" [nil :some]
                                   "observe-deferred-delivered.edn" [:some :some]}]
    (testing f
      (let [l (log f)
            r (replay l)
            [s0 s1] (observe-edge-seen l)]
        (is (= at-observe (when (some? s0) :some)) "seen at registration")
        (is (= at-end (when (some? s1) :some)) "seen at the end")
        (is (empty? (:skipped r)))
        (is (= (count l) (+ (:checked r) (:markers r))))
        (is (empty? (:divergences r)))))))

(deftest t8-delivers-to-a-pending-observer-when-the-debtor-becomes-final
  (doseq [[f transition] {"observe-task-completes.edn" :complete
                          "observe-task-cancels.edn" :cancel
                          "observe-deferred-closes.edn" :close-scope}]
    (testing f
      (let [l (log f)
            r (oracle/replay l :strict? true :logged-only? true)
            observe-item (some #(when (= :observe (first (:item %))) (:item %)) l)
            edge (peek observe-item)
            seen #(get-in % [:proj :edges edge :seen])
            delivery (first (filter #(some? (seen %)) l))]
        (is (= [nil true] (update (observe-edge-seen l) 1 some?)))
        (is (= transition (first (:item delivery))))
        (is (empty? (:skipped r)) (pr-str (:skipped r)))
        (is (= (count l) (+ (:checked r) (:markers r))))
        (is (empty? (:divergences r)) (pr-str (:divergences r)))))))
