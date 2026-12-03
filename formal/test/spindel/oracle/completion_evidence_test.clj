(ns spindel.oracle.completion-evidence-test
  "Recorded comparison outcomes (§11.4, gen/samples-completion.clj). Value IDs are identities;
  a T12 completion of a current computation run, an adoption (T3) and a re-spawn (T4) end with
  the engine's outcome of its comparison (:equal / :changed). Replay consumes the outcome in the
  table format and never compares values; what follows from the outcome is checked."
  (:require [clojure.test :refer [deftest is testing]]
            [spindel.oracle :as oracle]
            [spindel.oracle.i15 :as i15]))

(defn- log [f] (oracle/read-log (str "test/spindel/oracle/" f)))
(defn- replay [l] (oracle/replay l :logged-only? true))
(defn- marked? [entry] (contains? #{:equal :changed} (peek (:item entry))))

(def ^:private honest
  {"completion-unequal.edn" [:changed :changed]
   "completion-lazy.edn" [:changed :equal]
   "completion-nested-lazy.edn" [:changed :equal]
   "completion-sorted.edn" [:changed :equal]
   "completion-nan.edn" [:changed :changed]
   "completion-lazy-i15.edn" [:changed :equal]
   "completion-nested-i15.edn" [:changed :equal]
   "creation-captures.edn" [:changed :changed :changed :changed :changed :equal :equal :equal]})

(deftest marked-items-replay-in-the-table-format-with-zero-skips
  (doseq [[f outcomes] honest]
    (testing f
      (let [l (log f)
            r (replay l)]
        (is (= :table (oracle/log-format l)))
        (is (= outcomes (mapv (comp peek :item) (filter marked? l))) "the recorded outcomes")
        (is (empty? (:skipped r)) "every item reached the model")
        (is (= (count l) (+ (:checked r) (:markers r))))
        (is (empty? (:divergences r)))))))

(defn- divergent-fields [r i]
  (set (for [d (:divergences r) :when (= i (:commit d)) x (:diffs-all d)] [(:table x) (:field x)])))

(defn- completion-at
  "The index of the n-th T12 item with outcome ev, the computation it completes (the run's :of
  in the projection before) and its raw result."
  [l ev n]
  (let [i (nth (keep-indexed #(when (and (= :complete (first (:item %2))) (= ev (peek (:item %2)))) %1) l) n)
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
  (doseq [f ["completion-lazy-i15.edn" "completion-nested-i15.edn"]]
    (is (empty? (i15/check-log (log f) nil)) f)))
