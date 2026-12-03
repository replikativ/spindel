;; Recorded comparison outcomes (§11.4) for the oracle. Value IDs are identities; where the engine
;; decides by comparing user values, its item ends with the outcome of that comparison (:equal or
;; :changed), which replay takes as evidence instead of comparing.
;;
;;   completion-unequal.edn       [1 2] then an unequal [1 3]: both completions :changed.
;;   completion-lazy.edn          a fresh (map inc [1 2 3]) per run: the rerun is :equal.
;;   completion-nested-lazy.edn   a fresh [(map inc [1 2 3])] per run: the rerun is :equal.
;;   completion-sorted.edn        {"a" 1} then {"A" 1}, sorted maps under a case-insensitive
;;                                comparator, which compare =: the rerun is :equal.
;;   completion-nan.edn           two separately boxed NaNs: never =, the rerun is :changed.
;;   completion-lazy-i15.edn      completion-lazy with the I15 delivery witnesses.
;;   completion-nested-i15.edn    completion-nested-lazy with the I15 delivery witnesses.
;;   creation-captures.edn        a computation re-creating a child computation and a task with a
;;                                fresh but equal String capture (:equal adoption, :equal
;;                                re-spawn), and with a different one (:changed adoption).
;;
;; Regenerate from the repository root with the :test classpath:
;;   (load-file "formal/test/spindel/oracle/gen/samples-completion.clj")
(ns samples-completion
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin task track await]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")

(defn- spit-log [path w]
  (let [l (verify/log w)]
    (spit (str dir path) (with-out-str (clojure.pprint/pprint l)))
    [path (count l)]))

(defn- record [path mk-old mk-new & [hook]]
  (let [w (core/world {:verify? true :hook (or hook (verify/projecting-hook))})]
    (binding [core/*world* w]
      (let [s (core/signal 0)
            c (spin (if (zero? (iv/get-new (track s))) (mk-old) (mk-new)))]
        (core/observe! c (fn [_ _]))
        (core/write! s 1)
        (spit-log path w)))))

(defn- folded [] (sorted-map-by #(compare (.toLowerCase ^String %1) (.toLowerCase ^String %2))))

(record "completion-unequal.edn" (constantly [1 2]) (constantly [1 3]))
(record "completion-lazy.edn" #(map inc [1 2 3]) #(map inc [1 2 3]))
(record "completion-nested-lazy.edn" #(vector (map inc [1 2 3])) #(vector (map inc [1 2 3])))
(record "completion-sorted.edn" #(assoc (folded) "a" 1) #(assoc (folded) "A" 1))
(let [a (Double. Double/NaN) b (Double. Double/NaN)]
  (record "completion-nan.edn" (constantly a) (constantly b)))
(record "completion-lazy-i15.edn" #(map inc [1 2 3]) #(map inc [1 2 3]) (verify/delivery-coherence-hook nil))
(record "completion-nested-i15.edn" #(vector (map inc [1 2 3])) #(vector (map inc [1 2 3]))
        (verify/delivery-coherence-hook nil))

(let [w (core/world {:verify? true :hook (verify/projecting-hook)})]
  (binding [core/*world* w]
    (let [s (core/signal 0)
          c (spin (let [x (iv/get-new (track s))
                        ;; a fresh String per run: equal captures (§1.6), distinct identities
                        k (str "capture-" (min x 1))]
                    [(await (spin k)) (await (task k))]))]
      (core/observe! c (fn [_ _]))
      (core/write! s 1)   ; a different capture: :changed
      (core/write! s 2)   ; an equal, fresh capture: :equal, and the task re-spawned
      (spit-log "creation-captures.edn" w))))
