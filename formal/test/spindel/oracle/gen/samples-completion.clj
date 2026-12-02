;; T12 completion evidence (§11.4) for the oracle: a computation's completion item carries the raw
;; produced result; the model compares trusted values itself, and host `=` is explicit evidence
;; (:host-equal) only for values whose interned Nats cannot decide `=`.
;;
;;   completion-trusted.edn        [1 2] then an unequal [1 3]: honest, the version advances.
;;   completion-trusted-fault.edn  the same program with the equality cutoff forced to keep [1 2]
;;                                 (not= redefined): the raw [1 3] is logged without evidence, so
;;                                 replay must report the divergence (the fault-injection control).
;;   completion-lazy.edn           a fresh (map inc [1 2 3]) per run: kept by =, logged with
;;                                 :host-equal.
;;   completion-nan.edn            two separately boxed NaNs: never =, the version advances.
;;   completion-lazy-i15.edn       completion-lazy with the I15 delivery witnesses: the witness
;;                                 uses the item's evidence, so no :result finding.
;;
;; Regenerate from the repository root with the :test classpath:
;;   (load-file "formal/test/spindel/oracle/gen/samples-completion.clj")
(ns samples-completion
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.testing.verify :as verify]
            [org.replikativ.spindel.incremental.interval :as iv]
            [clojure.pprint]))

(def dir "formal/test/spindel/oracle/")

(defn- record [path mk-old mk-new & [fault? hook]]
  (let [w (core/world {:verify? true :hook (or hook (verify/projecting-hook))})]
    (binding [core/*world* w]
      (let [s (core/signal 0)
            c (spin (if (zero? (iv/get-new (track s))) (mk-old) (mk-new)))]
        (core/observe! c (fn [_ _]))
        (if fault?
          (let [real not=]
            (with-redefs [clojure.core/not= (fn [& args]
                                              (if (and (= 2 (count args)) (vector? (first args)) (vector? (second args)))
                                                false
                                                (apply real args)))]
              (core/write! s 1)))
          (core/write! s 1))
        (let [l (verify/log w)]
          (spit (str dir path) (with-out-str (clojure.pprint/pprint l)))
          [path (count l)])))))

(record "completion-trusted.edn" (constantly [1 2]) (constantly [1 3]))
(record "completion-trusted-fault.edn" (constantly [1 2]) (constantly [1 3]) true)
(record "completion-lazy.edn" #(map inc [1 2 3]) #(map inc [1 2 3]))
(record "completion-lazy-i15.edn" #(map inc [1 2 3]) #(map inc [1 2 3]) false (verify/delivery-coherence-hook nil))
(let [a (Double. Double/NaN) b (Double. Double/NaN)]
  (record "completion-nan.edn" (constantly a) (constantly b)))
