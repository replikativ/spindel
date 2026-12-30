(ns org.replikativ.spindel.stores.mistakes
  "Mistakes put into the source of the layer, one at a time: the random programs have
   to find each of them. A mistake is a list of replacements [file old new], and `old`
   has to occur exactly once, so the list follows the source."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]))

(def mistakes
  {:v1-taken-sid-is-replaced [["stores" "(or (contains? map sid) (some" "(or (some"]]
   :v1-two-names-for-a-branch [["stores" "(contains? map sid) (some #(= (identity entry) (identity %)) (vals map))" "(contains? map sid)"]]
   :v4-commit-without-comparing [["stores" "(if (as-expected? st) (update st :map merge new) st)" "(update st :map merge new)"]]
   :v4-commit-in-the-world-of-the-site [["stores" "    [entry\n     (fn [resolve _]" "    [(assoc entry :world world)\n     (fn [resolve _]"]
                                        ["stores" "(commit! (engine/current-world) {sid entry}" "(commit! (:world entry) {sid entry}"]]
   :v5-an-error-of-f-is-thrown-by-the-operation [["stores" "(fn [resolve _]" "(fn [resolve reject]"]
                                                 ["stores" "#(deref cancelled?) run resolve)" "#(deref cancelled?) run #(if (:error %) (reject (:error %)) (resolve %)))"]
                                                 ["stores" "(hs/condition? t :forked)" "(= :org.replikativ.spindel.core/forked (:type (ex-data t)))"]]
   :v9-no-admission [["holder" "(if (:sealed? state) state (assoc-in state [:operations id] what))" "state"]
                     ["stores" "(when (contains? (:operations (swap! (:state k) holder/enter-operation id what)) id) id)" "id"]]
   :v9-a-fork-does-not-enter-its-parent [["stores" "(child-of! (or (:holder (stores-of world)) session-holder) opts)" "(child-of! session-holder opts)"]]
   :v9-operations-enter-after-the-seal [["holder" "(if (:sealed? state) state (assoc-in state [:operations id] what))" "(assoc-in state [:operations id] what)"]]
   :v9-children-enter-after-the-seal [["holder" "(if (:sealed? state) state (assoc-in state [:children id] child))" "(assoc-in state [:children id] child)"]]
   :v9-leaves-before-it-has-ended [["stores" "(if (skip?)\n" "(if (do (leave! k id) (skip?))\n"]]
   :v9-a-refused-construction-stays [["stores" "(anchor! k child) (refused! k))" "(anchor! k child) nil)"]]
   :v10-anchor-not-awaited [["holder" "(and sealed? anchor-done? (empty? operations) (empty? children))" "(and sealed? (empty? operations) (empty? children))"]]
   :v10-operations-not-awaited [["holder" "(and sealed? anchor-done? (empty? operations) (empty? children))" "(and sealed? anchor-done? (empty? children))"]]
   :v10-children-not-awaited [["holder" "(and sealed? anchor-done? (empty? operations) (empty? children))" "(and sealed? anchor-done? (empty? operations))"]]
   :v10-a-finished-step-is-repeated [["holder" "(defn step-failed [state [step registration] error]\n  (assoc state " "(defn step-failed [state [step registration] error]\n  (assoc state :before (or (:before state) (fn [] (throw (ex-info \"again\" {})))) "]]
   :v10-actions-in-the-wrong-order [["holder" "(cond before [:before before]\n        (seq branches) (into [:remove] (first branches))\n        after [:after after]"
                                     "(cond before [:before before]\n        after [:after after]\n        (seq branches) (into [:remove] (first branches))"]]
   :v10-the-parent-is-not-told [["stores" "(swap! (:state (:parent k)) holder/leave-child (:id k))" "nil"]]
   :v14-refresh-does-nothing [["stores" "(or (empty? new) (commit! world map new)) (versions world)" "true (versions world)"]]
   :v18-the-name-is-recorded-late [["stores" "(swap! (:state k) holder/note-branch identity branch)\n    (store/-branch! store branch version)"
                                    "(store/-branch! store branch version)\n    (swap! (:state k) holder/note-branch identity branch)"]]})

(def ^:private files {"stores" "org/replikativ/spindel/stores.clj" "holder" "org/replikativ/spindel/stores/holder.clj"})

(defn- load! [replacements]
  (doseq [file ["holder" "stores"]]
    (let [source (reduce (fn [s [_ old new]]
                           (when-not (= 2 (count (str/split s (re-pattern (java.util.regex.Pattern/quote old)) -1)))
                             (throw (ex-info "The source has changed: `old` does not occur exactly once" {:old old})))
                           (str/replace s old new))
                         (slurp (io/resource (files file)))
                         (filter #(= file (first %)) replacements))]
      (binding [*ns* *ns*] (load-reader (java.io.StringReader. source)))))
  (require 'org.replikativ.spindel.stores.programs :reload))

(defn with-mistake "Calls `(f)` with the mistake `k` in the layer." [k f]
  (try (load! (mistakes k)) (f) (finally (load! nil))))

(defn find-mistake "The first violation that programs with the mistake `k` show, or nil." [k seeds n]
  (with-mistake k #(dissoc ((requiring-resolve 'org.replikativ.spindel.stores.programs/run-programs) seeds n) :counts)))
