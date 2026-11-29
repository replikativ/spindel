(ns ^:ansatz/lean spindel.v2.inv.i15-certificate-test
  "Closed kernel certificates for the skipped-read trace, independent of top/inv."
  (:require [ansatz.core :as a]
            [clojure.test :refer [deftest is]]
            [spindel.v2.engine :as engine]
            [spindel.v2.inv.i15-test :as trace]
            [spindel.v2.state :as s]))

;; The executable step proposes the intermediate rows. Each equality below
;; is independently reduced by the kernel against world-step on those rows.
(defn- literal [v]
  (cond
    (record? v)
    (let [type (.getSimpleName (class v))
          fields (:fields (get @a/structure-registry type))]
      (assert (seq fields) type)
      (cons (symbol (str type ".mk")) (map #(literal (get v (keyword %))) fields)))
    (or (nil? v) (sequential? v))
    (reduce (fn [tail x] (list 'List.cons '_ (literal x) tail)) '(List.nil _) (reverse v))
    :else v))

(defn- item-term [[tag & args]]
  (cons ({1 'Item.create-source-top 2 'Item.write 4 'Item.observe 14 'Item.create-comp-top
          17 'Item.start 18 'Item.await 19 'Item.dispatch-comp 20 'Item.complete 21 'Item.schedule 25 'Item.deliver}
         tag)
        (map literal args)))

(defmacro certify-restart []
  (let [items trace/skipped-read-program
        worlds (vec (reductions #(-> (engine/world-step %1 %2) :world) s/empty-world items))
        name-at #(if (zero? %) 'empty-world (symbol (str "i15-trace-world-" %)))
        step-at #(symbol (str "i15-trace-step-" %))
        reachable-at #(symbol (str "reachable" %))
        n (count items)
        before (name-at (dec n))
        after (name-at n)
        ghost-at #(if (zero? %) 'i15-init (symbol (str "i15-trace-ghost-" %)))]
    `(do
       ~@(mapcat (fn [i]
                   [`(a/defn ~(name-at (inc i)) [] ~'World ~(literal (worlds (inc i))))
                    `(a/theorem ~(step-at i) []
                       (~'= (~'world-step ~(name-at i) ~(item-term (items i)))
                            (~'Outcome.mk ~(name-at (inc i)) true))
                       (~'rfl))])
                 (range n))
       ;; Applies to every inductive world invariant, including inv once
       ;; its own empty/step theorems are loaded.
       (a/theorem ~'i15-before-restart-completion-reachable [~'P :- (~'=> ~'World ~'Prop)]
         (~'=> (~'P ~'empty-world)
           (~'forall [~'w :- ~'World, ~'it :- ~'Item] (~'=> (~'P ~'w) (~'P (:world (~'world-step ~'w ~'it)))))
           (~'P ~before))
         (~'intros ~(reachable-at 0) ~'closed)
         ~@(mapcat (fn [i]
                     [`(~'have ~(reachable-at (inc i)) ~':= (~'closed ~(name-at i) ~(item-term (items i)) ~(reachable-at i)))
                      `(~'rw [~(step-at i)] ~'at ~(reachable-at (inc i)))])
                   (range (dec n)))
         (~'exact ~(reachable-at (dec n))))
       ~@(for [i (range n)]
           `(a/defn ~(ghost-at (inc i)) [] ~'I15Ghost
              (~'i15-track-step ~(ghost-at i) ~(name-at i) ~(item-term (items i))
                                (~'Outcome.mk ~(name-at (inc i)) true))))
       (a/defn ~'i15-restart-pre [] ~'World ~before)
       (a/defn ~'i15-restart-post [] ~'World ~after)
       (a/theorem ~'i15-restart-completion-regression []
         (~'= (~'i15 ~after (:results ~(ghost-at n))) true)
         (~'rfl)))))

(certify-restart)

(a/theorem i15-before-restart-completion [ps :- (List I15Result)]
  (= (i15 i15-restart-pre ps) true) (rfl))

(deftest kernel
  (doseq [n '[i15-before-restart-completion-reachable i15-before-restart-completion
              i15-restart-completion-regression]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str n)))))))

;; Check the final-debtor trace starting with the actual empty ghost. Its
;; surviving live result includes a final delivery for which T6 consumed the
;; edge. This is a limitation of the exact-surviving-edge I15 predicate.
(defmacro certify-final-debtor []
  (let [items trace/final-debtor-program
        worlds (vec (reductions #(-> (engine/world-step %1 %2) :world) s/empty-world items))
        w #(if (zero? %) 'empty-world (symbol (str "final-read-world-" %)))
        g #(if (zero? %) 'i15-init (symbol (str "final-read-ghost-" %)))
        n (count items)]
    `(do
       ~@(mapcat (fn [i]
                   (let [it (item-term (items i)) out (list 'Outcome.mk (w (inc i)) true)]
                     [`(a/defn ~(w (inc i)) [] ~'World ~(literal (worlds (inc i))))
                      `(a/theorem ~(symbol (str "final-read-step-" i)) []
                         (~'= (~'world-step ~(w i) ~it) ~out) (~'rfl))
                      `(a/defn ~(g (inc i)) [] ~'I15Ghost (~'i15-track-step ~(g i) ~(w i) ~it ~out))]))
                 (range n))
       (a/theorem ~'i15-final-read-before-t12 []
         (~'= (~'i15 ~(w (dec n)) (:results ~(g (dec n)))) true) (~'rfl))
       (a/theorem ~'i15-final-read-after-t12 []
         (~'= (~'i15 ~(w n) (:results ~(g n))) false) (~'rfl)))))

(certify-final-debtor)
