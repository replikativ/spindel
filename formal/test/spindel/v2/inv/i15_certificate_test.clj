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
          17 'Item.start 18 'Item.await 19 'Item.dispatch-comp 20 'Item.complete 21 'Item.schedule}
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
        c (literal (s/comp-find (peek worlds) 5))
        e (literal (s/edge-find (peek worlds) 10))]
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
       (a/defn ~'i15-restart-pre [] ~'World ~before)
       (a/defn ~'i15-restart-post [] ~'World ~after)
       (a/defn ~'i15-restart-comp [] ~'CompRow ~c)
       (a/defn ~'i15-restart-edge [] ~'EdgeRow ~e))))

(certify-restart)

(a/theorem i15-before-restart-completion [ps :- (List I15Result)]
  (= (i15 i15-restart-pre ps) true) (rfl))

(a/theorem i15-after-restart-completion [ps :- (List I15Result)]
  (= (i15 i15-restart-post ps) false)
  (cases h (i15 i15-restart-post ps))
  (case [false] (rfl))
  (case [true]
    (have bad := (i15-live-dep-seen i15-restart-post ps i15-restart-comp i15-restart-edge h
                 (List.Mem.head _) (Eq.refl true) (Eq.refl false)
                 (List.Mem.head _) (Eq.refl true)))
    (change (= 0 1) at bad)
    (cases bad)))

(a/theorem i15-restart-completion-counterexample [P :- (=> World Prop), g :- I15Ghost]
  (=> (P empty-world)
      (forall [w :- World, it :- Item] (=> (P w) (P (:world (world-step w it)))))
      (And (P i15-restart-pre)
        (And (= (i15 i15-restart-pre (:results g)) true)
             (= (i15 (:world (world-step i15-restart-pre (Item.complete 12 res-ok 31)))
                     (:results (i15-track-step g i15-restart-pre (Item.complete 12 res-ok 31)
                                    (world-step i15-restart-pre (Item.complete 12 res-ok 31))))) false))))
  (intros initial closed)
  (simp only [i15-restart-pre i15-trace-step-11])
  (exact (And.intro (i15-before-restart-completion-reachable P initial closed)
           (And.intro (i15-before-restart-completion (:results g))
                      (i15-after-restart-completion _)))))

(deftest kernel
  (doseq [n '[i15-before-restart-completion-reachable i15-before-restart-completion i15-after-restart-completion i15-restart-completion-counterexample]]
    (is (some? (.lookup ^ansatz.kernel.Env @a/ansatz-env (ansatz.kernel.Name/fromString (str n)))))))
