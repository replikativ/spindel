;; World stores (docs/engine-spec.md, section 9) as a pure transition system: random
;; interleavings, invariants after every step, and errors to put in (`*bug*`).
;; :branch-after-commit is rare (seed 55059). :no-world is expected not to be caught: V10.1 is there for the host's actions.
;; Run: clojure -J-Xmx1200m -M -e '(load-file "docs/history/world-stores-model.clj") (model/-main 60000) (shutdown-agents)'
(ns model (:require [clojure.set :as set]))
(def ^:dynamic *bug* nil)
(def sids [:x :y])
(defn fresh [s] [(:n s) (update s :n inc)])
(defn history [s v] (loop [todo [v] seen #{}] (if-let [x (peek todo)] (if (seen x) (recur (pop todo) seen) (recur (into (pop todo) (get-in s [:parents x])) (conj seen x))) seen)))
(defn heads [s] (concat (vals (:canon s)) (map :v (vals (:branches s)))))
(defn protected? [s v] (some #(contains? (history s %) v) (heads s)))
(defn fail [s why] (update s :bad (fnil conj []) why))
(defn need [s v why] (if (protected? s v) s (fail s [why v])))
(defn open? [s h] (and h (not (get-in s [:holders h :sealed]))))
(defn enter [s h op] (update-in s [:holders h :ops] (fnil conj #{}) op))
(defn leave [s h op] (update-in s [:holders h :ops] disj op))
(defn branch [s h v] (let [[b s] (fresh (need s v :branch-at-unprotected))] (-> s (assoc-in [:branches b] {:v v :h h}))))
(defn version [s parents] (let [[v s] (fresh s)] [v (assoc-in s [:parents v] (set parents))]))
(defn commit [s w m] ; every commit of a store map: the new version has the old one in its history, unless a world begins elsewhere
  (let [old (get-in s [:worlds w :map])]
    (reduce (fn [s sid] (if (or (nil? (old sid)) (contains? (history s (:v (m sid))) (:v (old sid)))) s (fail s [:lost-update w sid])))
            (assoc-in s [:worlds w :map] m) (keys m))))
(defn init []
  (let [s {:n 10 :parents {0 #{} 1 #{}} :canon {:x 0 :y 1} :branches {} :ops {} :results [] :sets {} :budget {:fork 3 :write 4 :land 3 :retain 2 :prepare 2 :app 2 :pub 2 :err 1 :close 9}}]
    (assoc s :worlds {:root {:map {:x {:id :ex :v 0} :y {:id :ey :v 1}} :holder :hroot :root? true}} :holders {:hroot {:anchor :root :children #{} :ops #{}}})))
(defn init2 [] ; two forks that wrote, and a retained change set of the first
  (let [ex {:id :ex :v 0} ey {:id :ey :v 1} x2 {:id :x2 :v 2} y3 {:id :y3 :v 3} x4 {:id :x4 :v 4} base {:x ex :y ey}]
    (-> (init) (update :parents merge {2 #{0} 3 #{1} 4 #{0}})
        (assoc :branches {:b2 {:v 2 :h :ha} :b3 {:v 3 :h :ha} :b4 {:v 4 :h :hb} :b5 {:v 2 :h :hr} :b6 {:v 3 :h :hr}} :sets {:hr {:x {:before ex :after x2} :y {:before ey :after y3}}})
        (update :worlds assoc :a {:map {:x x2 :y y3} :base base :holder :ha :owner :root} :b {:map {:x x4 :y ey} :base base :holder :hb :owner :root})
        (update :holders assoc :ha {:anchor :a :parent :hroot :children #{} :ops #{}} :hb {:anchor :b :parent :hroot :children #{} :ops #{}} :hr {:host true :children #{} :ops #{}})
        (update-in [:holders :hroot :children] into [:ha :hb]))))
(def counts (java.util.concurrent.ConcurrentHashMap.))
(defn tally! [s0 s k] (when (and (nil? *bug*) (not (identical? s0 s))) (.merge counts k 1 (reify java.util.function.BiFunction (apply [_ a b] (+ a b))))) s)
(defn spend [s k] (update-in s [:budget k] dec))
(defn has [s k] (pos? (get-in s [:budget k])))
(defn live [s] (for [[w x] (:worlds s) :when (not (or (:released x) (:complete x)))] w))
(defn hold [s w] (get-in s [:worlds w :holder]))
(defn change-set [s w] (let [{:keys [base map]} (get-in s [:worlds w])] (when base (into {} (for [sid sids :when (not= (:id (base sid)) (:id (map sid)))] [sid {:before (base sid) :after (map sid)}])))))
(defn start [s op] (let [[i s] (fresh s)] (reduce (fn [s h] (enter s h i)) (assoc-in s [:ops i] op) (:in op))))
(defn finish [s i] (reduce (fn [s h] (leave s h i)) (update s :ops dissoc i) (distinct (get-in s [:ops i :in]))))
(defn ends [cs] (distinct (mapcat (fn [[_ {:keys [before after]}]] [(:v before) (:v after)]) cs)))
(defn afters [cs] (distinct (map (comp :v :after val) cs)))
(defn completes? [s w] (and (get-in s [:worlds w :released]) (every? (fn [[_ x]] (or (not= w (:owner x)) (:complete x))) (:worlds s))))
(defn release [s w] (reduce release (assoc-in s [:worlds w :released] true) (for [[c x] (:worlds s) :when (and (= w (:owner x)) (not (:released x)))] c)))
(defn step-op [s i]
  (let [{:keys [kind pc todo w sid e cs h] :as op} (get-in s [:ops i])
        set-op (fn [s m] (update-in s [:ops i] merge m))]
    (case kind
      :write (case pc
               0 (let [s (need s (:v e) :write-input) [b s] (fresh s)] (-> s (need (:v e) :branch) (assoc-in [:branches b] {:v (:v e) :h h}) (set-op {:pc 1 :b b})))
               1 (let [[v s] (version s (if (= *bug* :history-dropped) [] [(:v e)]))] (-> s (assoc-in [:branches (:b op) :v] v) (update :results conj {:w w :sid sid :e e :v v}) (finish i))))
      :land (cond (and (= *bug* :branch-after-commit) (not (:done op)))
                  (let [m (get-in s [:worlds w :map])] (if (every? (fn [[sid c]] (= (:id (m sid)) (:id (:before c)))) cs)
                                                         (-> s (commit w (reduce-kv (fn [m sid c] (assoc m sid (:after c))) m cs)) (set-op {:done true})) (finish s i)))
                  (seq todo) (-> s (branch h (first todo)) (set-op {:todo (rest todo)}))
                  (:done op) (finish s i)
                  :else (let [m (get-in s [:worlds w :map])]
                          (cond-> (finish s i)
                            (or (= *bug* :no-compare) (every? (fn [[sid c]] (= (:id (m sid)) (:id (:before c)))) cs))
                            (-> (commit w (reduce-kv (fn [m sid c] (assoc m sid (:after c))) m cs)) (as-> z (tally! nil z :landed))))))
      :retain (if (seq todo) (-> s (branch h (first todo)) (set-op {:todo (rest todo)})) (-> (finish s i) (assoc-in [:sets h] cs)))
      :prepare (if-let [[sid t c] (first (:merge op))]
                 (let [s (reduce #(need %1 %2 :prepare-input) s [(:v t) (:v (:after c))]) [v s] (version s [(:v t) (:v (:after c))]) [id s] (fresh s) [b s] (fresh s)]
                   (-> s (assoc-in [:branches b] {:v v :h h}) (set-op {:merge (rest (:merge op)) :cs (assoc cs sid {:before t :after {:id id :v v}})
                                                                        :todo todo})))
                 (if (and (seq todo) (not= *bug* :prepare-unprotected)) (-> s (branch h (first todo)) (set-op {:todo (rest todo)})) (-> (finish s i) (assoc-in [:sets h] cs) (as-> z (tally! nil z :prepared))))))))
(defn new-host [s] (let [[h s] (fresh s)] [h (assoc-in s [:holders h] {:host true :children #{} :ops #{}})]))
(defn removable? [s h] (let [{:keys [sealed anchor ops children deleted]} (get-in s [:holders h])]
                         (and sealed (not deleted)
                              (or (#{:no-world :no-world-no-children} *bug*) (nil? anchor) (get-in s [:worlds anchor :complete]))
                              (or (= *bug* :no-ops) (empty? ops)) (or (#{:no-children :no-world-no-children} *bug*) (empty? children)))))
(defn moves [s]
  (vector
   (for [w (live s) :when (and (has s :fork) (open? s (hold s w))) kind [:anchor :copy :foreign]]
     (fn [] (let [[c s] (fresh (spend s :fork)) x (get-in s [:worlds w]) [h s] (fresh s) p (:holder x)
                  s (update s :results into (for [r (:results s) :when (= w (:w r))] (assoc r :w c)))]
              (case kind
                :anchor (-> s (assoc-in [:worlds c] {:map (:map x) :base (:map x) :holder h :owner w}) (assoc-in [:holders h] {:anchor c :parent p :children #{} :ops #{}}) (update-in [:holders p :children] conj h))
                :copy (assoc-in s [:worlds c] {:map (:map x) :base (:base x) :holder p :owner w :unanchored (:root? x)})
                :foreign (assoc-in s [:worlds c] {:map (:map x) :base (:base x) :holder p :owner :root :unanchored (:root? x)})))))
   (for [w (live s) :when (and (has s :write) (not= w :root) (or (= *bug* :no-admission) (open? s (hold s w)))) sid sids]
     (fn [] (start (spend s :write) {:kind :write :pc 0 :w w :sid sid :h (hold s w) :e (get-in s [:worlds w :map sid]) :in [(hold s w)]})))
   (for [i (keys (:ops s))] (fn [] (step-op s i)))
   (for [[i o] (:ops s) :when (and (has s :err) (#{:land :retain :prepare} (:kind o)))] (fn [] (finish (spend s :err) i)))
   (for [r (:results s) :let [{:keys [w sid e v]} r] :when (not (get-in s [:worlds w :complete]))]
     (fn [] (let [s (update s :results #(vec (remove #{r} %))) m (get-in s [:worlds w :map]) [id s] (fresh s)]
              (cond-> s (or (= *bug* :no-compare) (= (:id e) (:id (m sid)))) (-> (commit w (assoc m sid {:id id :v v})) (as-> z (tally! nil z :written)))))))
   (for [src (live s) t (live s) :let [cs (change-set s src)] :when (and (seq cs) (has s :land) (not= t src :root) (not= t :root) (not (get-in s [:worlds t :root?])) (open? s (hold s src)) (open? s (hold s t)))]
     (fn [] (start (spend s :land) {:kind :land :w t :h (hold s t) :cs cs :todo (map (comp :v :after val) cs) :in (if (= *bug* :no-source-admission) [(hold s t)] [(hold s t) (hold s src)])})))
   (for [src (live s) :let [cs (change-set s src)] :when (and (seq cs) (has s :retain) (open? s (hold s src)))]
     (fn [] (let [[h s] (new-host (spend s :retain))] (start s {:kind :retain :h h :cs cs :todo (afters cs) :in [(hold s src) h]}))))
   (for [[r cs] (:sets s) t (live s) :when (and (open? s r) (open? s (hold s t)))
         [kind ok] [[:land (and (has s :land) (not= t :root))] [:prepare (has s :prepare)]] :when ok]
     (fn [] (if (= kind :land)
              (start (spend s :land) {:kind :land :w t :h (hold s t) :cs cs :todo (map (comp :v :after val) cs) :in [(hold s t) r]})
              (let [[h s] (new-host (spend s :prepare)) m (get-in s [:worlds t :map]) moved (filter (fn [[sid c]] (not= (:id (m sid)) (:id (:before c)))) cs)]
                (start s {:kind :prepare :h h :cs cs :merge (for [[sid c] moved] [sid (m sid) c]) :todo (afters (apply dissoc cs (keys moved))) :in [r (hold s t) h]})))))
   (for [[r cs] (:sets s) :when (and (has s :pub) (open? s r)) [sid c] cs]
     (fn [] (let [s (spend s :pub) head (get-in s [:canon sid]) s (need s (:v (:after c)) :publish)
                  ok (if (= *bug* :publish-any-head) true (= head (:v (:before c))))]
              (if ok (let [a (:v (:after c)) s (if (contains? (history s a) head) s (fail s [:canonical-history-lost sid]))] (tally! nil (assoc-in s [:canon sid] a) :published)) (tally! nil s :publish-refused)))))
   (when (and (some #{:root} (live s)) (some (fn [sid] (not= (get-in s [:canon sid]) (get-in s [:worlds :root :map sid :v]))) sids))
     [(fn [] (reduce (fn [s sid] (if (= (get-in s [:canon sid]) (get-in s [:worlds :root :map sid :v])) s (let [[id s] (fresh s)] (commit s :root (assoc (get-in s [:worlds :root :map]) sid {:id id :v (get-in s [:canon sid])}))))) s sids))])
   (when (has s :app) (for [sid sids] (fn [] (let [[v s] (version (spend s :app) [(get-in s [:canon sid])])] (assoc-in s [:canon sid] v)))))
   (for [[h x] (:holders s) :when (and (has s :close) (not (:sealed x)))]
     (fn [] (cond-> (assoc-in (spend s :close) [:holders h :sealed] true) (:anchor x) (release (:anchor x)))))
   (for [w (keys (:worlds s)) :when (and (completes? s w) (not (get-in s [:worlds w :complete])))]
     (fn [] (-> s (assoc-in [:worlds w :complete] true) (update :results #(vec (remove (fn [r] (= w (:w r))) %))))))
   (for [[h x] (:holders s) :when (and (:anchor x) (not (:sealed x)) (get-in s [:worlds (:anchor x) :complete]))] (fn [] (assoc-in s [:holders h :sealed] true)))
   (for [h (keys (:holders s)) :when (removable? s h)]
     (fn [] (if-let [b (first (for [[b x] (:branches s) :when (= h (:h x))] b))] (update s :branches dissoc b)
                (cond-> (assoc-in s [:holders h :deleted] true) (get-in s [:holders h :parent]) (update-in [:holders (get-in s [:holders h :parent]) :children] disj h)))))))
(defn check [s]
  (as-> s s
    (reduce (fn [s [w x]] (if (or (:complete x) (not (open? s (:holder x)))) s (reduce (fn [s [sid e]] (need s (:v e) [:entry w sid])) s (:map x)))) s (:worlds s))
    (reduce (fn [s [h cs]] (if (open? s h) (reduce #(need %1 %2 [:retained h]) s (ends cs)) s)) s (:sets s))
    (reduce (fn [s [_ b]] (if (get-in s [:holders (:h b) :deleted]) (fail s [:branch-of-deleted-holder]) s)) s (:branches s))))
(defn run [seed n]
  (let [r (java.util.Random. seed)]
    (loop [s (if (even? seed) (init) (init2)) i 0 end? false]
      (if (:bad s) [i (:bad s)]
          (let [gs (vec (keep #(not-empty (vec %)) (moves s)))]
            (cond (> i 400) [:long nil]
                  (and (>= i n) (not end?)) (recur (reduce (fn [s h] (cond-> (assoc-in s [:holders h :sealed] true) (get-in s [:holders h :anchor]) (release (get-in s [:holders h :anchor])))) (assoc s :budget (zipmap (keys (:budget s)) (repeat 0))) (keys (:holders s))) (inc i) true)
                  (empty? gs) (if end? (when (or (seq (:branches s)) (seq (:ops s))) [:left (count (:branches s))]) (recur s n false))
                  :else (recur (check (let [ms (nth gs (.nextInt r (count gs)))] ((nth ms (.nextInt r (count ms)))))) (inc i) end?)))))))
(defn -main [n]
  (doseq [b [nil :no-compare :no-admission :no-world :no-ops :no-children :no-world-no-children :branch-after-commit :no-source-admission :prepare-unprotected :publish-any-head :history-dropped]]
    (let [t (System/currentTimeMillis) n (if (= b :no-world) (quot n 4) n) parts 4
          rs (mapcat deref (doall (for [p (range parts)] (future (binding [*bug* b] (doall (take 3 (keep #(when-let [x (run % (+ 20 (mod % 50)))] [% x]) (range p n parts)))))))))]
      (println "RES" (or b "the rules") (if b (if-let [f (first (sort-by first rs))] ["caught, seed" f] "NOT CAUGHT") [n "runs" (count rs) "failures" (take 2 rs)]) (- (System/currentTimeMillis) t) "ms")))
  (println "RES steps" (into (sorted-map) counts)))
