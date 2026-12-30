;; World stores (docs/engine-spec.md, section 9) as a pure transition system: random
;; interleavings, invariants after every step, and errors to put in (`*bug*`).
;; :no-world is expected not to be caught: V10.1 is there for the host's actions.
;; Run: clojure -J-Xmx1200m -M -e '(load-file "docs/history/world-stores-model.clj") (model/-main 60000) (shutdown-agents)'
(ns model)

(def ^:dynamic *bug* nil)
(def bugs [:no-compare :compare-version :drop-unrelated :no-unique :refresh-no-compare :no-admission :no-ops :no-children
           :no-world-no-children :branch-after-commit :no-source-admission :restore-unprotected :prepare-unprotected :unchanged-unprotected
           :publish-any-head :history-dropped :construction-abandoned :child-after-fork :no-world])
(def counts (java.util.concurrent.ConcurrentHashMap.))
(defn tally [s k] (when-not *bug* (.merge counts k 1 (reify java.util.function.BiFunction (apply [_ a b] (+ a b))))) s)
(defn fail [s & why] (update s :bad (fnil conj []) (vec why)))
(defn fresh [s] [(:n s) (update s :n inc)])

;; stores: `:hist` has the history of each version, `:canon` the head of each canonical branch, `:branches` the private ones
(defn protected? [s v] (let [hist (:hist s) in? #(contains? (hist %) v)] (or (some in? (vals (:canon s))) (some #(in? (:v %)) (vals (:branches s))))))
(defn need [s v & why] (if (protected? s v) s (apply fail s v why)))
(defn version [s parents] (let [[v s] (fresh s)] [v (assoc-in s [:hist v] (reduce into #{v} (map (:hist s) parents)))]))
(defn branch [s h v] (let [[b s] (fresh (need s v :branch))] [b (assoc-in s [:branches b] {:v v :h h})]))

;; worlds {:map :base :holder :owner :released :complete}, entries {:id :reg :origin :v}, holders {:anchor :parent :children :ops :sealed :deleted}
(defn store-map [s w] (get-in s [:worlds w :map]))
(defn hold [s w] (get-in s [:worlds w :holder]))
(defn open? [s h] (and h (not (get-in s [:holders h :sealed]))))
(defn admits? [s h] (or (= *bug* :no-admission) (open? s h)))
(defn live [s] (for [[w x] (:worlds s) :when (not (or (:released x) (:complete x)))] w))
(defn seal [s h] (assoc-in s [:holders h :sealed] true))
(defn release [s w] (reduce release (assoc-in s [:worlds w :released] true) (for [[c x] (:worlds s) :when (and (= w (:owner x)) (not (:released x)))] c)))
(defn completes? [s w] (and (get-in s [:worlds w :released]) (not-any? (fn [[_ x]] (and (= w (:owner x)) (not (:complete x)))) (:worlds s))))
(defn close [s h] (let [a (get-in s [:holders h :anchor])] (cond-> (seal s h) a (release a))))
(defn unique? [m] (apply distinct? nil (map :reg (vals m))))

(defn commit "one commit of a store map; `expected` are the entries it relies on, `new` those it sets" [s w expected new]
  (let [old (store-map s w) m (cond-> (merge old new) (= *bug* :drop-unrelated) (select-keys (keys new)))]
    (as-> (assoc-in s [:worlds w :map] m) s
      (reduce (fn [s [sid e]] (if (= (:id e) (:id (old sid))) s (fail s :not-the-expected-entry w sid))) s expected)
      (reduce (fn [s [sid e]] (cond (nil? (m sid)) (fail s :entry-lost w sid)
                                    (contains? (get-in s [:hist (:v (m sid))]) (:v e)) s
                                    :else (fail s :lost-update w sid))) s old)
      (if (unique? m) s (fail s :two-names-for-a-branch w)))))
(defn same? [a b] (case *bug* :no-compare true :compare-version (= (:v a) (:v b)) (= (:id a) (:id b))))

;; change sets {sid {:before :after}}; an unchanged entry has before = after
(defn change-set [s w] (when-let [base (get-in s [:worlds w :base])] (into {} (for [[sid e] (store-map s w) :when (not= (:id e) (:id (base sid)))] [sid {:before (base sid) :after e}]))))
(defn news [cs] (update-vals cs :after))
(defn afters [cs] (distinct (for [[_ {:keys [before after]}] cs :when (not (and (= *bug* :unchanged-unprotected) (= before after)))] (:v after))))
(defn versions [cs] (distinct (mapcat (fn [[_ {:keys [before after]}]] (cond-> [(:v after)] before (conj (:v before)))) cs)))

;; operations: admitted to every holder in `:in`, a step at a time
(defn start [s op] (let [[i s] (fresh s) op (update op :in distinct)] (reduce (fn [s h] (update-in s [:holders h :ops] conj i)) (assoc-in s [:ops i] op) (:in op))))
(defn finish [s i] (reduce (fn [s h] (update-in s [:holders h :ops] disj i)) (update s :ops dissoc i) (get-in s [:ops i :in])))
(defn host-holder [s] (let [[h s] (fresh s)] [h (assoc-in s [:holders h] {:children #{} :ops #{}})]))
(defn land [s w cs]
  (let [m (store-map s w)]
    (if (and (every? (fn [[sid c]] (same? (:before c) (m sid))) cs)
             (or (= *bug* :no-unique) (unique? (merge m (news cs)))))
      [true (tally (commit s w (update-vals cs :before) (news cs)) :landed)] [false (tally s :landing-refused)])))
(defn step-op [s i]
  (let [{:keys [kind w h sid e b cs todo merges seen sids] :as op} (get-in s [:ops i])
        put (fn [s & kvs] (update s :ops update i #(apply assoc % kvs)))
        next-branch (fn [s] (-> (second (branch s h (first todo))) (put :todo (rest todo))))]
    (case kind
      :write (if-not b (let [[b s] (branch s h (:v e))] (put s :b b))
                     (let [[v s] (version s (if (= *bug* :history-dropped) [] [(:v e)])) v (if (zero? (mod v 4)) (:v e) v)] ; nothing written: the same version
                       (-> s (assoc-in [:branches b :v] v) (update :results conj {:w w :sid sid :e e :v v}) (finish i))))
      :land (cond (and (= *bug* :branch-after-commit) (not (:landed op))) (let [[ok s] (land s w cs)] (if ok (put s :landed true) (finish s i)))
                  (seq todo) (next-branch s)
                  (:landed op) (finish s i)
                  :else (finish (second (land s w cs)) i))
      :keep (cond (seq merges) (let [[sid base c both?] (first merges) s (need (need s (:v base) :target) (:v (:after c)) :source)
                                     [v s] (version s (cond-> [(:v base)] both? (conj (:v (:after c))))) [b s] (branch s h (:v base)) [id s] (fresh s)]
                                 (-> s (assoc-in [:branches b :v] v)
                                     (put :merges (rest merges) :cs (assoc cs sid {:before (when (:id base) base) :after {:id id :reg (:reg (:after c)) :origin (:origin base) :v v}}))))
                  (seq todo) (next-branch s)
                  :else (-> (finish s i) (assoc-in [:sets h] cs) (tally :kept)))
      :refresh (if-let [sid (first sids)] (put s :sids (rest sids) :seen (assoc seen sid (get-in s [:canon (:reg (e sid))])))
                       (let [m (store-map s :root) s (finish s i)]
                         (if (or (= *bug* :refresh-no-compare) (every? (fn [[sid x]] (= (:id x) (:id (m sid)))) e))
                           (let [[id s] (fresh s) new (into {} (for [[sid v] seen :when (not= v (:v (m sid)))] [sid (assoc (m sid) :id [id sid] :v v)]))] (tally (commit s :root {} new) :refreshed))
                           s)))
      :fork (let [c (:child op) x (get-in s [:worlds w]) cut (apply dissoc (:map x) (:exclude op))
                  m (reduce-kv (fn [m sid e] (if (= (:v (m sid)) (:v e)) m (assoc m sid e))) cut (:begin op)) s (finish s i)]
              (cond-> (-> s (assoc-in [:worlds c] {:map m :base m :holder h :owner w}) (assoc-in [:holders h :anchor] c)
                          (update :results into (for [r (:results s) :when (and (= w (:w r)) (contains? m (:sid r)))] (assoc r :w c))))
                (= *bug* :child-after-fork) (assoc-in [:holders h :late] (:holder x)))))))
(defn break-op "a store error, or a fork that throws or is refused" [s i]
  (let [{:keys [kind h]} (get-in s [:ops i])] (cond-> (tally (finish s i) :broken) (and (#{:keep :fork} kind) (not= *bug* :construction-abandoned)) (seal h))))

(defn resume-plan
  "V9. Project authorized checkpoints onto V11 roles and exact V12 comparisons.
   Inputs are maps of sid to [physical-key version]."
  [cut basis step includes?]
  (when (and (seq cut) (= (set (keys basis)) (set (keys step)) (set (keys cut)))
             (every? (fn [[sid [reg v]]]
                       (let [[before-key before] (basis sid) [after-key after] (step sid)]
                         (and (= reg before-key after-key)
                              (or (= before after) (includes? reg after before)))))
                     cut))
    {:guards (set (for [[sid cp] basis :when (= cp (step sid))] sid))
     :lands? (= cut basis)}))

(defn prepare-plan
  "V16. Each sid either carries an exact pair or needs a private attempt.
   Missing target entries use the canonical head without adding a before entry."
  [m cs canon requested]
  (when (and (unique? (merge m (news cs))) (every? #(contains? cs %) requested))
    (let [plan
          (for [[sid {:keys [before after] :as c}] cs
                :let [t (m sid) force? (contains? requested sid)]]
            (cond
              (and t (not= (select-keys t [:reg :origin]) (select-keys after [:reg :origin]))) :refused
              (and before (nil? t)) :refused
              (= before after) (if (or force? (not= before t)) :refused [sid :carry c])
              (nil? t) (let [head (canon (:reg after))]
                         (if (and (not force?) (= head (:origin after)))
                           [sid :carry c]
                           [sid :merge {:v head :origin head} c]))
              (and (nil? before) (not force?)) :refused
              (and (= before t) (not force?)) [sid :carry c]
              :else [sid :merge t c]))]
      (when-not (some #{:refused} plan) plan))))

(defn prepare [s r cs w h both?]
  (when-let [plan (prepare-plan (store-map s w) cs (:canon s) #{})]
    (let [carried (into {} (for [[sid k c] plan :when (= k :carry)] [sid c]))]
        (start s {:kind :keep :h h :in [r (hold s w) h] :cs carried :todo (if (= *bug* :prepare-unprotected) [] (afters carried))
                  :merges (for [[sid k t c] plan :when (= k :merge)] [sid t c both?])}))))
(defn has [s k] (pos? (get-in s [:budget k])))
(defn spend [s k] (update-in s [:budget k] dec))
(defn removable? [s h]
  (let [{:keys [sealed anchor ops children deleted]} (get-in s [:holders h]) off (case *bug* :no-world #{:w} :no-ops #{:o} :no-children #{:c} :no-world-no-children #{:w :c} #{})]
    (and sealed (not deleted) (or (off :w) (nil? anchor) (get-in s [:worlds anchor :complete])) (or (off :o) (empty? ops)) (or (off :c) (empty? children)))))
(defn moves [s]
  (vector
   (for [w (live s) :when (and (has s :fork) (open? s (hold s w))) begin (cons nil (for [[r cs] (:sets s) :when (open? s r)] [r cs]))
         exclude (cons #{} (for [sid (keys (store-map s w)) :when (not (contains? (second begin) sid))] #{sid}))]
     (fn [] (let [[c s] (fresh (spend s :fork)) [h s] (host-holder s) p (hold s w) m (store-map s w)
                  s (cond-> (assoc-in s [:holders h :parent] p) (not= *bug* :child-after-fork) (update-in [:holders p :children] conj h))
                  [_ cs] begin
                  begin (into {} (for [[sid {:keys [after]}] cs
                                       :when (= (:reg (m sid)) (:reg after))]
                                   [sid (assoc (m sid) :v (:v after) :id [h sid])]))
                  s (if (= *bug* :restore-unprotected) s (reduce (fn [s e] (second (branch s h (:v e)))) s (vals begin)))]
              (start s {:kind :fork :w w :child c :h h :begin begin :exclude exclude :in []}))))
   (for [w (live s) :when (and (has s :fork) (hold s w)) owner (distinct [w :root])]
     (fn [] (let [[c s] (fresh (spend s :fork))] (-> s (assoc-in [:worlds c] (-> (get-in s [:worlds w]) (select-keys [:map :base :holder]) (assoc :owner owner)))
                                                     (update :results into (for [r (:results s) :when (= w (:w r))] (assoc r :w c)))))))
   (for [w (live s) :when (and (has s :write) (not= w :root) (admits? s (hold s w))) [sid e] (store-map s w)]
     (fn [] (start (spend s :write) {:kind :write :w w :sid sid :h (hold s w) :e e :in [(hold s w)]})))
   (for [w (live s) sid [:p :q] :let [m (store-map s w)] :when (and (has s :register) (open? s (hold s w)) (not (m sid)) (not-any? #(= :rz (:reg %)) (vals m)))]
     (fn [] (let [[id s] (fresh (spend s :register)) v (get-in s [:canon :rz])] (commit s w {sid nil} {sid {:id id :reg :rz :origin v :v v}}))))
   (for [[i o] (:ops s) :when (not (and (= :fork (:kind o)) (get-in s [:worlds (:w o) :released])))] (fn [] (step-op s i))) ; F7: a released world refuses a fork
   (for [[i o] (:ops s) :when (or (and (has s :err) (not= :refresh (:kind o))) (and (= :fork (:kind o)) (get-in s [:worlds (:w o) :released])))] (fn [] (break-op (cond-> s (has s :err) (spend :err)) i)))
   (for [r (:results s) :let [{:keys [w sid e v]} r]]
     (fn [] (let [s (update s :results #(vec (remove #{r} %))) [id s] (fresh s)] (if (same? e ((store-map s w) sid)) (tally (commit s w {sid e} {sid (assoc e :id id :v v)}) :written) (tally s :contention)))))
   (for [src (live s) t (live s) :when (and (has s :land) (not= t src) (not= t :root) (open? s (hold s src)) (open? s (hold s t))) :let [cs (change-set s src)] :when (seq cs)]
     (fn [] (start (spend s :land) {:kind :land :w t :h (hold s t) :cs cs :todo (afters cs) :in (cond-> [(hold s t)] (not= *bug* :no-source-admission) (conj (hold s src)))})))
   (for [src (live s) :when (and (has s :keep) (open? s (hold s src))) :let [cs (change-set s src)] :when (seq cs) part [cs (into {} (take 1 cs)) :guarded]]
     (fn [] (let [[h s] (host-holder (spend s :keep)) cs (if (= part :guarded) (merge (update-vals (store-map s src) (fn [e] {:before e :after e})) cs) part)]
              (start s {:kind :keep :h h :cs cs :todo (afters cs) :in [(hold s src) h]}))))
   (for [[r cs] (:sets s) t (live s) :when (and (has s :land) (not= t :root) (open? s r) (open? s (hold s t)))]
     (fn [] (start (spend s :land) {:kind :land :w t :h (hold s t) :cs cs :todo (afters cs) :in [(hold s t) r]})))
   (for [[r cs] (:sets s) t (live s) :when (and (has s :prepare) (open? s r) (open? s (hold s t))) both? [true false]]
     (fn [] (let [[h s2] (host-holder (spend s :prepare))] (or (prepare s2 r cs t h both?) (tally s :prepare-refused)))))
   (for [[r cs] (:sets s) :when (and (has s :publish) (open? s r)) [sid {:keys [before after]}] cs :let [reg (:reg after) m (store-map s :root)]
         :when (and (or (nil? (m sid)) (= reg (:reg (m sid)))) (not-any? (fn [[k e]] (and (not= k sid) (= reg (:reg e)))) m))]
     (fn [] (let [s (need (spend s :publish) (:v after) :publish) head (get-in s [:canon reg])]
              (if (or (= *bug* :publish-any-head) (= head (if before (:v before) (:origin after))))
                (cond-> (tally (assoc-in s [:canon reg] (:v after)) :published) (not (contains? (get-in s [:hist (:v after)]) head)) (fail :canonical-history-lost reg)) (tally s :publish-refused)))))
   (for [[_ cs] (:sets s) [sid {:keys [before after]}] cs :let [m (store-map s :root) reg (:reg after) head (get-in s [:canon reg])]
         :when (and (some #{:root} (live s)) (nil? before) (nil? (m sid)) (contains? (get-in s [:hist head]) (:v after)) (not-any? #(= reg (:reg %)) (vals m)))]
     (fn [] (let [[id s] (fresh s)] (tally (commit s :root {sid nil} {sid (assoc after :id id :v head)}) :adopted))))
   (when (and (some #{:root} (live s)) (open? s :hroot) (has s :refresh)) [(fn [] (let [m (store-map s :root)] (start (spend s :refresh) {:kind :refresh :e m :sids (keys m) :seen {} :in [:hroot]})))])
   (when (has s :app) (for [reg [:rx :ry :rz]] (fn [] (let [[v s] (version (spend s :app) [(get-in s [:canon reg])])] (assoc-in s [:canon reg] v)))))
   (for [[h x] (:holders s) :when (and (not (:sealed x)) (if (:drain s) (or (= h :hroot) (contains? (:sets s) h)) (and (has s :close) (or (:anchor x) (contains? (:sets s) h)))))] (fn [] (close (cond-> s (has s :close) (spend :close)) h)))
   (for [[h x] (:holders s) :when (:late x)] (fn [] (cond-> (update-in s [:holders h] dissoc :late) (not (get-in s [:holders (:late x) :deleted])) (update-in [:holders (:late x) :children] conj h))))
   (for [w (keys (:worlds s)) :when (and (completes? s w) (not (get-in s [:worlds w :complete])))] (fn [] (-> s (assoc-in [:worlds w :complete] true) (update :results #(vec (remove (fn [r] (= w (:w r))) %))))))
   (for [[h x] (:holders s) :when (and (:anchor x) (not (:sealed x)) (get-in s [:worlds (:anchor x) :complete]))] (fn [] (seal s h)))
   (for [h (keys (:holders s)) :when (removable? s h)]
     (fn [] (if-let [b (first (for [[b x] (:branches s) :when (= h (:h x))] b))] (update s :branches dissoc b)
                (let [p (get-in s [:holders h :parent])] (cond-> (assoc-in s [:holders h :deleted] true) p (update-in [:holders p :children] disj h))))))))

(defn check [s]
  (as-> s s
    (reduce (fn [s [w x]] (if (or (:complete x) (not (open? s (:holder x)))) s (reduce (fn [s [sid e]] (need s (:v e) :entry w sid)) s (:map x)))) s (:worlds s))
    (reduce (fn [s [h cs]] (if (open? s h) (reduce #(need %1 %2 :kept h) s (versions cs)) s)) s (:sets s))
    (reduce (fn [s [_ b]] (if (get-in s [:holders (:h b) :deleted]) (fail s :branch-of-a-deleted-holder (:h b)) s)) s (:branches s))))
(def ex {:id :ex :reg :rx :origin 0 :v 0}) (def ey {:id :ey :reg :ry :origin 1 :v 1})
(defn init []
  {:n 10 :hist {0 #{0} 1 #{1} 2 #{2}} :canon {:rx 0 :ry 1 :rz 2} :branches {} :ops {} :results [] :sets {}
   :budget {:fork 4 :write 4 :register 2 :land 3 :keep 2 :prepare 2 :app 2 :publish 3 :refresh 3 :err 2 :close 5}
   :worlds {:root {:map {:x ex :y ey} :holder :hroot}} :holders {:hroot {:anchor :root :children #{} :ops #{}}}})
(defn init2 "two forks that wrote, and a change set of the first" []
  (let [x2 (assoc ex :id :x2 :v 3) y2 (assoc ey :id :y2 :v 4) x3 (assoc ex :id :x3 :v 5) base {:x ex :y ey} b (fn [v h] {:v v :h h}) h (fn [w] {:anchor w :parent :hroot :children #{} :ops #{}})]
    (-> (init) (update :hist merge {3 #{0 3} 4 #{1 4} 5 #{0 5}})
        (assoc :branches {:b1 (b 3 :ha) :b2 (b 4 :ha) :b3 (b 5 :hb) :b4 (b 3 :hs) :b5 (b 4 :hs)} :sets {:hs {:x {:before ex :after x2} :y {:before ey :after y2}}})
        (update :worlds assoc :a {:map {:x x2 :y y2} :base base :holder :ha :owner :root} :b {:map {:x x3 :y ey} :base base :holder :hb :owner :root})
        (update :holders assoc :ha (h :a) :hb (h :b) :hs {:children #{} :ops #{}}) (update-in [:holders :hroot :children] into [:ha :hb]))))
(defn init3 "a fork of a fork: it wrote x and inherited a private y" []
  (let [x4 (assoc ex :id :x4 :v 6) s (init2) a (get-in s [:worlds :a :map])]
    (-> s (assoc :sets {}) (update :holders dissoc :hs) (update :branches dissoc :b4 :b5) (assoc-in [:hist 6] #{0 3 6}) (assoc-in [:branches :b6] {:v 6 :h :hc})
        (assoc-in [:worlds :c] {:map (assoc a :x x4) :base a :holder :hc :owner :a}) (assoc-in [:holders :hc] {:anchor :c :parent :ha :children #{} :ops #{}}) (update-in [:holders :ha :children] conj :hc))))
(defn run "n random steps, then the host closes the root and its change sets, and everything has to end" [seed n]
  (let [r (java.util.Random. seed) pick (fn [v] (nth v (.nextInt r (count v))))]
    (loop [s (case (mod seed 3) 0 (init) 1 (init2) (init3)) i 0]
      (cond (:bad s) [i (:bad s)]
            (> i 600) [:too-long]
            (and (>= i n) (not (:drain s))) (recur (assoc s :drain true :budget (update-vals (:budget s) (constantly 0))) i)
            :else (if-let [gs (seq (keep #(not-empty (vec %)) (moves s)))] (recur (check ((pick (pick (vec gs))))) (inc i))
                          (cond (not (:drain s)) (recur s n)
                                (every? :deleted (vals (:holders s))) (when (seq (:branches s)) [:branches-left])
                                :else [:not-ended (vec (for [[h x] (:holders s) :when (not (:deleted x))] h))]))))))
(defn trial [bug n]
  (let [t (System/currentTimeMillis) parts 4 found (atom nil)
        rs (doall (for [p (range parts)] (future (binding [*bug* bug] (doseq [seed (range p n parts) :while (nil? @found)] (when-let [x (run seed (+ 20 (mod seed 60)))] (compare-and-set! found nil [seed x])))))))]
    (run! deref rs)
    (println "RES" (or bug "the rules") (if-let [f @found] ["violated, seed" f] ["no violation in" n]) (- (System/currentTimeMillis) t) "ms")))
(defn -main [n] (trial nil n) (println "RES steps" (into (sorted-map) counts)) (run! #(trial % (case % :no-world (quot n 4) (:branch-after-commit :child-after-fork) (* 4 n) n)) bugs))
