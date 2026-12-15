(ns org.replikativ.spindel.testing.verify
  "Reference Rule R (§3): `live(W)` by a full trace from the §3.1 roots over
   the §3.2 edges, compared after every commit with what the engine's
   retention counts kept."
  (:require #?(:clj [clojure.test :as ct])
            #?(:clj [clojure.pprint :as pprint])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.host :as hs]
            [org.replikativ.spindel.impl.rows :as rw #?@(:clj [:refer [acount anth aput!]])])
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.rows :refer [acount anth aput!]])))

(defn- t [^objects row] (long (aget row rw/TYPE)))
(defn- f [^objects row i] (aget row (int i)))

(defn- rows [w] (hs/mvals (f w rw/W-REG)))

#?(:clj (def ^:private objects-class (Class/forName "[Ljava.lang.Object;")))

(defn- row-array? [x]
  #?(:clj (instance? objects-class x)
     :cljs (array? x)))

(def ^:dynamic *reg* nil)

(defn- canon
  "M5: the world's current row for a reference (copies are registered by ID)."
  [x]
  (if (and *reg* (row-array? x))
    (or (hs/mget *reg* (f x rw/ID)) x)
    x))

(defn- canon-in
  "`canon` for the projection of world `w` (`reg-map` its registry): a row of
   another family, whose ID can collide with one of `w`'s, is reported, never
   replaced by `w`'s row of that ID. A fork's ancestor rows are of its family."
  [w reg-map x]
  (when (row-array? x)
    (let [e (rw/stamp x)]
      (when-not (and (instance? #?(:clj org.replikativ.spindel.impl.rows.Epoch :cljs rw/Epoch) e)
                     (identical? (rw/epoch-family e) (f w rw/W-FAMILY)))
        (throw (ex-info "projection: a row of another family"
                        {:verify/foreign-row (f x rw/ID) :world (f w rw/ID)})))))
  (binding [*reg* reg-map] (canon x)))

(defn- current-or-predecessor
  "§3.2 (Z#1): C.run if current, or if C needs a run and C.run is not done."
  [c]
  (when-let [r (canon (f c rw/C-RUN))]
    (let [current? (== (long (f r rw/R-EPOCH)) (long (f c rw/C-EPOCH)))
          done? (== rw/ACT-DONE (long (f r rw/R-ACT)))]
      (when (or current? (not done?)) r))))

(defn- run-scope-or-parent
  "§3.2 run -> its run scope -> that scope's parent. The engine materializes
   a run scope on first use (`run-scope!`); every run has one in the spec and
   the model, with the task's owner scope as parent (Z#26). An
   unmaterialized run scope owns nothing, so it stands for its parent: the
   owner scope of the run's task, or none."
  [r]
  (or (f r rw/R-SROW)
      (let [x (canon (f r rw/R-OF))]
        (when (== rw/T-TASK (t x))
          (let [o (canon (f x rw/OWNER))]
            (when (and (row-array? o) (== rw/T-SCOPE (t o))) o))))))

;; MVCC: a reference may name another world's live row; its fields are read
;; through the world's own row (`canon`), never from the reference itself.
(defn- router-t
  "R's T reference: a row, or a weak reference to one (a terminal R)."
  [t]
  (if #?(:clj (instance? java.lang.ref.WeakReference t) :cljs (and (exists? js/WeakRef) (instance? js/WeakRef t)))
    (hs/deref-weak t)
    t))

(defn- successors* [row]
  (condp == (t row)
    rw/T-COMP (when-not (f row rw/C-IDLE)
                (concat (some-> (current-or-predecessor row) list)
                        (f row rw/C-INS)
                        (f row rw/C-BASIS)
                        (f row rw/C-ADOPT)
                        (vals (f row rw/C-ADOPT-K))     ; the keyed part (Z#82)
                        (map #(f (canon %) rw/E-DEBTOR) (f row rw/C-ADOPT-BASE))))
    rw/T-RUN (when-not (== rw/ACT-DONE (long (f row rw/R-ACT)))
               (concat [(f row rw/R-OF)]
                       (some-> (f row rw/R-ACTV) list)
                       (some-> (run-scope-or-parent row) list)
                       (f row rw/R-RES)))
    rw/T-ACT (let [x (canon (f (canon (f row rw/A-RUN)) rw/R-OF))]
               (concat (when (== rw/T-COMP (t x))
                         (filter #(identical? row (canon (f (canon %) rw/E-ACT))) (f x rw/C-INS)))
                       (filter #(and % (== rw/EK-WAIT (long (f (canon %) rw/E-KIND)))) (f row rw/A-MEMBERS))))
    rw/T-SCOPE (concat (some-> (f row rw/S-PARENT) list)
                       (keep #(f (canon %) rw/K-RUN) (hs/mvals (f row rw/S-TASKS)))
                       ;; §4.3: a pending close obligation retains its router
                       (vals (f row rw/S-OBLIG)))
    ;; a router's worker retains it while the obligation is registered (the
    ;; only registration of a computation's router)
    rw/T-TASK (concat (some-> (f row rw/K-RUN) list)
                      (some->> (f row rw/K-ROUTER) (hs/mget *reg*) list))
    rw/T-EDGE [(f row rw/E-DEBTOR)]
    ;; R -> its control and topic streams and pending replies (until the
    ;; transition), and T (until R is removed)
    rw/T-ROUTER (concat (some-> (f row rw/RT-CTL) list)
                        (f row rw/RT-STREAMS)
                        (f row rw/RT-PENDING)
                        ;; a counted edge, held weakly once R is terminal
                        (some-> (f row rw/RT-T) router-t list))
    nil))

(defn- successors [row] (map canon (successors* row)))

(defn- savepoint-roots
  "§3.1 roots 5 and 6. A publication whose savepoint edge is armed (root 6)
   and an unborn instance's `pending-activation` (root 5) retain that edge,
   and the edge's debtor is the parked run's body entity (§2, savepoint
   edges). The engine represents the edge as a wait on a savepoint resource
   owned by the run: this world's own armed ones (`W-ARMED`; a fork's
   inherited ones are dormant and its `pubs` start empty, §8.1), and the one
   `W-PENDING-ACT` names (inherited, dormant). A publication's handle is not
   tracked by the engine: one dropped while pending abandons its run (S7) as
   a later item, so until then its savepoint stays a root."
  [w]
  (let [sp? (fn [z] (and (= :savepoint (f z rw/Z-KIND)) (== rw/Z-ARMED (long (f z rw/Z-PHASE)))))
        entity (fn [z] (some-> (canon (f z rw/OWNER)) (f rw/R-OF) canon))
        own (filter sp? (map canon (some-> (f w rw/W-ARMED) hs/oset-vals)))
        pending (when-some [zid (f w rw/W-PENDING-ACT)]
                  (filter #(and (== (long zid) (long (f % rw/ID))) (sp? %))
                          (map canon (concat (some-> (f w rw/W-ARMED) hs/oset-vals) (f w rw/W-DORMANT)))))]
    (keep entity (concat own pending))))

;; §3.1 roots 6 and 5 as `projection` reports them, by resource id: this world's own armed savepoints
;; (`W-ARMED`) and the pending activation when it names an armed savepoint (`W-PENDING-ACT`). The model
;; projects its armed own publications (`armed-pub`) and its `pending-act` the same way.
(defn- savepoint-root-ids [w]
  (binding [*reg* (f w rw/W-REG)]
    (let [sp? (fn [z] (and (= :savepoint (f z rw/Z-KIND)) (== rw/Z-ARMED (long (f z rw/Z-PHASE)))))
          armed (map canon (some-> (f w rw/W-ARMED) hs/oset-vals))]
      [(into (sorted-set) (comp (filter sp?) (map #(f % rw/ID))) armed)
       (when-some [zid (f w rw/W-PENDING-ACT)]
         (when (some #(and (== (long zid) (long (f % rw/ID))) (sp? %))
                     (concat armed (map canon (f w rw/W-DORMANT))))
           zid))])))

(declare live* held?)

(defn live
  "The least set containing the roots and closed under `successors`."
  [w]
  (binding [*reg* (f w rw/W-REG)]
    (live* w)))

(defn- roots* [w reg]
  (map canon (concat [(f w rw/W-ROOT)]
                      ;; open explicit scopes (§3.1)
                     (filter #(and (== rw/T-SCOPE (t %)) (= :explicit (f % rw/S-KIND)) (f % rw/S-OPEN)) reg)
                     (map first (vals (f w rw/W-PINS)))
                     (savepoint-roots w)
                     ;; §4.3: a router its `Router` values hold (an allowance)
                     (filter #(and (== rw/T-ROUTER (t %)) (held? w %)) reg)
                      ;; observe edges, and host awaits (pending host promises)
                     (filter #(and (== rw/T-EDGE (t %))
                                   (let [k (long (f % rw/E-KIND))]
                                     (or (== k rw/EK-OBSERVE)
                                         (and (== k rw/EK-WAIT) (engine/host-cred? (f % rw/E-CRED))))))
                             reg))))

(defn- live* [w]
  (let [roots (roots* w (rows w))
        seen (hs/imap)]
    (loop [todo (vec roots)]
      (when-let [x (peek todo)]
        (let [todo (pop todo)]
          (if (hs/mget seen x)
            (recur todo)
            (do (hs/mput! seen x true)
                (recur (into todo (remove nil?) (successors x))))))))
    seen))

(defn- row-id [x] (when (row-array? x) (f x rw/ID)))

(defn retention-graph
  "§3.2 as data, for comparing a Rule R mechanism's own account of who
   retains what (`retention-violations`): `:succ` maps the ID of every
   registered row to the IDs of its successors, `:roots` holds the IDs of the
   §3.1 roots, `:type` each row's type and `:of` each run's body entity."
  [w]
  (binding [*reg* (f w rw/W-REG)]
    (let [reg (rows w)]
      {:succ (into {} (map (fn [x] [(row-id x) (into #{} (keep row-id) (successors x))])) reg)
       :roots (into #{} (keep row-id) (roots* w reg))
       :type (into {} (map (fn [x] [(row-id x) (t x)])) reg)
       :of (into {} (keep (fn [x] (when (== rw/T-RUN (t x)) [(row-id x) (row-id (canon (f x rw/R-OF)))]))) reg)})))

(defn collapse
  "Projects a retention graph onto representatives. `keep?` is an ID
   predicate or a set of row types. `rep` maps an ID to the
   ID that stands for it (identity by default; `:merge-runs` maps every run
   to its body entity, which a counting mechanism attributes its references
   to); `keep?` (on representatives) selects the rows kept, and the others
   are passed through: u -> v when a §3.2 path leads from u to v whose inner
   rows are not kept. The roots become a holder of their own, `:root`.
   Self-edges are dropped."
  ([g keep?] (collapse g keep? identity))
  ([{:keys [succ roots of] :as g} keep? rep]
   (let [rep (if (= rep :merge-runs) #(get of % %) rep)
         keep? (if (set? keep?) (let [ty (:type g)] #(contains? keep? (ty %))) keep?)
         ;; successors per representative
         rsucc (reduce-kv (fn [m u vs] (update m (rep u) (fnil into #{}) (map rep vs))) {} succ)
         reach (fn [self starts]
                 (loop [todo (vec starts) seen #{} out #{}]
                   (if-let [x (peek todo)]
                     (let [todo (pop todo)]
                       (cond (seen x) (recur todo seen out)
                             (keep? x) (recur todo (conj seen x) (cond-> out (not= x self) (conj x)))
                             :else (recur (into todo (get rsucc x)) (conj seen x) out)))
                     out)))]
     (into {:root (reach :root (map rep roots))}
           (keep (fn [u] (when (keep? u) [u (reach u (get rsucc u))])))
           (keys rsucc)))))

(defn retention-violations
  "The edges on which a mechanism's retention relation `claimed` ({holder-id
   #{retained-id}}, `:root` for the roots) and the §3.2 reference, collapsed
   with the same `keep?` and `rep` (see `collapse`), disagree, as
   [holder retained :missing|:extra]. Empty sets and absent holders are
   equal."
  ([w claimed keep?] (retention-violations w claimed keep? identity))
  ([w claimed keep? rep]
   (let [ref (collapse (retention-graph w) keep? rep)
         hs (into (set (keys ref)) (keys claimed))]
     (vec (for [h (sort-by str hs)
                :let [a (get ref h #{}) b (get claimed h #{})]
                x (concat (map (fn [x] [h x :missing]) (remove b a))
                          (map (fn [x] [h x :extra]) (remove a b)))]
            x)))))

(declare violations)

(defn- bases-miscounted?
  "C-/K-BASES counts each holder's baselines on the row: the holder's
   C-ADOPT-BASE entries whose debtor it is."
  [x]
  (let [field (condp == (t x) rw/T-COMP rw/C-BASES rw/T-TASK rw/K-BASES nil)
        v (when field (f x field))]
    (when v
      (let [counts (if (map? v) (into {} (map (fn [[id [_ n]]] [id n])) v) {(row-id v) 1})]
        (some (fn [[hid n]]
                (let [h (canon (hs/mget *reg* hid))
                      held (count (filter #(= (row-id x) (row-id (canon (f (canon %) rw/E-DEBTOR))))
                                          (when h (f h rw/C-ADOPT-BASE))))]
                  (not= n held)))
              counts)))))

(defn retainer-violations
  "Lemma R of the backward search (spec §10.10): for every computation,
   task, run, scope, activation and edge of `w`, the engine's retainers
   (`core/retainers`) are exactly the rows that have it as a §3.2
   successor, plus :root for a §3.1 root. Returns the differences."
  [w]
  (binding [*reg* (f w rw/W-REG)]
    (let [{:keys [succ roots type]} (retention-graph w)
          ref (reduce-kv (fn [m u vs] (reduce (fn [m v] (update m v (fnil conj #{}) u)) m vs))
                         (into {} (map (fn [r] [r #{:root}])) roots)
                         succ)
          kinds #{rw/T-COMP rw/T-TASK rw/T-RUN rw/T-SCOPE rw/T-ACT rw/T-EDGE}]
      (vec (for [x (rows w)
                 :let [i (row-id x)]
                 :when (kinds (t x))
                 :let [rs (remove nil? (engine/retainers w x))
                       claimed (into #{} (map #(if (= % ::core/root) :root (row-id %))) rs)
                       expected (get ref i #{})]
                 :when (or (not= claimed expected) (bases-miscounted? x))]
             {:id i :type (t x) :missing (vec (remove claimed expected)) :extra (vec (remove expected claimed))
              :bases-miscounted (boolean (bases-miscounted? x))})))))

(defonce ^{:doc "Divergences `check!` found, kept until a test var ends: a throw inside
   a body's commit becomes that body's error and could pass unnoticed, so
   every test var also fails on a non-empty list (the :end-test-var report
   below)."} failures (atom []))

(defn- check! [what w v]
  (when (seq v)
    (let [data {:spindel/verify what :world (f w rw/ID) :violations (vec (take 8 v))}]
      (swap! failures conj data)
      (throw (ex-info (str "verify: " what) data)))))

;; Key by unique family rank. Hashing the Family traverses mutable world
;; registries and retaining it here keeps its verification history alive.
(defonce ^:private checked-family-ranks (atom #{}))

;; Per test var no family stays checked across tests, and a divergence
;; recorded by `check!` fails the var it happened in; one raised on a drainer
;; thread after its var ended fails the next var or, at the latest, its
;; namespace; one after the last namespace fails the run.
#?(:clj
   (do
     (defonce ^:private report-methods
       (into {} (map (fn [k] [k (get-method ct/report k)])) [:begin-test-var :end-test-var :end-test-ns :summary]))

     (defn- report-failures! [where]
       (let [fs @failures]
         (when (seq fs)
           (reset! failures [])
           (ct/do-report {:type :fail
                          :message (str "verify: Rule R diverged from the reference (verify/check!, " where ")")
                          :expected [] :actual fs}))))

     (defmethod ct/report :begin-test-var [m]
       ((report-methods :begin-test-var) m)
       (reset! checked-family-ranks #{}))
     (defmethod ct/report :end-test-var [m]
       (report-failures! "in this test")
       ((report-methods :end-test-var) m))
     (defmethod ct/report :end-test-ns [m]
       (report-failures! "after this namespace's tests")
       ((report-methods :end-test-ns) m))
     (defmethod ct/report :summary [m]
       ((report-methods :summary) m)
       (let [fs @failures]
         (when (seq fs)
           (reset! failures [])
           (throw (ex-info "verify: Rule R diverged from the reference after the last test" {:failures fs})))))))

(def check-all?
  "JVM property spindel.verify.rule-r: check every world with a registry
   (`:verify?` or `:verify-rows?`)."
  #?(:clj (Boolean/getBoolean "spindel.verify.rule-r") :cljs false))

(defn check-rule-r!
  "Makes Rule R a hard failure in `w`'s family (forks and instances
   included): after every commit `violations` must be empty, and at every
   backward search's entry Lemma R must hold (`retainer-violations`); each
   throws otherwise. `w` needs a registry (`:verify?` or `:verify-rows?`).
   Returns `w`."
  [w]
  (swap! checked-family-ranks conj (:rank (f w rw/W-FAMILY)))
  w)

(defn- checked? [w]
  (or check-all? (contains? @checked-family-ranks (:rank (f w rw/W-FAMILY)))))

(reset! engine/verify-checks
        {:commit (fn [w _item]
                   (when (checked? w)
                     ;; Rule R ran to its fixpoint inside the commit: nothing
                     ;; is left for a later gate entry to act on without an item
                     (check! :queues w (cond-> []
                                         (pos? (acount (f w rw/W-RQ))) (conj {:queue :rq :n (acount (f w rw/W-RQ))})
                                         (pos? (acount (f w rw/W-PURPLE))) (conj {:queue :purple :n (acount (f w rw/W-PURPLE))})))
                     (check! :rule-r w (violations w))))
         :pass (fn [w] (when (checked? w) (check! :retainers w (retainer-violations w))))
         ;; §5: T21's wind-down found a router still running (a missed
         ;; obligation): recorded, not thrown, so the transition completes
         :sweep (fn [w rid]
                  (swap! failures conj {:spindel/verify :rule-r :world (f w rw/ID)
                                        :violations [{:router rid :running-after :wind-down}]}))})

(defn- inherited?
  "Fork = snapshot: `w` did not create `row` (it inherited it at a cut)."
  [w row]
  (not= (rw/creator row) (f w rw/ID)))

(defn- held?
  "§3.4 `held_W`: an own row with handles, or an inherited one until T21."
  [w row]
  (if (inherited? w row)
    (not (f w rw/W-T21))
    (pos? (long (f row rw/HANDLES)))))

(defn- admitted?
  "§3.4: rows kept without engine reason."
  [w row]
  (condp == (t row)
    rw/T-COMP (and (f row rw/C-IDLE) (held? w row))
    rw/T-SOURCE (held? w row)
    rw/T-TASK (and (f row rw/K-DONE) (held? w row))
    ;; a closed scope stays until its subtree is empty (Z#18)
    rw/T-SCOPE (not (f row rw/S-OPEN))
    ;; a run whose slice is still on the host stack retires at slice exit (T13)
    rw/T-RUN (boolean (f row rw/R-SLICE))
    false))

(defn- cleanup-rows
  "§3.2 cleanup table: a done run that is not retired keeps its run scope and
   that scope's subtree as storage."
  [w]
  (binding [*reg* (f w rw/W-REG)]
    (let [seen (hs/imap)]
      (loop [todo (vec (map canon
                            (mapcat #(when (and (== rw/T-RUN (t %)) (or (== rw/ACT-DONE (long (f % rw/R-ACT)))
                                                                        (seq (:regions (f % rw/R-FINS)))
                                                                        (:pending (f % rw/R-FINS))
                                                                        (:wait (f % rw/R-FINS))))
                                     ;; the run row, its scope subtree, its entity as a tombstone
                                       (concat (remove nil? [% (f % rw/R-SROW) (f % rw/R-OF)]) (f % rw/R-RES)))
                                    (rows w))))]
        (when-let [x (peek todo)]
          (let [todo (pop todo)]
            (if (hs/mget seen x)
              (recur todo)
              (do (hs/mput! seen x true)
                  (recur (into todo (when (== rw/T-SCOPE (t x)) (map canon (f x rw/S-CHILDREN))))))))))
      seen)))

(defn violations
  "Rows the engine keeps that the reference does not, and non-idle
   computations outside live (§3.3 normalization)."
  [w]
  (let [lv (live w)
        _ (doseq [row (hs/mkeys (cleanup-rows w))] (hs/mput! lv row true))]
    (into
     (vec (for [row (rows w)
                :when (not (hs/mget lv row))
                :when (not (admitted? w row))]
            {:type (t row) :id (f row rw/ID)
             :idle (when (== rw/T-COMP (t row)) (f row rw/C-IDLE))}))
     (concat
      ;; the reverse: a row the reference retains that the engine removed
      (let [reg (f w rw/W-REG)]
        (for [row (hs/mkeys lv)
              :when (row-array? row)
              :when (not (hs/mget reg (f row rw/ID)))]
          {:type (t row) :id (f row rw/ID) :removed true}))
      ;; fork = snapshot: an inherited computation, task or source visible
      ;; at the cut stays until T21
      (when-not (or (f w rw/W-T21) (f w rw/W-FINISHED))
        (let [reg (f w rw/W-REG)]
          (for [id (sort (f w rw/W-CUT))
                :when (not (hs/mget reg id))]
            {:id id :inherited-removed true})))
      ;; §3.3 step 2 (W#6, X#5, Z#23, Z#25): a surviving task, source or
      ;; computation never names a removed computation as its owner (I1)
      (let [reg (f w rw/W-REG)]
        (for [row (rows w)
              :when (#{rw/T-TASK rw/T-SOURCE rw/T-COMP} (t row))
              :let [o (f row rw/OWNER)]
              :when (and (row-array? o) (== rw/T-COMP (t o)))
              :when (not (hs/mget reg (f o rw/ID)))]
          {:type (t row) :id (f row rw/ID) :dangling-owner (f o rw/ID)}))))))

(defn- basis-rows
  "C's basis as the model sees it: without the rows its run rejected (Z#83),
   which belong to the adoption basis until T12 or the next cut removes them."
  [c]
  (let [rej (set (map #(f (canon %) rw/ID) (f c rw/C-REJ)))]
    (remove #(rej (f (canon %) rw/ID)) (f c rw/C-BASIS))))

(defn- adoption-rows
  "C's adoption basis: the positional list, the keyed map's rows and the
   rejected basis rows (Z#83)."
  [c]
  (concat (f c rw/C-ADOPT) (vals (f c rw/C-ADOPT-K)) (f c rw/C-REJ)))

(defn key-violations
  "Z#82, Z#83: within a computation's basis a creation key occurs at most
   once, and within its adoption basis at most once; a row is in at most one
   of the two, once; a keyed map entry is under its row's key. A rejected
   predecessor and its replacement may share a key across the two. The rows
   the run rejected are basis rows until they leave it. The keyed prefix kept
   by a restart from the body (T11) indexes basis rows under their keys. Both
   end with the run that completes. Physically, `C-BASIS` holds a row once,
   rejected or not: one reference each."
  [w]
  (binding [*reg* (f w rw/W-REG)]
    (let [key-of #(f (canon %) rw/KEY)
          id-of #(f (canon %) rw/ID)]
      (vec (for [c (rows w)
                 :when (== rw/T-COMP (t c))
                 :let [basis (basis-rows c) adoption (adoption-rows c)
                       physical (frequencies (map id-of (f c rw/C-BASIS)))
                       done? (= (f c rw/C-DONE-EPOCH) (f c rw/C-EPOCH))]
                 v (concat
                    (for [[container xs] [[:basis (map key-of basis)] [:adoption (map key-of adoption)]]
                          [k n] (frequencies xs)
                          :when (> (long n) 1)]
                      {:container container :key k})
                    (for [[id n] (frequencies (map id-of (concat basis adoption)))
                          :when (> (long n) 1)]
                      {:container :rows :id id})
                    (for [[id n] physical :when (> (long n) 1)]
                      {:container :physical-basis :id id})
                    (for [[k x] (f c rw/C-ADOPT-K)
                          :when (not= k (key-of x))]
                      {:container :adoption-map :key k})
                    (for [x (f c rw/C-REJ)
                          :when (not (physical (id-of x)))]
                      {:container :rejected :id (id-of x)})
                    (let [kept (set (map id-of basis))]
                      (for [[k x] (f c rw/C-KEPT-K)
                            :when (or (not= k (key-of x)) (not (kept (id-of x))))]
                        {:container :kept :key k}))
                    (when (and done? (or (f c rw/C-KEPT-K) (f c rw/C-REJ)))
                      [{:container :kept :completed true}]))]
             (assoc v :comp (f c rw/ID)))))))

(defn checking-hook
  "A world hook that records Rule R divergences and creation-key violations
   per commit into `acc`. The engine isolates its observer (a throw is only
   reported), so a check that throws is recorded as a divergence too."
  [acc]
  (fn [w item]
    (try
      (let [v (into (violations w) (key-violations w))]
        (when (seq v) (swap! acc conj {:item item :violations v})))
      (catch #?(:clj Throwable :cljs :default) t
        (swap! acc conj {:item item :observer-error t})))))

;; ---------------------------------------------------------------------------
;; Projection of the engine state to the §2 tables (oracle input, §11.4)

(defn validity-projection
  "An idle computation's C-VALIDITY as [debtor-id version] pairs (the entry
   is [weak-ref version at baseline debtor-id]), or :invalid / nil as stored."
  [v]
  (if (sequential? v) (mapv (fn [[_ ver _ _ debtor-id]] [debtor-id ver]) v) v))

(defn- intern! [w x] (engine/intern-opaque! w x))
(defn- identity! [w x] (engine/intern-identity! w x))

(defn- cached-result
  "Computation `c`'s cached result in the journal's value space, or nil
   before its first result."
  [w c]
  (when (some? (f c rw/C-DONE-EPOCH))
    [(if (f c rw/C-ERR) :err :ok) (intern! w (f c rw/C-RESULT))]))

(defn- id [row] (when row (f row rw/ID)))

(defn- result [w row]
  (when (some? (f row rw/C-DONE-EPOCH))
    [(if (f row rw/C-ERR) :err :ok) (intern! w (f row rw/C-RESULT))]))

(defn- owner-id
  "The owner's id, or nil once a scope owner is removed: Rule R's detach
   (Z#23, Z#25) leaves surviving rows without an owner."
  [w x]
  (when (row-array? x)
    (when (or (not= rw/T-SCOPE (t x)) (some? (hs/mget (f w rw/W-REG) (id x))))
      (id x))))

(defn- handles
  "An inherited row's count is frozen at the cut and never read: projected
   as 0, as the model zeroes it at `derive-world` (its admission is the cut)."
  [w row]
  (if (inherited? w row) 0 (f row rw/HANDLES)))

(defn projection
  "{table {id row-map}} with §2 field names; nil is none."
  [w]
  (let [reg (rows w)
        reg-map (f w rw/W-REG)
        by (group-by t reg)
        row-of (fn [h] (when h (aget ^objects (.-cell #?(:clj ^org.replikativ.spindel.impl.engine.Handle h :cljs ^engine/Handle h)) 0)))
        tbl (fn [type f] (into (sorted-map) (map (fn [r] [(id r) (f r)])) (get by type)))]
    {:scopes (merge
              ;; run scopes not materialized yet (their ids come from the run, Z#26 parent)
              ;; the run's task is read through this world's own row (`canon`): R-OF may reference another
              ;; world's live row (MVCC), whose owner can change after the fork (Q10 detach)
              (into {} (map (fn [r] (let [x (canon-in w reg-map (f r rw/R-OF))
                                          o (f x rw/OWNER)]
                                      [(f r rw/R-SCOPE)
                                       {:parent (when (and (== rw/T-TASK (t x)) (row-array? o)
                                                           (== rw/T-SCOPE (t o)))
                                                  (id o))
                                        :kind :run :open true}])))
                    (get by rw/T-RUN))
              (tbl rw/T-SCOPE (fn [s] {:parent (id (f s rw/S-PARENT)) :kind (f s rw/S-KIND) :open (f s rw/S-OPEN)})))
     :tasks (tbl rw/T-TASK
                 (fn [k] {:owner (owner-id w (f k rw/OWNER)) :run (id (f k rw/K-RUN))
                          :inputs (mapv #(identity! w %) (f k rw/K-INPUTS))
                          :result (when (f k rw/K-DONE)
                                    [(if (f k rw/K-ERR) :err :ok) (intern! w (f k rw/K-RESULT))])
                          :handles (handles w k)
                          :local (boolean (f k rw/K-LOCAL))}))   ; Z#77
     :comps (tbl rw/T-COMP
                 (fn [c] {:owner (let [o (f c rw/OWNER)] (if (number? o) o (owner-id w o))) :inputs (mapv #(identity! w %) (f c rw/C-INPUTS))
                          :body (intern! w (f c rw/C-BODY)) :run (id (f c rw/C-RUN))
                          :started (boolean (f c rw/C-STARTED)) :epoch (f c rw/C-EPOCH) :done-epoch (f c rw/C-DONE-EPOCH)
                          :pending (f c rw/C-PENDING) :rank (f c rw/C-RANK) :version (f c rw/VERSION)
                          :result (result w c) :idle (f c rw/C-IDLE)
                          :validity (validity-projection (f c rw/C-VALIDITY))
                          ;; a basis row may be a reference to another world's live row (MVCC): its
                          ;; creation site is read through this world's own row (`canon`)
                          :basis (mapv (fn [x] [(id x) (f (canon-in w reg-map x) rw/AT)]) (basis-rows c))
                          :adoption (when (or (f c rw/C-ADOPT) (f c rw/C-ADOPT-K) (f c rw/C-REJ) (f c rw/C-ADOPT-BASE))
                                      ;; the adoption basis: the positional list, the keyed map's rows
                                      ;; (Z#82) and the rejected basis rows (Z#83)
                                      {:basis (mapv id (adoption-rows c))
                                       :baselines (mapv (fn [e] [(f (canon-in w reg-map e) rw/E-AT)
                                                                 (id (f e rw/E-DEBTOR))
                                                                 (intern! w (f e rw/E-BASE))])
                                                        (f c rw/C-ADOPT-BASE))})
                          :handles (handles w c)}))
     :runs (tbl rw/T-RUN
                (fn [r] {:of (id (f r rw/R-OF)) :stamp (id r) :epoch (f r rw/R-EPOCH)
                         :scope (f r rw/R-SCOPE)
                         :act ([:active :parked :done] (f r rw/R-ACT))
                         :mode ([:normal :unwinding] (f r rw/R-MODE))
                         :slice (f r rw/R-SLICE) :effect-index (f r rw/R-EIDX)
                         ;; The model stack is innermost first.
                         :finalizers (vec (rseq (vec (:regions (f r rw/R-FINS)))))
                         :finalizer (when-let [[region [v err?] k ek] (:pending (f r rw/R-FINS))]
                                      (let [[primary failures] (engine/lexical-result [v err?])]
                                        {:region region :outcome [(if err? :err :ok) (intern! w primary)]
                                         :prior (mapv #(intern! w %) failures)
                                         :success (intern! w k) :failure (intern! w ek)}))
                         :cleanup-wait (when-let [[origin region sequence target k ek operation joining] (:wait (f r rw/R-FINS))]
                                         {:origin origin :run (id r) :region region :sequence sequence
                                          :target target :operation operation :joining joining :success (intern! w k) :failure (intern! w ek)})
                         :resources (mapv id (f r rw/R-RES))}))
     :credit-positions (into (sorted-map)
                             (for [x (get by rw/T-SOURCE)
                                   :when (== rw/SRC-LINK (long (f x rw/X-KIND)))
                                   :let [origin (row-id (f x rw/X-PUSH-ORIGIN))]
                                   :when (and origin (hs/mget reg-map origin))]
                               [(id x) (into [origin] (subvec (f x rw/X-REALIZE) 4))]))
     :stream-credit (into (sorted-map)
                          (for [x (get by rw/T-SOURCE)
                                :when (and (== rw/SRC-STREAM (long (f x rw/X-KIND))) (some? (f x rw/X-MAX)))]
                            [(id x) (let [state (f x rw/X-READ)
                                          capacity (f x rw/X-MAX)]
                                      (if (map? state)
                                        (let [members (into (sorted-map)
                                                            (for [[sid {:keys [read owner tail]}] (:members state)]
                                                              [sid {:read read :owner (row-id owner) :tail (id (row-of tail))}]))]
                                          {:capacity capacity :high (:high state) :subscribers members
                                           :read (reduce min (:high state) (map :read (vals members)))})
                                        {:capacity capacity :read state}))]))
     :mailboxes (into (sorted-map)
                      (for [x (get by rw/T-SOURCE)
                            :when (== rw/SRC-MAILBOX (long (f x rw/X-KIND)))]
                        [(id x) {:capacity (f x rw/X-MAX)
                                 :queue (mapv #(intern! w %) (engine/mailbox-buffer x))}]))
     :pending-puts (into (sorted-map)
                         (for [e (get by rw/T-EDGE)
                               :when (== rw/EK-WAIT (long (f e rw/E-KIND)))
                               :let [put (f e rw/E-PUT)]
                               :when put]
                           [(id e) (intern! w (first put))]))
     :sources (tbl rw/T-SOURCE
                   (fn [x] (let [kind (long (f x rw/X-KIND))]
                             (cond-> {:owner (owner-id w (f x rw/OWNER))
                                      :kind (rw/kind-names kind)
                                      ;; a stream's state is its tail link's handle: projected as :tail
                                      :state (cond (== kind rw/SRC-STREAM) nil
                                                   (== kind rw/SRC-MAILBOX) 0
                                                   ;; a semaphore's state is its raw permit count (Z#62)
                                                   (== kind rw/SRC-SEMAPHORE) (f x rw/X-VALUE)
                                                   ;; C0: a realized link's payload, apart from the next link's
                                                   ;; identity (:next): [:ok v] (nil v the end) or [:err e]
                                                   (== kind rw/SRC-LINK)
                                                   (when (pos? (long (f x rw/VERSION)))
                                                     (let [v (f x rw/X-VALUE)]
                                                       (cond (vector? v) [:ok (intern! w (nth v 0))]
                                                             (instance? #?(:clj org.replikativ.spindel.impl.engine.Failure :cljs engine/Failure) v)
                                                             [:err (intern! w (.-err #?(:clj ^org.replikativ.spindel.impl.engine.Failure v :cljs v)))]
                                                             :else [:ok (intern! w v)])))
                                                   :else (intern! w (f x rw/X-VALUE)))
                                      :version (f x rw/VERSION)
                                      :open (f x rw/X-OPEN) :handles (handles w x)}
                               ;; C0: a link's realizer task, pull/push, and its next link once realized
                               (== kind rw/SRC-LINK)
                               (assoc :rtask (let [k (f x rw/X-RTASK)]
                                               (if (identical? k :queued-vector) (id x) (id k)))
                                      :pull (some? (nth (f x rw/X-REALIZE) 0))
                                      :next (let [v (f x rw/X-VALUE)] (when (vector? v) (id (row-of (nth v 1))))))
                               ;; C0: a stream's tail link
                               (== kind rw/SRC-STREAM)
                               (assoc :tail (id (row-of (f x rw/X-VALUE))))))))
     :edges (tbl rw/T-EDGE
                 (fn [e] (let [k (long (f e rw/E-KIND))
                               cred (f e rw/E-CRED)]
                           {:kind ([:dep :wait :observe :savepoint] k)
                            :creditor (if (engine/host-cred? cred) 0 (id cred))
                            :debtor (id (f e rw/E-DEBTOR))
                            :cont (if-let [kk (f e rw/E-CONT)] (intern! w kk) :restart)
                            :at (f e rw/E-AT)
                            :phase (if (f e rw/E-ARMED) :armed :fired)
                            :marked (f e rw/E-MARKED)
                            :seen (f e rw/E-SEEN)
                            :baseline (when (== k rw/EK-DEP)
                                        (when (== rw/T-SOURCE (t (f e rw/E-DEBTOR)))
                                          [(intern! w (f e rw/E-BASE)) (f e rw/E-SEEN)]))})))
     :acts (tbl rw/T-ACT
                (fn [a] (let [^objects ms (f a rw/A-MEMBERS)]
                          {:run (id (f a rw/A-RUN)) :mode (f a rw/A-MODE)
                           :members (vec (for [i (range (alength ms)) :let [e (aget ms i)] :when e]
                                           [(id e) i]))
                           :slots (mapv (fn [s]
                                          (when s
                                            (let [[v err?] s]
                                              [(if err? :err :ok)
                                               (intern! w (if (:link-result (meta s)) (first v) v))])))
                                        (f a rw/A-SLOTS))
                           :remaining (f a rw/A-REMAINING)
                           :cont (intern! w (f a rw/A-R))})))
     :res (tbl rw/T-RES
               (fn [z] {:owner (id (f z rw/OWNER)) :kind (f z rw/Z-KIND) :at (f z rw/AT)
                        :phase (condp == (long (f z rw/Z-PHASE))
                                 rw/Z-ARMED :armed rw/Z-FIRED :fired rw/Z-CANCELLING :cancelling)}))
     ;; §4.3 routers: the registered fields until the transition, then state, T and allowances
     :routers (tbl rw/T-ROUTER
                   (fn [x] {:state (f x rw/RT-STATE)
                            :ctl (id (f x rw/RT-CTL))
                            :streams (mapv id (f x rw/RT-STREAMS))
                            :pending (mapv id (f x rw/RT-PENDING))
                            :t (some-> (f x rw/RT-T) router-t id)
                            :worker (id (f x rw/RT-WORKER))
                            :scope (id (f x rw/RT-SCOPE))
                            :staged (when-let [[tag o] (f x rw/RT-STAGED)] [tag (intern! w o)])
                            :handles (handles w x)}))
     :cleanup (into (sorted-map)
                    (keep (fn [r] (when (== rw/ACT-DONE (long (f r rw/R-ACT))) [(id r) {:rows []}])))
                    (get by rw/T-RUN))
     :forks {}
     :armed-pubs (first (savepoint-root-ids w))
     :pins (into (sorted-map) (map (fn [[i [_ n]]] [i n])) (f w rw/W-PINS))
     :pending-activation (second (savepoint-root-ids w))
     ;; E4/S4: an instance before its activation, and the router obligations it owes
     :unborn (boolean (f w rw/W-UNBORN))
     :owed (vec (keys (f w rw/W-OWED)))
     :close-failures (mapv #(update % :error (partial intern! w)) (core/world-close-failures w))
     :released (boolean (f w rw/W-RELEASED))
     :next-id #?(:clj (.get ^java.util.concurrent.atomic.AtomicLong (f w rw/W-NEXT))
                 :cljs (aget (f w rw/W-NEXT) 0))}))

(defn- previous-next-id
  "The family counter at the last projected entry before `i` of `log` (0 at
   none)."
  [log i]
  (loop [j (dec i)]
    (if (neg? j)
      0
      (or (get-in (anth log j) [:proj :next-id]) (recur (dec j))))))

(defn projecting-hook
  "A world hook that attaches the projection to every log entry, and runs
   `inner` (e.g. the Rule R check). An entry also names the ids of the shared
   counter the world did not take for itself since its previous projection
   (`:relative-ids`, when there are any: the family's other worlds' ids and
   those naming a world, `engine/relative-allocations`): the evidence on
   which replay may skip the counter (spec §8.1 F7)."
  ([] (projecting-hook nil))
  ([inner]
   (fn [w item]
     (let [log (f w rw/W-LOG)
           i (dec (acount log))
           ;; the observer of T21 runs with the world released already
           ;; (a projection that throws is recorded on the entry: the engine
           ;; isolates its observer, so the throw alone would go unnoticed)
           proj (try (cond-> (projection w)
                       (= :release-world (first item)) (assoc :released true))
                     (catch #?(:clj Throwable :cljs :default) t {:projection-error (str t)}))
           ;; read after the projection: it covers every id below the projected counter
           rel (engine/relative-allocations w (previous-next-id log i))]
       (aput! log i (cond-> (assoc (anth log i) :proj proj)
                      (seq rel) (assoc :relative-ids rel))))
     (when inner (inner w item)))))

(defn versioned-value
  "A generated input. The driver assigns the source version at creation/write.
   Metadata preserves equality and survives delivery through a continuation."
  [v version]
  (with-meta [v] {::version version}))

(defn body-read
  "Call with the actual delivered value in the body, including on re-entry."
  ([debtor delivered] (body-read debtor delivered :ok))
  ([debtor delivered tag]
   (let [row (engine/row-of debtor)
         r (#'engine/processing-run*)
         version (::version (meta delivered))]
     (assert (nat-int? version) "untagged I15 input")
     (cond-> {:debtor (id row) :version version :epoch (f r rw/R-EPOCH)
              :value (intern! (core/processing-world) delivered)}
       (= :err tag) (assoc :tag tag)
       (or (and (= (t row) rw/T-TASK) (f row rw/K-DONE))
           (and (= (t row) rw/T-SOURCE)
                (or (not (f row rw/X-OPEN))
                    (and (#{rw/SRC-DEFERRED rw/SRC-LINK} (f row rw/X-KIND))
                         (pos? (f row rw/VERSION))))))
       (assoc :immutable true)))))

(defn body-result
  "Record the producing run's actual reads before T12 applies the equality cutoff.
   A generated computation used as a debtor can carry its predicted output version."
  ([value reads] (body-result value reads nil))
  ([value reads output-version]
   (let [w (core/processing-world)
         r (#'engine/processing-run*)
         result (with-meta [value] (cond-> {::producer-epoch (f r rw/R-EPOCH)}
                                     (some? output-version) (assoc ::version output-version)))
         ledger (::ledger (meta (f w rw/W-HOOK)))]
     (swap! ledger assoc-in [(id w) :pending (id r)]
            {:creditor (id (f r rw/R-OF)) :epoch (f r rw/R-EPOCH)
             :value result :reads (vec reads)})
     result)))

(defn coherence-hook
  "A projecting hook for one instrumented world family. Forks inherit the
   producer journal at the cut. T12 publishes only evidence for its own run.
   The cache an :equal outcome keeps is read before the transition (the
   `::core/coherence` receipt), never from the cache being checked."
  []
  (let [ledger (atom {})]
    (with-meta
      (projecting-hook
       (fn [w [op run :as item]]
         (let [wid (id w)
               comps (into {} (for [c (rows w) :when (= rw/T-COMP (t c))] [(id c) c]))
               {:keys [pending published before]} (get @ledger wid)
               produced (when (= :complete op) (get pending run))
               c (get comps (:creditor produced))
               published (cond-> (select-keys published (keys comps))
                           (and c (= (:epoch produced) (f c rw/C-DONE-EPOCH) (f c rw/C-EPOCH)))
                           (assoc (:creditor produced)
                                  (assoc produced
                                         :completed? (= (subvec item 2 4) [1 (identity! w (:value produced))])
                                         ;; the item's evidence (§11.4): the cutoff's
                                         ;; recorded :equal kept the cache of before
                                         :kept (when (= :equal (get item 5)) (get before run)))))
               journal {:pending (if (= :complete op) (dissoc pending run) pending)
                        :before (if (= :complete op) (dissoc before run) before)
                        :published published}
               witnesses (into {}
                               (for [[cid p] published
                                     :let [v (:value p)
                                           equal? (and (:completed? p) (some? (:kept p)))]]
                                 [cid (assoc (dissoc p :value :completed? :kept)
                                             :result-equal? equal?
                                             :result (if equal? (:kept p) [:ok (intern! w v)]))]))
               log (f w rw/W-LOG)
               i (dec (acount log))]
           (swap! ledger (fn [m]
                           (cond-> (assoc m wid journal)
                             (#{:fork-host :fork} op) (assoc (peek item) journal)
                             (= :release-world op) (dissoc wid))))
           (aput! log i (assoc (anth log i) :witnesses witnesses)))))
      {::ledger ledger
       ::core/coherence (fn [w event r & args]
                          (when (= :complete event)
                            (let [[c] args]
                              (swap! ledger assoc-in [(id w) :before (id r)] (cached-result w c)))))})))

(defn delivery-coherence-hook
  "Capture read payloads at delivery and producer results before T12's
   equality cutoff. The tape follows the actual continuation on T11."
  [inner]
  (let [ledger (atom {})
        receipt (fn [w event r & args]
                  (let [wid (id w)
                        rid (id r)
                        tape [wid :reads rid]
                        read! (fn [at debtor [v err?] final?]
                                (let [d (id debtor)
                                      version (if (== rw/T-TASK (t debtor)) 1 (f debtor rw/VERSION))]
                                  (swap! ledger update-in tape (fnil assoc (sorted-map)) [at d]
                                         {:debtor d :epoch (f r rw/R-EPOCH) :version version
                                          :value (intern! w v) :tag (if err? :err :ok) :immutable final?})))]
                    ;; a continuation is not unique to one computation (computations whose bodies end in
                    ;; the same tail can share it): a capture is keyed by the computation and the continuation
                    (case event
                      :capture (let [[k] args]
                                 (swap! ledger assoc-in [wid :captures [(id (f r rw/R-OF)) (intern! w k)]]
                                        (get-in @ledger tape (sorted-map))))
                      :read (apply read! args)
                      :resume (let [[k & delivery] args]
                                (swap! ledger assoc-in tape (get-in @ledger [wid :captures [(id (f r rw/R-OF)) (intern! w k)]]))
                                (apply read! delivery))
                      :complete (let [[c [v err?]] args]
                                  (swap! ledger assoc-in [wid :pending rid]
                                         {:creditor (id c) :epoch (f r rw/R-EPOCH)
                                          :result [(if err? :err :ok) (intern! w v)]
                                          ;; the cache before T12: what an :equal outcome keeps
                                          :cached (cached-result w c)
                                          :reads (vec (vals (get-in @ledger tape)))})))))
        hook (projecting-hook
              (fn [w [op run kind :as item]]
                (let [wid (id w)
                      log (f w rw/W-LOG)
                      i (dec (acount log))
                      entry (anth log i)
                      comps (get-in entry [:proj :comps])
                      runs (get-in entry [:proj :runs])
                      {:keys [pending published reads] :as journal} (get @ledger wid)
                      produced (when (= :complete op) (get pending run))
                      c (get comps (:creditor produced))
                      ;; the item's evidence (§11.4): the cutoff recorded :equal,
                      ;; so the cache kept its result of before T12 (read at
                      ;; the receipt, not from the cache being checked)
                      produced (cond-> (dissoc produced :cached)
                                 (and c (= :equal (get item 5))) (assoc :result (:cached produced)))
                      published (cond-> (select-keys published (keys comps))
                                  (and c (= (:epoch produced) (:done-epoch c) (:epoch c)))
                                  (assoc (:creditor produced) produced))
                      journal (assoc journal :reads (select-keys reads (keys runs))
                                     :pending (dissoc pending (when (= :complete op) run))
                                     :published published)]
                  (swap! ledger (fn [m]
                                  (cond-> (assoc m wid journal)
                                    (#{:fork-host :fork} op) (assoc (peek item) journal)
                                    (and (= :arm op) (= :savepoint kind)) (assoc [wid (peek item)] journal))))
                  (aput! log i (assoc entry :witnesses published)))
                (when inner (inner w item))))]
    (with-meta hook
      {::core/coherence receipt ::delivery-ledger ledger})))

(defn inherit-coherence! [parent arm child]
  (when-let [ledger (::delivery-ledger (meta (f parent rw/W-HOOK)))]
    (swap! ledger assoc (id child) (get @ledger [(id parent) arm]))))

(defn close-events [^objects w] @(:close-events (aget w rw/W-FAMILY)))

(defn handle-events
  "§4.4: the family's stamped handle events ([:h-release hid s], [:h-bind hid s
   creator row], [:h-refused hid s])."
  [^objects w]
  @(:handle-events (aget w rw/W-FAMILY)))

(def ^:no-doc proj-format
  "The projection's format version, written in the data of every recorded
   log (`recording`: a file's `:proj-format`; a recorded family's world spec
   carries its own). 2: a realized link's `:state` is its payload ([:ok v] or
   [:err e]) apart from the next link (`:next`), nil before its realization."
  2)

(defn log
  "The commit log (opaque payloads are interned Nats already)."
  [w]
  (mapv (fn [entry]
          (let [item (:item entry)
                request-cut (when (= :finalizer-exit (first item)) (nth item 9 nil))
                cut (when (= :await-finalization (first item)) (second (:owner-cuts (last item))))]
            (cond-> entry
              (:adapter-starts entry) (update :adapter-starts deref)
              request-cut (assoc :request-events (subvec (close-events w) 0 request-cut))
              cut (assoc :owner-events (subvec @(:owner-events (f w rw/W-FAMILY)) 0 cut)))))
        (f w rw/W-LOG)))

(defn recording
  "A log `l` as a file records it: {:proj-format :log}, its projection
   format in the data, where no printer can drop it."
  [l]
  {:proj-format proj-format :log (vec l)})

#?(:clj
   (defn recording-edn
     "`recording` of `l` as EDN text: pretty-printed, or one entry per line
      (compact?)."
     ([l] (recording-edn l false))
     ([l compact?]
      (if compact?
        (str "{:proj-format " proj-format "\n :log\n [" (apply str (map #(str (pr-str %) "\n  ") l)) "]}\n")
        (with-out-str (pprint/pprint (recording l)))))))

#?(:clj
   (defn gc-settle!
     "Forces collection so weak handles drop (T19), then waits for the world to
   process the drops (the census gate, §0): until its registry size is the
   same after two rounds in a row, at most 20 rounds. Under load a handle
   drop can reach the world well after one collection."
     [w]
     (let [size #(core/host-call! w (fn [] (some-> (f w rw/W-REG) hs/msize)))]
       (loop [n 0 prev ::none]
         (dotimes [_ 3] (System/gc) (Thread/sleep 20))
         (core/host-call! w (fn [] nil))
         (Thread/sleep 20)
         (let [now (size)]
           (when-not (or (= now prev) (>= n 19))
             (recur (inc n) now)))))))

#?(:clj
   (defn- collected-generations
     "Inside an item of `w`: [gen cleared?] of every current own generation
      whose T19 a collection action applies as an item: the rows `w`
      registers (verify registry) and its routers; the row is `w`'s own, the
      generation is its current one (`HREF`, which names it), collectable and
      not a watchable source's (a metadata job). `cleared?` is the carrier's
      weak reference, cleared by the collector: the GC witness."
     [w]
     (let [xs (distinct (concat (some-> (f w rw/W-REG) hs/mvals) (vals (f w rw/W-ROUTERS))))]
       (for [x xs
             :when (row-array? x)
             :let [gen (f x rw/HREF)]
             :when (and (row-array? gen)
                        (#'engine/own-row? w x)
                        (identical? x (hs/deref-weak (aget ^objects gen 0)))
                        (#'engine/gen-collectable? w x)
                        (not (aget ^objects gen 7)))
             :let [c (aget ^objects gen 5)]
             :when (instance? java.lang.ref.WeakReference c)]
         [gen (nil? (.get ^java.lang.ref.WeakReference c))]))))

#?(:clj
   (defn uncollected-generations
     "Test helper, not API: how many of `w`'s current own collectable
      generations (`collected-generations`) still have a reachable carrier."
     [w]
     (core/host-call! w (fn [] (count (remove second (collected-generations w)))))))

#?(:clj
   (defn apply-collected!
     "Test helper, not API: applies, in one host item of `w`, the T19 of every
      current own collectable generation whose carrier is already cleared
      (`collected-generations`), through `gen-drop!`: each its own
      `[:handle-drop id]` commit, as its collection item would make it. The
      generation's monitor claims the end once (`gen-apply!`'s ended-first
      path), so a collection item still queued finds it applied and does
      nothing. Queued behind every item submitted before it. Returns how many
      it applied."
     [w]
     (core/host-call! w
                      (fn []
                        (reduce (fn [n [^objects gen cleared?]]
                                  (if (and cleared? (not= 2 (long (aget gen 4))))
                                    (do (#'engine/gen-drop! w gen)
                                        (if (== 2 (long (aget gen 4))) (inc n) n))
                                    n))
                                0 (vec (collected-generations w)))))))

(defn run-collection-action!
  "Test helper, not API: runs an intercepted collection action `action`,
   its work off the collector (`hs/off-collector!`, H2) on this thread, as
   spindel's executor would run it, so its effect (or its throw) is there
   when this returns. JS actions run their work in the callback already."
  [action]
  #?(:clj (let [caller (Thread/currentThread) hop hs/off-collector!]
            ;; only this thread runs it inline: a real collection action
            ;; meanwhile keeps the hop
            (with-redefs [hs/off-collector! (fn [f] (if (identical? caller (Thread/currentThread)) (f) (hop f)))]
              (action)))
     :cljs (action)))

(defn rows-left
  "Rows `w` still registers besides its root scope (`census`
   `:rows-by-kind`), or nil without a row registry (`:verify-rows?`)."
  [w]
  (when-let [m (:rows-by-kind (diag/census w))]
    (dec (reduce + 0 (vals m)))))
