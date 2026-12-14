(ns spindel.oracle
  "Differential oracle: replays an engine commit log (spec §11.4) through the compiled model step
  (`spindel.engine/world-step`) and compares, per commit, the accepted flag, the projection
  (EDN space, id-keyed, only fields the model holds) and the model's honest flags and invariant
  tripwire.

  Log format (oracle contract, notes/history/PLAN.md): a vector of
  `{:item [:tag ...] :accepted bool :proj {table {id row-map}}}`; nil = none (model 0), enums as
  keywords, values/continuations opaque Nats (interned by the engine's verify ns).

  Parts:
    codes        keyword <-> model Nat codes (state.clj encodings)
    world->proj  model World -> engine projection shape
    proj->world  engine projection -> model World (re-sync; lossy fields listed in its docstring)
    canon/diff   comparison normal form (agreed deviations) and a precise diff
                 [{:table :id :field :engine :model}]
    adapt        engine item -> model Item: the step.clj table order is accepted as is (by
                 constructor name and arity, read from the kernel's `Item` inductive, so new
                 constructors are covered automatically); engine-shaped payloads go through
                 `engine-adapters` (one function per tag, delete an entry when the engine emits
                 the table order); `:start`/`:resume` are scheduling markers; anything else is
                 skipped and the driver re-syncs from the engine projection
    replay       the driver; `summary` the report map"
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.set :as set]
            [ansatz.core :as a]
            [spindel.oracle.i15 :as i15]
            [spindel.oracle.i15-model :as coherence-model]
            [spindel.state :as s]
            [spindel.cleanup :as cleanup]
            [spindel.world-close :as close]
            [spindel.edits :as ed]
            [spindel.reach :as reach]
            [spindel.retain :as rt]
            [spindel.step :as st]
            [spindel.inv :as inv]
            [spindel.rule :as r]
            [spindel.engine :as en]
            [spindel.mailbox :as mb]
            [spindel.stream :as stream]
            [spindel.progress.casc :as casc]
            [spindel.inv.acts :as acts]
            [spindel.inv.i8 :as i8]
            [spindel.inv.i14 :as i14]
            [spindel.completion.savepoint-owner :as svo]
            [spindel.completion.quiet :as quiet]
            [spindel.inv.routers-live :as rl]
            [spindel.ledger :as lg]
            [spindel.layer2.sys :as sys]
            [spindel.owned :as ow]))

;; ===========================================================================
;; Codes (state.clj)

(def scope-kinds [:root :run :explicit])
(def run-acts [:active :parked :done])
(def run-modes [:normal :unwinding])
(def edge-kinds {0 :wait 1 :dep 2 :observe 3 :savepoint})
(def edge-phases [:armed :fired])
(def act-modes [:one :all :any :select])
(def res-phases [:armed :fired :cancelling])
;; model codes (state.clj): 5 = rerun (never created), C0's link/stream are 6/7 (the engine's
;; SRC-LINK 5 / SRC-STREAM 6 are mapped through their keywords)
(def source-kinds [:signal :cell :deferred :mailbox :semaphore :rerun :link :stream])
(def res-kinds [:timer :external :offload :native :op :savepoint])
;; §4.3 router states (state.clj rs-*)
(def router-states [:running :ended :failed :cancelled])

(defn- index-of [v x] (let [i (.indexOf ^java.util.List v x)] (when (neg? i) (throw (ex-info "unknown code" {:v v :x x}))) i))
(defn- code-of
  "Nat code of an enum value; Nats pass through (the engine may already emit codes)."
  [v x] (if (keyword? x) (index-of v x) x))
(defn- kw-of [v x] (if (keyword? x) x (nth v x)))

(def item-codes
  "Keyword payloads of items: the enum sets are disjoint, so one map suffices."
  (merge (zipmap source-kinds (range)) (zipmap res-kinds (range)) (zipmap act-modes (range))
         (zipmap router-states (range))
         {:none 0 :ok 1 :err 2}))

(defn- opt0 [x] (when-not (or (nil? x) (zero? x)) x))
(defn- nil0 [x] (or x 0))

(defn- result->edn [res]
  (case (long (:tag res)) 0 nil 1 [:ok (:val res)] 2 [:err (:val res)]))
(defn- edn->result [x]
  (if (nil? x) (s/->RunResult 0 0) (s/->RunResult (case (first x) :ok 1 :err 2) (second x))))

;; ===========================================================================
;; Model World -> engine projection shape

(defn- boundary-projection [fs]
  (let [[_ body q] (:boundary (first fs))]
    {:finalizer (when (and body (pos? (:tag body)))
                  {:region (:region body) :outcome [(if (= 2 (:tag body)) :err :ok) (:value body)]
                   :success (:success body) :failure (:failure body) :prior (vec (:prior body))})
     :cleanup-wait (when q (merge (into {} (:token q))
                                  {:target (if (zero? (:resource q)) (:owner-world q)
                                               {:world (:owner-world q) :resource (:resource q)}) :operation (:operation q) :joining (:joining q) :success (:success q) :failure (:failure q)}))}))

(defn world->proj
  "The model World in the engine's projection shape (verify.clj `projection`)."
  [w]
  (let [tbl (fn [rows f] (into (sorted-map) (map (fn [x] [(:id x) (f x)])) rows))]
    (with-meta {:scopes (tbl (:scopes w) (fn [x] {:parent (opt0 (:parent x)) :kind (kw-of scope-kinds (:kind x)) :open (:open x)}))
     :comps (tbl (:comps w)
                 (fn [c] {:owner (opt0 (:owner c)) :inputs (let [x (:inputs c)] (if (sequential? x) (vec x) x)) :body (:body c) :run (opt0 (:run c))
                          :started (boolean (:started c)) :epoch (:epoch c) :done-epoch (opt0 (:done-epoch c)) :pending (:pending c)
                          :rank (:rank c) :version (:version c) :result (result->edn (:result c))
                          :idle (:idle c)
                          :validity (let [vs (:validity c)]
                                      (cond (some #(zero? (:debtor %)) vs) :invalid
                                            (seq vs) (mapv (juxt :debtor :version) vs)))
                          :basis (mapv (juxt :id :at) (:basis c))
                          :adoption (when (or (seq (:adopt-basis c)) (seq (:adopt-baselines c)))
                                      {:basis (mapv :id (:adopt-basis c))
                                       ;; as for edges: the engine has a baseline value for a source debtor
                                       ;; only (a computation debtor's entry carries nil, interned 0); the
                                       ;; model records the delivered result, which nothing reads
                                       :baselines (mapv (fn [b] [(:site b) (:source b)
                                                                 (if (s/source-has w (:source b)) (:value b) 0)])
                                                        (:adopt-baselines c))})
                          :handles (:handles c)}))
     :tasks (tbl (:tasks w) (fn [k] (cond-> {:owner (opt0 (:owner k)) :run (opt0 (:run k))
                                             :result (result->edn (:result k)) :handles (:handles k)
                                             ;; Z#77: compared once the engine projects the mark (K-LOCAL)
                                             :local (boolean (:local k))}
                                      (contains? k :inputs) (assoc :inputs (vec (:inputs k))))))
     :runs (tbl (:runs w)
                (fn [x] (merge (boundary-projection (:finalizers x)) {:of (:of x) :stamp (:stamp x) :epoch (:epoch x) :scope (:scope x)
                         :act (kw-of run-acts (:act x)) :mode (kw-of run-modes (:mode x)) :slice (:slice x)
                         :effect-index (:effect-index x) :finalizers (mapv :generation (filter en/fin-region (:finalizers x)))
                         :resources (vec (:resources x))})))
     :credit-positions (into (sorted-map)
                             (for [x (:sources w)
                                   :when (and (= s/sk-link (:kind x)) (pos? (:tail x)))
                                   :let [origin (s/source-find w (:tail x))]
                                   :when (and (= s/sk-stream (:kind origin)) (pos? (:max origin)))]
                               [(:id x) [(:tail x) (:max x)]]))
     :stream-credit (tbl (filter #(and (= s/sk-stream (:kind %)) (pos? (:max %))) (:sources w))
                         (fn [x] {:capacity (:max x) :read (:state x)}))
     :mailboxes (tbl (filter #(= s/sk-mailbox (:kind %)) (:sources w))
                     (fn [x] {:capacity (when (pos? (:max x)) (dec (:max x))) :queue (vec (:queue x))}))
     :pending-puts (into (sorted-map)
                         (map (juxt :id (comp dec :send-code)))
                         (filter #(pos? (:send-code %)) (:edges w)))
     :sources (tbl (:sources w)
                   (fn [x] (let [k (kw-of source-kinds (:kind x))]
                             (cond-> {:owner (opt0 (:owner x)) :kind k
                                      ;; a stream's state is its tail (projected as :tail; engine nil); a link's, once
                                      ;; realized, its payload apart from the next link's identity (`:next`): [:ok v] (v 0
                                      ;; the end) or [:err e]; nil while unrealized
                                      :state (cond (= k :stream) nil
                                                   (= k :mailbox) 0
                                                   (= k :link) (when (pos? (:version x)) [(if (:fail x) :err :ok) (:state x)])
                                                   :else (:state x))
                                      :version (:version x) :open (:open x) :handles (:handles x)}
                               ;; C0 links: the realizer (T14/T21 clear it at the realizer's cancel, as the
                               ;; engine's link-cancelled!; link-realize clears it), pull = a pull link
                               ;; still unrealized (or a computation's head, which the engine keeps for
                               ;; adoption), the next link
                               (= k :link)
                               (assoc :rtask (opt0 (:rtask x))
                                      ;; §4.3: a router's T is a push link without a stream
                                      :pull (and (zero? (:tail x))
                                                 (not-any? #(= (:id x) (:t %)) (:routers w))
                                                 (or (zero? (:version x))
                                                     (boolean (some (fn [c] (some #(= (:id x) (:id %)) (concat (:basis c) (:adopt-basis c))))
                                                                    (:comps w)))))
                                      :next (opt0 (:next x)))
                               (= k :stream) (assoc :tail (opt0 (:tail x)))))))
     :edges (tbl (:edges w)
                 (fn [e] (let [k (edge-kinds (:kind e))]
                           {:kind k :creditor (:creditor e) :debtor (:debtor e)
                            ;; observe: the engine holds the callback as the creditor and projects
                            ;; cont = restart; the model keeps cb in cont (not compared)
                            :cont (if (or (zero? (:cont e)) (= k :observe)) :restart (:cont e)) :at (:at e)
                            :phase (kw-of edge-phases (:phase e)) :marked (:marked e)
                            :seen (when (:has-seen e) (:seen e))
                            ;; the engine projects (value, seen) for dep edges on sources
                            :baseline (when (and (= k :dep) (s/source-has w (:debtor e)))
                                        [(:base-value e) (when (:has-seen e) (:seen e))])})))
     :acts (tbl (:acts w)
                (fn [x] {:run (:run x) :mode (kw-of act-modes (:mode x))
                         :members (vec (sort-by second (map (juxt :edge :idx) (:members x))))
                         :slots (mapv result->edn (:slots x)) :remaining (:remaining x) :cont (:cont x)}))
     :res (tbl (:res w) (fn [z] {:owner (:owner z) :kind (kw-of res-kinds (:kind z)) :at (:at z)
                                 :phase (kw-of res-phases (:phase z))}))
     :routers (tbl (:routers w) (fn [x] {:state (kw-of router-states (:state x)) :ctl (opt0 (:ctl x))
                                         :streams (vec (:streams x)) :pending (vec (:pending x)) :t (opt0 (:t x))
                                         :worker (opt0 (:worker x)) :scope (opt0 (:scope x))
                                         :staged (when (pos? (:staged x)) [(kw-of router-states (:staged x)) (:staged-val x)])
                                         :handles (:handles x)}))
     :cleanup (into (sorted-map) (map (fn [c] [(:run c) {:rows (vec (:rows c))}])) (:cleanup w))
     ;; §3.1 roots 6 and 5 by resource id (docs/readings.md R3.1-3), as verify.cljc projects W-ARMED and
     ;; W-PENDING-ACT: the own publications whose savepoint is armed, and the pending activation while it names
     ;; an armed savepoint (the engine clears it as the instance is activated)
     :armed-pubs (into (sorted-set) (map :id) (filter #(rt/armed-pub w %) (:pubs w)))
     :forks (tbl (:forks w) (fn [f] {:child (:child f) :owner (:owner f)}))
     :pins (into (sorted-map) (frequencies (:pins w)))
     :pending-activation (let [z (:pending-act w)]
                           (when (and (pos? z) (some-> (s/resource-find w z) rt/res-held)) z))
     ;; E4/S4: an instance before its activation, and the router obligations it owes (W-UNBORN, W-OWED)
     :unborn (boolean (:unborn w))
     :owed (vec (:owed w))
     :released (:released w)
     :close-failures (mapv #(into {} %) (:close-failures w))
     :next-id (:next-id w)}
      ;; fork = snapshot: the cut, not projected (`*legacy-cut-handles*`)
      {:base (or (:base w) 0)})))

;; ===========================================================================
;; Engine projection -> model World (re-sync)

(defn- newest-first [m] (sort-by (comp - key) m))

(defn- with-new-fields
  "A row from its record constructor, adding the `extra` fields the model's row has (fields
  being added by the parallel model pass: task inputs, source queue), so the oracle works
  before and after."
  [ctor m extra]
  (let [ks (set (keys (ctor {})))]
    (ctor (merge m (select-keys extra (filter ks (keys extra)))))))

(defn- inputs-val
  "Engine inputs: an interned Nat (samples 1-3) or a vector of interned Nats (engine after
  d43a321). The model's inputs are (List Nat): a single Nat n is [n], nil is []."
  [x] (cond (sequential? x) (vec x) (nil? x) [] :else [x]))

(defn opaque-finalizers [n] (vec (repeat n (s/map->Finalizer {:boundary [0] :at 0 :refs [] :generation 0}))))

(defn- target-wait [token target operation joining success failure]
  (cleanup/->CleanupWait token operation (if (map? target) (:world target) target)
                         (if (map? target) (:resource target) 0) joining success failure))

(defn- cleanup-wait [{:keys [origin run region sequence target operation joining success failure]}]
  (target-wait (cleanup/->CleanupToken origin run region sequence) target operation joining success failure))

(defn- projected-regions [{:keys [finalizers finalizer] q :cleanup-wait}]
  (let [opened (mapv #(assoc %1 :generation %2) (opaque-finalizers (count finalizers)) finalizers)]
    (if finalizer
      (let [[tag value] (:outcome finalizer)
            body (cleanup/->FinalizerBody (:region finalizer) (if (= tag :err) 2 1) value (:success finalizer) (:failure finalizer) (:prior finalizer))]
        (into [(s/map->Finalizer {:at 0 :refs [] :generation (:region finalizer) :boundary (if q [2 body (cleanup-wait q)] [1 body])})] opened))
      opened)))

(defn proj->world
  "The model World of an engine projection. Lossy where the projection is (reconstructed):
  - edge `base-version` := the projected seen (the engine projects (value, seen));
  - adoption basis `at` := 0 and adoption baseline `version` := 0 (not projected);
  - open finalizers retain their projected generation; their unprojected refs and offsets are empty and zero;
  - activation `spawned` := the member debtors that are tasks owned by the run's scope (the
    engine's loser rule), since the item's `mine` list is not projected;
  - cleanup rows := `rule/cleanup-rows-of` for each projected cleanup key (the engine keeps the
    storage implicitly);
  - edge `cont` of observe edges = restart (the callback is not projected; cb 0 in the adapter);
  - source `max` (Z#62, not projected): the row's in `prev` (the model world before the re-sync)
    when it has one, else the projected state (a semaphore's permits, its maximum while none is
    held).
  Rows are listed newest (largest id) first, the order `tbl-ins` produces."
  ([p] (proj->world p nil))
  ([p prev]
  (let [prev-max (fn [id] (some #(when (= id (:id %)) (:max %)) (:sources prev)))
        rows (fn [t f] (map (fn [[id x]] (f id x)) (newest-first (get p t))))
        w (s/map->World
           {:scopes (rows :scopes (fn [id x] (s/map->ScopeRow {:id id :parent (nil0 (:parent x)) :kind (code-of scope-kinds (:kind x)) :open (boolean (:open x))})))
            :comps (rows :comps
                         (fn [id c]
                           (let [v (:validity c)]
                             (s/map->CompRow
                              {:id id :owner (nil0 (:owner c)) :inputs (inputs-val (:inputs c)) :body (nil0 (:body c))
                               :started (if (contains? c :started) (:started c)
                                          (boolean (or (:run c) (:done-epoch c)
                                                       (some #(and (= id (:id %)) (:started %)) (:comps prev)))))
                               :run (nil0 (:run c)) :epoch (:epoch c) :done-epoch (nil0 (:done-epoch c))
                               :pending (:pending c) :rank (nil0 (:rank c)) :version (:version c)
                               :result (edn->result (:result c)) :idle (boolean (:idle c)) :restart (boolean (:restart c))
                               ;; an invalid validity as the model writes it (T27, Rule R): debtor 0,
                               ;; stamped with the allocator
                               :validity (cond (= v :invalid) [(s/->Valid 0 0 (:next-id p) 0 0)]
                                               (sequential? v) (mapv (fn [[d ver]] (s/->Valid d ver 0 0 0)) v)
                                               :else [])
                               :basis (mapv (fn [[x at]] (s/->Created x at)) (:basis c))
                               :adopt-basis (mapv #(s/->Created % 0) (get-in c [:adoption :basis]))
                               :adopt-baselines (mapv (fn [[at d base]] (s/->AdoptBase at d base 0))
                                                      (get-in c [:adoption :baselines]))
                               :handles (:handles c)
                               ;; C1 Q6: a demoted computation its run's cleanup entry keeps (§3.2)
                               :tomb (boolean (and (not (:idle c)) (nil? (:result c)) (zero? (:handles c))
                                                   (:run c) (contains? (:cleanup p) (:run c))))}))))
            :tasks (rows :tasks (fn [id k] (with-new-fields s/map->TaskRow
                                                  {:id id :owner (nil0 (:owner k)) :run (nil0 (:run k))
                                                   :result (edn->result (:result k)) :handles (:handles k)}
                                                  ;; Z#77: the fork-local mark (false when the engine does not project it)
                                                  {:inputs (vec (:inputs k)) :local (boolean (:local k))})))
            :runs (rows :runs
                        (fn [id x]
                          (s/map->RunRow {:id id :of (:of x) :stamp (:stamp x) :epoch (:epoch x) :scope (:scope x)
                                          :act (code-of run-acts (:act x)) :mode (code-of run-modes (:mode x))
                                          :slice (boolean (:slice x)) :effect-index (:effect-index x)
                                          :finalizers (projected-regions x)
                                          :resources (vec (:resources x))})))
            :sources (rows :sources (fn [id x] (let [;; a realized link's payload [tag v] (`world->proj`)
                                                     [tag v] (when (and (= :link (:kind x)) (vector? (:state x))) (:state x))
                                                     st (if tag v (nil0 (:state x)))]
                                                 (with-new-fields s/map->SourceRow
                                                {:id id :owner (nil0 (:owner x)) :kind (code-of source-kinds (:kind x))
                                                 :state (get-in p [:stream-credit id :read] (nil0 st)) :version (:version x) :open (boolean (:open x))
                                                 :handles (:handles x)}
                                                {:queue (vec (get-in p [:mailboxes id :queue] (:queue x)))
                                                 ;; C0: a push link's `tail` is its stream (the stream whose tail it is,
                                                 ;; when unrealized; 0 otherwise: nothing reads it then)
                                                 :rtask (nil0 (:rtask x)) :next (nil0 (:next x))
                                                 :tail (or (get-in p [:credit-positions id 0]) (:tail x)
                                                           (when (= :link (:kind x))
                                                             (some (fn [[sid y]] (when (= id (:tail y)) sid)) (:sources p)))
                                                           0)
                                                 :fail (= :err tag)
                                                 :max (if-let [m (get-in p [:mailboxes id])]
                                                        (if-some [n (:capacity m)] (inc' n) 0)
                                                        (or (get-in p [:stream-credit id :capacity])
                                                            (get-in p [:credit-positions id 1])
                                                            (prev-max id) (if (number? st) st 0)))}))))
            :edges (rows :edges
                         (fn [id e]
                           (let [[bv _] (:baseline e)
                                 seen (:seen e)]
                             (s/map->EdgeRow
                              {:id id :kind (get (set/map-invert edge-kinds) (:kind e) (:kind e))
                               :creditor (nil0 (:creditor e)) :debtor (nil0 (:debtor e))
                               :cont (if (= :restart (:cont e)) 0 (nil0 (:cont e))) :at (:at e)
                               :phase (code-of edge-phases (:phase e)) :marked (boolean (:marked e))
                               :has-seen (some? seen) :seen (nil0 seen)
                               :has-base (some? (:baseline e))
                               :send-code (if-some [v (get (:pending-puts p) id)] (inc v) 0)
                               :base-value (nil0 bv) :base-version (nil0 seen)}))))
            :acts (rows :acts
                        (fn [id x]
                          (s/map->ActRow
                           {:id id :run (:run x) :mode (code-of act-modes (:mode x))
                            :members (mapv (fn [[e i]] (s/->Member e i)) (:members x))
                            :slots (mapv edn->result (:slots x)) :remaining (:remaining x)
                            :cont (nil0 (:cont x)) :spawned []})))
            :res (rows :res (fn [id z] (s/map->ResRow {:id id :owner (:owner z) :kind (code-of res-kinds (:kind z)) :at (:at z) :phase (code-of res-phases (:phase z))})))
            :routers (rows :routers (fn [id x] (let [[tag v] (:staged x)]
                                                 (s/map->RouterRow {:id id :state (code-of router-states (:state x)) :ctl (nil0 (:ctl x))
                                                                    :streams (vec (:streams x)) :pending (vec (:pending x))
                                                                    :t (nil0 (:t x)) :worker (nil0 (:worker x)) :scope (nil0 (:scope x))
                                                                    :staged (if tag (code-of router-states tag) 0) :staged-val (nil0 v)
                                                                    :handles (:handles x)}))))
            ;; the T21 phase is internal to an item; the alias evidence is the last item's (`router-ev`)
            :winding false
            :ev (vec (:ev prev))
            :cleanup []
            ;; root 6: an own publication per armed savepoint (its edge is the wait edge, `arm-pub-rows`)
            :pubs (mapv (fn [z] (s/->PubRow z (+ z 2) [] 0)) (:armed-pubs p))
            :pins (vec (mapcat (fn [[x n]] (repeat n x)) (sort (:pins p))))
            :forks (rows :forks (fn [id x] (s/map->ForkRow {:id id :child (:child x) :owner (:owner x)})))
            :pending-act (nil0 (:pending-activation p))
            :unborn (boolean (:unborn p))
            :owed (vec (:owed p))
            :released (boolean (:released p))
            :close-failures (mapv cleanup/map->CloseFailure (:close-failures p))
            :next-id (:next-id p)
            ;; fork = snapshot: the cut is not projected; it is the model world's before the item (`prev`), and T21
            ;; (released in the projection, not before) ends it
            :base (if (and prev (not (and (:released p) (not (:released prev))))) (:base prev 0) 0)})
        ;; activation `spawned`: member debtors that are tasks owned by the run's scope
        spawned (fn [act]
                  (let [scope (some #(when (= (:run act) (:id %)) (:scope %)) (:runs w))
                        debtor (fn [e] (some #(when (= e (:id %)) (:debtor %)) (:edges w)))]
                    (vec (distinct (for [m (:members act)
                                         :let [d (debtor (:edge m))]
                                         :when (some #(and (= d (:id %)) (= scope (:owner %))) (:tasks w))]
                                     d)))))
        w (assoc w :acts (map #(assoc % :spawned (spawned %)) (:acts w)))]
    (assoc w :cleanup (for [rid (sort > (keys (:cleanup p)))
                            :let [run (some #(when (= rid (:id %)) %) (:runs w))]]
                        (s/map->CleanupRow {:run rid :rows (if run (vec (r/cleanup-rows-of w run)) [])}))))))

;; ---------------------------------------------------------------------------
;; Quiescing an engine state: the engine commits some items before steps the model folds into
;; the item (granularity, see the triage in oracle_test):
;;  - slice exit: a completing run keeps `slice` until its slice returns, then T13 retires it
;;    (the model's T12 releases the slice and retires in the same step);
;;  - resume: a filled activation (remaining 0, or an `any` with a filled slot) stays until the
;;    run's next `[:schedule r]` (the model's T9 resumes at the fill, T6/T9).
;; `quiesce` applies both with the model's own functions (st/resume, rule/t13-retire, then
;; Rule R). Used to re-sync and to classify a divergence as granularity-only.

(defn- act-full? [a]
  (or (zero? (:remaining a))
      (and (= s/am-any (:mode a)) (some #(pos? (:tag %)) (:slots a)))))

(defn quiesce
  "Resumes full activations whose run is parked, then exits the slices of done runs (T13) and
  applies Rule R; the world is unchanged when there is nothing to do."
  [w]
  (let [full (filter #(and (act-full? %)
                           (some (fn [x] (and (= (:run %) (:id x)) (= s/act-parked (:act x)))) (:runs w)))
                     (:acts w))
        w1 (reduce st/resume w full)
        exits (filter #(and (= s/act-done (:act %)) (:slice %)) (:runs w1))
        w2 (reduce (fn [w x] (s/run-upd w (:id x) (fn [row] (assoc row :slice false)))) w1 exits)
        w3 (reduce (fn [w x] (r/t13-retire w (:id x))) w2 exits)
        ;; Z#49 logs: the engine commits `[:slice-exit r]` before T13 retires r (the retirement
        ;; shows in the next commit): retire every retirable run still in cleanup
        idle (filter #(and (st/retirable %) (some (fn [c] (= (:run c) (:id %))) (:cleanup w3))) (:runs w3))
        w4 (reduce (fn [w x] (r/t13-retire w (:id x))) w3 idle)]
    (if (or (seq full) (seq exits) (seq idle)) (r/rule-r w4) w)))

(defn resync
  "The model world to continue from after an item the model cannot replay (`prev`: the model world
  before it, for the fields the projection lacks)."
  ([p] (quiesce (proj->world p)))
  ([p prev] (quiesce (proj->world p prev))))

;; ===========================================================================
;; Comparison: canonical form (agreed deviations) and the diff

(def ignored-fields
  "Fields the model holds but does not maintain against the engine (compared nowhere): none
  since the model maintains I12 ranks (engine.clj B7)."
  {})

(def pending-deviations
  "Differences the comparison tolerates until the spec or the model settles them (disabled by
  `:strict? true`); each is reported in the triage (oracle_test):
  :mailbox-state  `:sources :state` of a mailbox: the engine logs v = nil and projects its
                  queue object; the model keeps the creation value in `state` and the queue
                  in `SourceRow.queue` (not projected by the engine)
  :wait-at        `:edges :at` of non-dep edges: spec §2 gives `at` a meaning for dep edges
                  only (re-entry point); the engine leaves 0, the model stores the site index
  :link-pull      `:sources :pull` of a realized link (C0): the engine keeps the realizer of a link
                  that a computation body created for as long as a handle holds the link (a lazy
                  sequence is a value: readers can still pull it), the model has no realizer
                  field; compared while the link is unrealized (a realizer can still start)"
  {:mailbox-state true :wait-at true :link-pull true})

(def ^:dynamic *deviations* pending-deviations)

(defn- canon-validity [v]
  (cond (= v :invalid) :invalid (empty? v) #{} :else (set v)))
(defn- canon-adoption [x]
  (let [b (set (:basis x)) bl (set (:baselines x))] (when (or (seq b) (seq bl)) {:basis b :baselines bl})))

(defn canon
  "Comparison normal form of a projection (either side). Agreed deviations: `:cleanup` keys only; basis/validity/adoption/resources compare as sets; pins with a
  zero count dropped; `ignored-fields` removed; enums as keywords."
  [p]
  (letfn [(rows [t f] (into (sorted-map) (map (fn [[id x]] [id (apply dissoc (f x) (ignored-fields t))])) (get p t)))]
    {:scopes (let [owns (set (concat (keep :owner (vals (:tasks p))) (keep :owner (vals (:sources p)))
                                     (keep :parent (vals (:scopes p)))))
                   used? (fn [id] (contains? owns id))]
               (into (sorted-map)
                     (map (fn [[id x]]
                            (let [x (apply dissoc (update x :kind (partial kw-of scope-kinds)) (ignored-fields :scopes))]
                              ;; a run scope that owns nothing reads as closed (engine session, C1): the
                              ;; engine materializes a run scope on first use (`run-scope!`), and one never
                              ;; materialized is nothing to close, the same as a closed, empty one
                              [id (cond-> x (and (= :run (:kind x)) (not (used? id))) (assoc :open false))])))
                     (:scopes p)))
     :comps (rows :comps #(-> % (update :basis set) (update :validity canon-validity)
                              (update :adoption canon-adoption) (update :inputs inputs-val)))
     :tasks (rows :tasks #(cond-> % (contains? % :inputs) (update :inputs inputs-val)))
     :runs (rows :runs #(-> (merge {:finalizer nil :cleanup-wait nil} %) (update :resources set)
                            (update :act (partial kw-of run-acts)) (update :mode (partial kw-of run-modes))))
     :sources (rows :sources #(cond-> (update % :kind (partial kw-of source-kinds))
                                (and (:mailbox-state *deviations*) (= :mailbox (kw-of source-kinds (:kind %))))
                                (dissoc :state)
                                (and (:link-pull *deviations*) (= :link (kw-of source-kinds (:kind %)))
                                     (pos? (:version %)))
                                (dissoc :pull)))
     ;; O-7: tasks carry no version (§2, the model's deb-version of a task is 0); the engine counts a
     ;; task's completion in its own K.VERSION, which an observe edge on a completed task records
     :edges (rows :edges #(cond-> % (and (:wait-at *deviations*) (not= :dep (:kind %))) (dissoc :at)
                            (and (= :observe (:kind %)) (some? (:seen %)) (contains? (:tasks p) (:debtor %))) (assoc :seen 0)))
     :acts (rows :acts #(-> % (update :mode (partial kw-of act-modes)) (update :members (comp vec (partial sort-by second)))))
     :res (rows :res #(-> % (update :kind (partial kw-of res-kinds)) (update :phase (partial kw-of res-phases))))
     :routers (rows :routers #(-> % (update :state (partial kw-of router-states)) (update :streams vec) (update :pending vec)))
     :cleanup (into (sorted-set) (keys (:cleanup p)))
     :forks (rows :forks identity)
     :pins (into (sorted-map) (remove (comp zero? val)) (:pins p))
     :released (boolean (:released p))
     :close-failures (vec (:close-failures p))
     :next-id (:next-id p)}))

;; C1c stage B: the fork markers (the model's W-OWNED-N / W-NORMALIZE) are not compared row by row: the engine keeps
;; counts, not rows, and projects `:forks {}`. The sidecar's `:owned`/`:normalize` are compared instead
;; (check-observations).
(def row-tables [:scopes :comps :tasks :runs :sources :edges :acts :res :routers])

(def projected-fields
  "The fields a row carries, per table, in both projections (`world->proj` and the engine's
  `verify/projection`); sources are keyed `[:sources kind]` when the kind adds fields
  (`row-fields-key`). `diff` itself compares every field either row carries, a field only one side
  has being a difference (`::absent`); spindel.oracle-fields-test checks that both projections carry
  exactly these fields, so none can drop out of the comparison unnoticed."
  (let [source #{:owner :kind :state :version :open :handles}]
    {:scopes #{:parent :kind :open}
     :comps #{:owner :inputs :body :run :started :epoch :done-epoch :pending :rank :version :result :idle
              :validity :basis :adoption :handles}
     :tasks #{:owner :run :inputs :result :handles :local}
     :runs #{:of :stamp :epoch :scope :act :mode :slice :effect-index :finalizers :finalizer :cleanup-wait
             :resources}
     :sources source
     [:sources :link] (into source #{:rtask :pull :next})
     [:sources :stream] (into source #{:tail})
     :edges #{:kind :creditor :debtor :cont :at :phase :marked :seen :baseline}
     :acts #{:run :mode :members :slots :remaining :cont}
     :res #{:owner :kind :at :phase}
     :routers #{:state :ctl :streams :pending :t :worker :scope :staged :handles}}))

(defn row-fields-key
  "The `projected-fields` key of a row of table `t` (sources: by kind when it adds fields)."
  [t row]
  (let [k (when (= t :sources) [t (kw-of source-kinds (:kind row))])]
    (if (contains? projected-fields k) k t)))

(def legacy-absent-by-sample
  "{sample-file [[table field] ...]}: the fields each recorded sample's engine did not project yet
  (`:started` before the engine projected it, `:local` before Z#77, task `:inputs` in samples 1-3);
  test/spindel/oracle/legacy-absent.edn, checked against the samples by spindel.oracle-fields-test."
  (delay (edn/read-string (slurp "test/spindel/oracle/legacy-absent.edn"))))

(def ^:dynamic *legacy-absent*
  "The fields the engine projection being compared may lack: absent on the engine side they are not
  compared; present, they are. `replay` and `roundtrip` bind it to the sample's entry in
  `legacy-absent-by-sample` for a log `read-log` read (its `:sample` metadata). A log derived from a
  sample in a test (`subvec`, `take`) has lost that name and keeps this default, every field some
  sample lacks; the generated oracle replays the live engine and binds it to #{}."
  #{[:comps :started] [:tasks :local] [:tasks :inputs]})

(def ^:dynamic *legacy-cut-handles*
  "Fork = snapshot: an inherited row's handle count is projected as 0 (verify.cljc `handles`, the model zeroes it at
  `derive-world`). Samples recorded before that project the frozen count. While true, an engine projection's
  computation, task and source rows below the model world's cut (`:base`, carried as metadata by `world->proj`)
  are compared with handles 0. The generated oracle replays the live engine and binds it to false."
  true)

(defn- legacy-cut [ep mp]
  (let [b (or (:base (meta mp)) 0)]
    (if (and *legacy-cut-handles* (pos? b) (map? ep))
      (reduce (fn [p t] (if (map? (get p t))
                          (update p t (fn [rows] (into (empty rows) (map (fn [[id row]] [id (if (and (number? id) (< id b) (map? row) (contains? row :handles)) (assoc row :handles 0) row)])) rows)))
                          p))
              ep [:comps :tasks :sources])
      ep)))

(defn- sample-legacy-absent [log]
  (if-let [f (:sample (meta log))] (set (get @legacy-absent-by-sample f)) *legacy-absent*))

(defn diff
  "Precise differences between two projections (engine first): a vector of
  {:table :id :field :engine :model}; a missing row has :field :row and the row (or nil)."
  [ep mp]
  (let [e (canon (legacy-cut ep mp)) m (canon mp)]
    (vec
     (concat
      (for [t row-tables
            :let [et (get e t) mt (get m t)]
            id (sort (set/union (set (keys et)) (set (keys mt))))
            :let [er (get et id) mr (get mt id)]
            d (cond (nil? er) [{:table t :id id :field :row :engine nil :model mr}]
                    (nil? mr) [{:table t :id id :field :row :engine er :model nil}]
                    ;; the projected fields (`projected-fields`): one a side lacks is a difference,
                    ;; unless the engine side is a recorded sample older than the field (`*legacy-absent*`)
                    :else (for [f (sort (set/union (set (keys er)) (set (keys mr))))
                                :let [ek? (contains? er f) mk? (contains? mr f)]
                                :when (not (and (not ek?) mk? (contains? *legacy-absent* [t f])))
                                :when (or (not= ek? mk?) (not= (get er f) (get mr f)))]
                            {:table t :id id :field f :engine (if ek? (get er f) ::absent)
                             :model (if mk? (get mr f) ::absent)}))]
        d)
      (for [t [:cleanup :pins :released :next-id :close-failures]
            :when (not= (get e t) (get m t))]
        {:table t :id nil :field t :engine (get e t) :model (get m t)})
      ;; §3.1 roots 6 and 5 (`world->proj`): compared when the engine projects them (samples recorded before
      ;; 2026-12-01 do not)
      ;; E4/S4 `:unborn` and `:owed` (W-UNBORN, W-OWED), likewise
      (for [t [:armed-pubs :pending-activation :unborn :owed :mailboxes :pending-puts :stream-credit :credit-positions]
            :when (and (contains? ep t) (not= (get ep t) (get mp t)))]
        {:table t :id nil :field t :engine (get ep t) :model (get mp t)})))))

;; ===========================================================================
;; Items: the model's constructor table, read from the kernel

(defn item-ctors
  "{:tag {:idx n :arity k}} from the kernel's `Item` inductive (constructor order = runtime tag)."
  ([] (item-ctors "Item"))
  ([type-name]
   (let [env ^ansatz.kernel.Env @a/ansatz-env
         ci (.lookup env (ansatz.kernel.Name/fromString type-name))]
     (into {} (map-indexed (fn [i n] (let [c (.lookup env n)]
                                       [(keyword (subs (str n) (inc (count type-name)))) {:idx i :arity (.numFields c)}]))
                           (.ctors ci))))))

(def ctors (delay (item-ctors)))
(def ^:private lexical-ctors (delay (item-ctors "LexicalItem")))
(defn ctor-idx [tag] (:idx (get @ctors tag)))
(defn ctor-tag [idx]
  (if (keyword? idx) idx (some (fn [[t c]] (when (= idx (:idx c)) t)) @ctors)))

(def ^:private stamp-ctors
  "Items whose first field is the acting run's stamp (body effects and completion)."
  #{:create-source :track :arm :create-comp :spawn :await :complete :take :open-scope :create-link
    :put :select :mailbox-take :append-park})

(defn- item [tag & fields] (into [(ctor-idx tag)] fields))
(defn- payload
  "An item field: enum keywords to codes, lists as vectors; `[:opaque x]` (the engine logs the
  raw value of a refused host item, e.g. `[:write 7 [:opaque 5]]`) is x when it is a Nat, else
  0 (the model's values are opaque Nats, A#1; a refused item changes nothing)."
  [x]
  (cond (keyword? x) (item-codes x)
        (and (sequential? x) (= :opaque (first x))) (let [v (second x)] (if (nat-int? v) v 0))
        (sequential? x) (vec x)
        :else x))

(defn- row-of [p t id] (get-in p [t id]))

(def engine-adapters
  "Engine-shaped payloads (log samples of 2026-11-03) -> model items, per tag. `ctx` =
  {:w model world before, :post engine projection after the commit, :prev engine projection
  before}. Returns {:item model-item} or {:marker kind :run r}. Delete an entry once the engine
  emits the step.clj table order for that tag (the table order is recognised by arity first,
  see `adapt`; same-arity engine shapes with the same field meaning go through that path:
  create-source-top, complete with a value, spawn [r site k] (site = opaque body))."
  {;; [:create-comp-top c]: owner, inputs, body from the committed row
   :create-comp-top (fn [{:keys [post]} [c]]
                      (let [row (row-of post :comps c)]
                        {:item (item :create-comp-top (nil0 (:owner row)) c (inputs-val (:inputs row)) (nil0 (:body row)))}))
   ;; [:create-comp r site c]
   :create-comp (fn [{:keys [post]} [rid _site c]]
                  (let [row (row-of post :comps c)]
                    {:item (item :create-comp rid c (inputs-val (:inputs row)) (nil0 (:body row)))}))
   ;; [:spawn-top k]: the owner scope from the committed row, body opaque (0)
   :spawn-top (fn [{:keys [post]} [k]]
                {:item (item :spawn-top (or (:owner (row-of post :tasks k)) s/root-scope-id) 0 k [] false)})
   ;; [:observe d e]: callback not projected (0 = the restart code the engine projects)
   :observe (fn [_ [d e]] {:item (item :observe d 0 e)})
   ;; [:track r x e] (computation) / [:track r x] (task snapshot): cont from the committed edge;
   ;; a reused site edge allocates nothing
   :track (fn [{:keys [w post]} [rid x e]]
            (let [cont (get-in post [:edges e :cont])
                  k (if (or (nil? cont) (= :restart cont)) 0 cont)
                  fresh (if (and e (not (s/edge-has w e))) e (:next-id w))]
              {:item (item :track rid x k fresh)}))
   ;; [:complete r tag] without a value (sample 1): the value from the committed entity; no
   ;; recorded decision (chg false)
   :complete (fn [{:keys [post]} [rid tag v]]
               (let [x (:of (row-of post :runs rid))
                     res (or (:result (row-of post :comps x)) (:result (row-of post :tasks x)))]
                 {:item (item :complete rid (item-codes tag) (or v (second res) 0) false)}))
   ;; [:await r ds mode a]: cont from the committed activation (0 when the fast path removed
   ;; it); `mine` = the task debtors owned by r's scope (the engine's loser rule)
   :await (fn [{:keys [w post]} [rid ds mode aid]]
            (let [scope (:scope (s/run-find w rid))
                  mine (vec (distinct (filter #(= scope (:owner (s/task-find w %))) ds)))]
              {:item (item :await rid (vec ds) (item-codes mode) (nil0 (get-in post [:acts aid :cont])) aid mine)}))
   ;; [:dispatch c r]: T5 for first demand, T11 for a replacement (including invalid idle demand)
   :dispatch (fn [{:keys [w]} [c rid]]
               (let [row (s/comp-find w c)]
                 {:item (if (and row (en/startable w row)) (item :start c rid) (item :dispatch-comp c rid))}))
   ;; [:start r]: a task run's first slice = the scheduling choice (applied before r's next
   ;; body effect, where the engine's slice begins)
   :start (fn [_ [rid]] {:marker :schedule :run rid})
   ;; [:resume a]: the resumed run's slice (the model resumed the activation at the fill)
   :resume (fn [{:keys [prev]} [aid]] {:marker :resume :run (get-in prev [:acts aid :run])})})

(def table-aliases
  "Engine tag -> model constructor, where the names differ (table format)."
  {:dispatch :dispatch-comp})

(defn- add-inputs
  "`[:spawn st body fresh]` / `[:spawn-top scope body fresh]` (sample 3, before the inputs field):
  the model's T4 takes the task inputs as a field; none logged = []. Z#77: the engine logs the fork-local
  option as a trailing `true` only for a fork-local task (`[:spawn st body fresh inputs true]`), so a
  4-field item is an unmarked one (local false)."
  [tag]
  (fn [_ args]
    (let [args (vec (map payload args))]
      {:item (into [(ctor-idx tag)] (case (count args) 3 (conj args [] false) 4 (conj args false) args))})))

(defn retire-local-item
  "Z#77 `[:retire-local]` (T28): the model's item carries the error value v (::forked with
  `:fork-local? true`) the retired tasks without a result get. The engine logs no payload: v is read off
  the commit's projection, the result of a task that had none in the model world before (0 when no task
  got one; the engine gives every task of one commit the same error value, e758834)."
  [{:keys [w post]} args]
  (if (seq args)
    {:item (item :retire-local (payload (first args)))}
    (let [pending (set (keep #(when (= s/res-none (:tag (:result %))) (:id %)) (:tasks w)))
          vs (keep (fn [[k row]] (let [[tag v] (:result row)]
                                   (when (and (contains? pending k) (= :err tag)) v)))
                   (:tasks post))]
      {:item (item :retire-local (or (first vs) 0))})))

(defn- inputs-list
  "`[:create-comp(-top) x c inputs body]` with inputs a single interned Nat (sample 3): the
  model's inputs are a list."
  [tag]
  (fn [_ [x c i b]] {:item (item tag (payload x) c (inputs-val i) (payload b))}))

(defn- take-item
  "`[:take r x a]` (engine): the model's take carries the activation's continuation (from the
  committed activation; 0 when the take was served at once)."
  [{:keys [post]} [rid x aid]]
  {:item (item :take rid x (nil0 (get-in post [:acts aid :cont])) aid)})

(defn- router-create-item
  "§4.3 `[:router-create r R ctl T K S dec]`: in a run (r /= 0) the model's `router-create r R`; on the host
  `router-create-top S R`, refused with R = 0 (behind T21); `[:sealed o]`: `router-sealed S R o`."
  [_ [rid x _ctl _t _k scope dec]]
  {:item (cond (sequential? dec) (item :router-sealed scope x (payload (second dec)))
               (pos? rid) (item :router-create rid x)
               :else (item :router-create-top scope x))})

(defn- router-sub-item
  "§4.3 `[:router-sub st R d dec]`, the sub's own decision: `[:enqueue e]` (0, the control element), `[:late a]`
  (1, T's alias), `[:sealed l o a]` (2, the error and the alias; l = next-id), `:refused` (3)."
  [_ [st x d dec]]
  {:item (if (= :refused dec)
           (item :router-sub st x d 3 0 0)
           (let [[k a b c] dec]
             (case k
               :enqueue (item :router-sub st x d 0 (payload a) 0)
               :late (item :router-sub st x d 1 (payload a) 0)
               :sealed (item :router-sub st x d 2 (payload b) (payload c)))))})

(def table-adapters
  "Table-format items the model cannot take verbatim (delete when the engine catches up)."
  {:router-create router-create-item
   :router-sub router-sub-item
   ;; `[:router-serve R d s p fresh?]`: the model reads fresh? off s (= next-id)
   :router-serve (fn [_ [x d s v _fresh]] {:item (item :router-serve x d s (payload v))})
   :spawn (add-inputs :spawn) :spawn-top (add-inputs :spawn-top)
   :retire-local retire-local-item
   :create-comp (inputs-list :create-comp) :create-comp-top (inputs-list :create-comp-top)
   :take take-item
   ;; a refused fire is logged as `[:resource-fire z]` (engine `refuse!`, sample 9 commit 21: the
   ;; resource is cancelling): the model's T18 refuses it whatever the payload (ok, 0)
   :resource-fire (fn [_ [z]] {:item (item :resource-fire z 1 0)})
   ;; a refused await is logged as `[:await r ds mode a]` (sample 44: ::cycle), `a` the id the
   ;; activation would have taken; the model's T6 refuses before it reads the cont or `mine`
   :await (fn [ctx args] ((engine-adapters :await) ctx args))})

;; the legacy logs carry the same `[:take r x a]` shape; legacy `[:spawn r site k]` has no inputs
(alter-var-root #'engine-adapters assoc :take take-item :spawn (add-inputs :spawn))

;; §11.4 recorded comparison outcomes. Where the engine decides by comparing user values, its item
;; ends with the outcome of that one comparison, :equal or :changed, and still carries the raw
;; identity IDs. On :equal the adapter hands the model the entity's own pre-transition Nats from the
;; model world before the item, so the model's Nat comparison (T3/T4 `nat-list-eq`, T12 `res-same`)
;; agrees with the engine without comparing values. T12 also takes the decision itself (the item's
;; `chg`, `res-keep`): value IDs are identities, and distinct objects can share one (the engine's
;; control signals 1/2, a JS NaN), so a :changed completion may carry the cached value's ID.
;; The engine's equality is trusted: a comparison that answered wrongly is invisible here.
;; Recorded outcomes are a table-format feature (`adapt` refuses them in the :legacy format).

(defn- complete-outcome
  "`[:complete r tag v ctl ev]`: every T12 item of the current engine. ctl is the control channel
  (1 the engine's cancelled signal, 2 its closed signal, else 0; v is then the value's own identity
  ID), ev the cutoff's outcome for a current computation run (:equal / :changed, a comparison that
  threw counts as :changed) or :none (a task run, a stale computation run: no comparison).
  `[:complete r tag v ev]` (round-3 table items, ctl 0). The model's value is the cached value of
  r's computation in the model world before on :equal, else ctl when it is a control signal, else
  v; its `chg` is ev = :changed."
  [{:keys [w]} [rid tag v & more]]
  (let [[ctl ev] (if (= 2 (count more)) more [0 (first more)])
        cached (when (= :equal ev) (some->> (s/run-find w rid) :of (s/comp-find w) :result :val))]
    {:item (item :complete rid tag (cond (some? cached) cached (pos? ctl) ctl :else v) (= :changed ev))}))

(defn- create-comp-outcome
  "`[:create-comp r c inputs body ev]`, an adoption in a computation run: ev is the outcome of the
  capture (and path) comparison. :equal gives the model computation c's own inputs."
  [{:keys [w]} [rid c inputs body ev]]
  (let [own (when (= :equal ev) (:inputs (s/comp-find w c)))]
    {:item (item :create-comp rid c (if (some? own) (vec own) (inputs-val inputs)) body)}))

(defn- spawn-outcome
  "`[:spawn r body k inputs :equal]`, a re-spawn: the capture comparison accepted task k, whose own
  inputs the model gets (a re-spawn is never fork-local)."
  [{:keys [w]} [rid body k inputs ev]]
  (let [own (when (= :equal ev) (:inputs (s/task-find w k)))]
    {:item (item :spawn rid body k (if (some? own) (vec own) (inputs-val inputs)) false)}))

(def outcome-adapters
  {:complete complete-outcome :create-comp create-comp-outcome :spawn spawn-outcome})

(defn log-format
  "`:table` (engine >= ca72c3b: step.clj payload order, `[:schedule r]` items) or `:legacy`
  (the samples of 2026-11-03 21:59/22:24: engine-shaped payloads, `:start r`/`:resume a`)."
  [log]
  (if (some #(#{:resume} (first (:item %))) log) :legacy
      (if (some #(= :schedule (first (:item %))) log) :table :legacy)))

(defn adapt
  "Engine item -> {:item model-item} | {:marker kind :run r} | {:skip tag}. Both formats first
  try the step.clj table (constructor name, aliased, and arity)."
  [fmt ctx [tag & args]]
  (let [mailbox? (fn [x] (= s/sk-mailbox (:kind (s/source-find (:w ctx) x))))
        bounded? (fn [x] (and (:mail-format? ctx) (mailbox? x) (pos? (:max (s/source-find (:w ctx) x)))))
        mtag (if (= fmt :table) (get table-aliases tag tag) tag)
        c (get @ctors mtag)
        args (vec args)
        initial (nth args 2 nil)]
    (cond
      (and (#{:create-source :create-source-top} tag) (vector? initial) (= :capacity (first initial)))
      (let [[owner kind [_ n] fresh] args]
        ;; The scalar World has a single tail and cannot encode a fan-out.
        ;; Refuse explicitly before constructing a SourceRow with a non-Nat max.
        (when (and (= kind :stream) (vector? n))
          (throw (ex-info "Full World replay does not model coordinated stream links"
                          {:type ::unsupported-coordinated-stream :source fresh})))
        {:item (item tag owner (payload kind) (if (= kind :stream) n (inc' n)) fresh)})
      (= tag :append-park) {:item (into [tag] args)}
      (= tag :stream-read) {:item (into [tag] args)}
      (and (= tag :append) (:credit-format? ctx)
           (pos? (or (:max (s/source-find (:w ctx) (first args))) 0)))
      {:item (into [:credit-append] args)}
      (= tag :put)
      (let [[run x v k fresh] args]
        {:item [:put run [[:put x (payload v)]] (payload k) fresh]})
      (= tag :select)
      (let [[run arms k fresh winner] args]
        {:item [:select run arms (payload k) fresh winner]})
      (and (= tag :close) (mailbox? (first args)))
      {:item [:mailbox-close (first args)]}
      (and (= tag :post) (bounded? (first args)))
      (let [[x v] args] {:item [:mailbox-post x (payload v)]})
      (and (= tag :take) (bounded? (second args)))
      (let [[run x k fresh] args] {:item [:mailbox-take run [[:take x]] (payload k) fresh]})
      ;; an item ending in a recorded outcome (§11.4), before the arity match: a marked re-spawn
      ;; has the arity of a fork-local one
      (and (outcome-adapters tag) (#{:equal :changed :none} (peek args)))
      (if (= fmt :legacy)
        (throw (ex-info (str "a recorded comparison outcome is a table-format feature; " (pr-str (into [tag] args))
                             " is in a log read as :legacy")
                        {:format fmt :item (into [tag] args)}))
        ((outcome-adapters tag) ctx args))
      ;; an unmarked T12 item `[:complete r tag v]` (logs before the recorded decision): chg false
      (and (= mtag :complete) (= 3 (count args))) {:item (into [(:idx c)] (conj (mapv payload args) false))}
      (and (#{:create-comp :create-comp-top} mtag) (= 4 (count args)) (not (sequential? (nth args 2))))
      ((inputs-list mtag) ctx args)
      (and c (= (count args) (:arity c))) {:item (into [(:idx c)] (map payload args))}
      (and (= fmt :table) (table-adapters tag)) ((table-adapters tag) ctx args)
      (and (= fmt :legacy) (engine-adapters tag)) ((engine-adapters tag) ctx args)
      ;; layer 2: `[:fork-host c]` takes the child world's id from the allocator and changes no
      ;; table of the parent (the marker is the child cell's, notes/LAYER2.md §3)
      (= tag :fork-host) {:bump (first args)}
      ;; `[:fork r c]` (the effect): the delivery carrier's id and the child's, no table change
      ;; in the parent, whose run keeps its slice, but the count (C1c stage B): a marker c owned by the
      ;; run's current scope, in own-child!'s counting branch
      (= tag :fork) {:bump (second args) :fork-run (first args)}
      ;; C1c stage B (spindel.owned): `[:owned-done s child]` and the drain `[:normalize]`
      (or (and (= :finally-enter tag) (= 2 (count args)))
          (#{:finalizer-enter :await-finalization :cleanup-complete :finalizer-exit} tag)) {:lexical tag}
      (= tag :owned-done) {:owned-done (vec args)}
      (= tag :normalize) {:normalize true}
      ;; Application state is opaque. Check the full engine projection at
      ;; each write against the unchanged model world, without re-syncing.
      (and (= fmt :table) (= tag :world-state) (= 3 (count args)) (:post ctx))
      {:marker :world-state}
      ;; §4.4: a command refused for a handle-local reason (released handle, unbound, lineage) is a projected
      ;; diagnostic: no model item, no re-sync; `check-handle-evidence` checks its stamped evidence
      (= tag :refused-local) {:diagnostic tag}
      ;; §2.5: a conditional write whose comparison failed changed nothing; `[:cas-stale s v]` (the row, the version
      ;; the comparison read) is a projected diagnostic, neither accepted nor refused: no model item, no re-sync
      (= tag :cas-stale) {:diagnostic tag}
      :else {:skip tag})))

;; The `(fork)` effect, child side (notes/LAYER2.md L3): the forking run's copy is parked at the
;; effect and resumed with `[:child nil]`. In layer-1 items that is a resource the run arms and
;; that fires and is acknowledged at once (T17/T6, T18, T15): the run is active, out of its slice,
;; and its next item is `[:schedule r]`. The engine reserves the three ids in T17's order and
;; counts the effect in the child's run.
(defn inherit
  "A derived world's first state (layer 2's `inherit-world`): the item `[:inherit z]` (no own publication,
  pending activation z, Rule R); z = 0 for a fork, the savepoint's resource for an instance."
  [w z]
  (:world (en/world-step w (item :inherit z))))

(defn derive-world
  "A derived world's state at creation (layer 2's `derive-world`): the cut first (`sys/cut-world`: `base` := the
  allocator, fork = snapshot; the runtime's cut is the derived world's id, allocated there, so the rows below it are
  exactly the rows whose creator is another world), then `w` unchanged when it holds runs of fork-local tasks
  (`sys/has-local`: its first entry is `[:retire-local]`, and `inherit` follows in that commit, spec §8.1 F6), else
  `inherit` at once."
  [w z]
  (let [w (sys/cut-world w)]
    (if (sys/has-local w) w (inherit w z))))

(defn first-commit-items
  "The model items that follow the first commit's item of a derived world made from `base` (layer 2's
  `retire-cell`: T28, then `inherit`): `[[:inherit z]]` when `base` holds fork-local runs, else none."
  [base z]
  (when (sys/has-local base) [(item :inherit z)]))

(defn- gate-entry?
  "A log entry made inside the world's gate: every committed item (accepted or refused). A derived world that is
  never entered (spec F6) has an empty log and no first gate entry."
  [e]
  (vector? (:item e)))

(defn t28-first?
  "The log's first gate entry is T28 `[:retire-local]`."
  [log]
  (let [e (first log)] (and (gate-entry? e) (= :retire-local (first (:item e))))))

(defn t28-flag
  "Spec §8.1 F6 at a derived world's first gate entry: `:t28-missing` when the model expects T28 (its base holds
  fork-local runs, `first-items`) and the first gate entry is another item; `:t28-unexpected` when the first gate
  entry is T28 but the model's base holds none (`derived?` without `first-items`). nil when they agree or the
  world was never entered (empty log)."
  [log first-items derived?]
  (when (gate-entry? (first log))
    (cond (and (seq first-items) (not (t28-first? log))) :t28-missing
          (and derived? (empty? first-items) (t28-first? log)) :t28-unexpected)))

(def body-fork-ids
  "The ids a body fork `[:fork r c]` takes before its child's id c: the child's resource, activation and wait
  edge (`fork-effect`, T17's order)."
  3)

(defn fork-effect
  "The world of `[:fork r c]`'s child before it is derived, from the parent's world before the fork commit:
  {:world :accepted}. The fork effect's items (layer 2's `fork-effect-world`)."
  [w-pre r]
  (let [z (:next-id w-pre)
        st (:stamp (s/run-find w-pre r))
        steps (reductions (fn [o it] (en/world-step (:world o) it)) {:world w-pre :accepted true}
                          [(item :arm st s/rk-offload 0 z) (item :resource-fire z 1 0) (item :resource-ack z)])]
    {:world (:world (last steps)) :accepted (every? :accepted steps)}))

(defn fork-child
  "The child's world of `[:fork r c]`, from the parent's world before the fork commit:
  {:world :accepted}. The fork effect's items, then `derive-world` (layer 2's `fork-effect-child`)."
  [w-pre r]
  (update (fork-effect w-pre r) :world derive-world 0))

(defn skip-to
  "`w` with its allocator raised to `n` (`spindel.skip/skip-ids`: iterated `bump`, which keeps
  `inv` (`spindel.top/inv-bump`) and is a step of `WorldReach` and `SysReach`). The worlds of a family draw their ids from one allocator, so a world's log shows
  `next-id` jump between its own items."
  [w n]
  (loop [w w] (if (< (:next-id w) n) (recur (s/bump w)) w)))

(defn skip-relatives
  "F7: `w`'s allocator raised toward `n` through the ids the world did not take for itself (`ev`, the
  entry's recorded `:relative-ids`: the family's other worlds' ids and the ids naming a world, such
  as a savepoint basis taken after its arm or a fork whose `init-state` threw), stopping at the
  first id that is the world's own. Replay skips the shared
  counter only on that evidence: an id the world itself took is the model's to allocate, so a local
  over-allocation stays a divergence."
  [w n ev]
  (loop [w w] (if (and n (< (:next-id w) n) (contains? ev (:next-id w))) (recur (s/bump w)) w)))

(def mail-ctors (delay (item-ctors "MailItem")))

(defn mail-item [[op run arms k fresh winner]]
  (let [ctor (fn [tag & args] (into [(:idx (get @mail-ctors tag))] args))
        [_ x v] (when (vector? arms) (first arms))]
    (case op
      :mailbox-close (ctor :shut run)
      :mailbox-post (ctor :offer run arms)
      :mailbox-take (ctor :consume run x k fresh)
      :put (ctor :put run x v k fresh)
      :select (ctor :select run (mapv (fn [[kind id value]]
                                       (mb/->MailArm id (if (= :put kind) (inc value) 0))) arms)
                    k fresh (if (nil? winner) 0 (inc winner))))))

(def stream-ctors (delay (item-ctors "StreamItem")))

(defn stream-item [[op & fields]]
  (let [ctor (fn [tag args] (into [(:idx (get @stream-ctors tag))] args))]
    (case op
      :credit-append (ctor :offer fields)
      :append-park (ctor :park fields)
      :stream-read (ctor :advance (update (vec fields) 3 #(mapv (partial apply stream/->Refill) %))))))

(defn- raw-step [w it]
  (cond
    (#{:credit-append :append-park :stream-read} (first it)) (stream/credit-raw w (stream-item it))
    (keyword? (first it)) (mb/mail-raw w (mail-item it))
    :else (en/raw w it)))

(defn align
  "Family logs: the allocator before `it`, from the committed projection: the largest value at
  or above the model's, reached through relatives' ids only (`skip-relatives`), from which the
  item is accepted and ends at the projection's `next-id` or at a relative's id the item's own
  ids precede (the item itself takes at most 8 ids). `w` when there is none."
  [w it proj ev]
  ;; A selection or refill can allocate more than the ordinary alignment
  ;; window. The first id is evidence of the entire contiguous block.
  (cond
    (#{:select :put :mailbox-take} (first it)) (skip-relatives w (nth it 4) ev)
    (= :append-park (first it)) (skip-relatives w (nth it 5) ev)
    (and (= :stream-read (first it)) (seq (nth it 4))) (skip-relatives w (get-in it [4 0 1]) ev)
    :else
    (or (when-let [n (:next-id proj)]
        (first (for [k (range 9)
                     :let [m (- n k)]
                     :when (>= m (:next-id w))
                     :let [w2 (skip-relatives w m ev)]
                     :when (= m (:next-id w2))
                     :let [o (en/then-rule-r (raw-step w2 it))]
                     :when (and (:accepted o) (= n (:next-id (skip-relatives (:world o) n ev))))]
                 w2)))
        w)))

(defn implicit-finally
  "Recover the region count of archived logs that predate explicit boundary items. Before an
  item, the finalizer list of the run that executes it (the item's stamp run, or a run holding
  the slice) is set to the count the engine projects after the commit. Returns the edited
  world, or nil when nothing changes."
  [w post model-item]
  (let [st (when (stamp-ctors (ctor-tag (first model-item))) (second model-item))
        runs (filter #(and (or (= st (:stamp %)) (:slice %))
                           (when-let [er (get-in post [:runs (:id %)])]
                             (not= (count (:finalizers er)) (count (:finalizers %)))))
                     (:runs w))]
    (when (seq runs)
      (reduce (fn [w x] (s/run-upd w (:id x) (fn [row] (assoc row :finalizers
                                                              (opaque-finalizers (count (get-in post [:runs (:id x) :finalizers])))))))
              w runs))))

(defn implicit-cleanup
  "Finally exits inside a cleanup slice (B3/B8, legacy logs without finally items): the engine's
  `[:finalize r]` commits before its cleanup slice runs, and that one slice runs every finally
  block (Z#35) and retires R, with no item. A model run that is unwinding and holds the slice
  gets `finally-exit` items until its count is the engine's (0 when the engine retired it);
  the slice's return is `implicit-exits`. Returns the model items."
  [w post]
  (vec (mapcat (fn [x]
                 (let [n (count (:finalizers x))
                       m (count (get-in post [:runs (:id x) :finalizers]))
                       k (- n m)]
                   (when (pos? k) (mapcat (fn [_] [(item :finally-exit (:stamp x)) (item :finally-leave (:stamp x))]) (range k)))))
               (filter #(and (:slice %) (= s/mode-unwinding (:mode %))) (:runs w)))))

(defn implicit-exits
  "The return of a cancelled run's slice (Z#35: after its last finally block, which runs after
  the `finally-exit` committed at the block's start): the engine logs no item, its projection
  just shows the run without the slice (or retired). Before an item, every model run that is
  done, holds the slice and has no open region gets `[:slice-exit r]` when the engine's
  projection after the item shows it without the slice. Returns the model items."
  [w post]
  (vec (for [x (:runs w)
             :when (and (= s/act-done (:act x)) (:slice x) (empty? (:finalizers x))
                        (not (get-in post [:runs (:id x) :slice])))]
         (item :slice-exit (:id x)))))

(defn implicit-schedule
  "The scheduling choice the engine makes on entering a slice: before a body effect or
  completion of run `st` that does not hold the slice (active, normal), the model needs [schedule st]."
  [w model-item]
  (when (stamp-ctors (ctor-tag (first model-item)))
    (let [st (second model-item)]
      (when-let [run (first (filter #(= st (:stamp %)) (:runs w)))]
        (when (and (not (:slice run)) (= s/act-active (:act run)) (= s/mode-normal (:mode run)))
          (item :schedule (:id run)))))))

;; ===========================================================================
;; One checked model step: honest flags + invariant tripwire

(def ^:dynamic *e4-released*
  "Bound by `replay` to a volatile its E4 branch sets: from that commit on the replayed world is an instance
  discarded by E4, the replay's classification of layer 2's `cq` exemption (a released unborn cell). Unbound
  (nil) outside a replay: no world is E4-released there."
  nil)

(defn flags
  "Rule R's honest hypotheses (rule.clj/engine.clj) and the compiled tripwire for an accepted
  raw world `rw` and the step's result `w'`."
  [rw w']
  (let [n (r/normalize (r/rule-r-last-input rw))
        before (rt/live n)
        after (rt/live w')
        before-ids (:visited before)
        after-ids (:visited after)
        before-cleanup (rt/cleanup-rows n)
        after-cleanup (rt/cleanup-rows w')
        before-storage (rt/storage-with n before-ids)
        after-storage (rt/storage-with w' after-ids)]
    {:rule-r-safe (r/rule-r-safe rw)
     :live-converged-pre (:converged before)
     :live-converged (:converged after)
     :normalized (r/normalized-with n before-ids)
     :filter-safe (r/filter-safe-for (fn [y] (rt/keep-with n before-ids before-cleanup before-storage y)) n)
     :no-orphans (r/no-orphans w')
     :inv-sample (ed/well-formed w')
     :acts-alive (casc/acts-alive rw)
     :ga (acts/acts-parked w')
     ;; I3 as qworld's `i3` (tbl-all (keep-fn w) all-ids), with keep-fn's live list, cleanup rows and
     ;; storage computed once (keep-fn = keep-with w (live-list w) (cleanup-rows w) (storage w))
     :i3 (s/tbl-all (fn [y] (rt/keep-with w' after-ids after-cleanup after-storage y)) (s/all-ids w'))
     :i4 (every? #(or (= s/act-done (:act %)) (reach/reach-mem (:id %) after-ids)) (:runs w'))
     :step-normalized (r/normalized-with w' after-ids)
     :inv-all (inv/inv-all w')
     ;; the spec's literal readings of I1/I5/I7/I8/I9/I10 (hold since the alignment pass; I5's
     ;; dep part since Z#48: T7 on a closed source consumes its edge)
     :lit-all (every? true? [(inv/lit-i1-scope w') (inv/lit-i10-current w') (inv/lit-i7-basis w')
                             (inv/lit-i8-sources w') (inv/lit-i8-runs w') (inv/lit-i9-res w')
                             (inv/lit-i5-dep-final w')])
     ;; P10's state tripwire: every alive normal task run's current scope is open, so the model-only
     ;; guard `cur-closed` (I8) cannot refuse a spawn or creation the engine accepts
     :cur-open-ok (i8/cur-open-ok w')
     ;; I14's part of `inv` (`inv-all` has none): the validity graph is acyclic, witnessed by the
     ;; ordered (stamp, crank) entries
     :i14 (i14/i14-ordered w')
     ;; GK's savepoint clause and its companion (spindel.completion.savepoint-owner): an armed savepoint's owner run
     ;; is alive and no computation's run; once released, no savepoint is armed (root 6 empty after T21)
     :savepoint-owner-alive (svo/savepoint-owner-alive-rest w')
     :savepoints-revoked (quiet/savepoints-revoked-rest w')
     ;; GK's router clause: once released, no router is running and none holds an allowance (T21's sweep)
     :routers-revoked (quiet/routers-revoked-rest w')
     ;; routers-live (a conjunct of quiet-world-inv): a running router's worker task has a run that is not done, or
     ;; the world is unborn and the obligation is owed; its worker is its ID + 4, and a router not running names none.
     ;; Read on every ordinary item's result; a world the replay has discarded by E4 is exempt, as layer 2's `cq`
     ;; exempts the released unborn cell (its owed obligations are dropped unexecuted)
     :routers-live (or (boolean (some-> *e4-released* deref)) (rl/routers-live-rest w'))}))

(defn- failed-flags [raw final]
  (when (:accepted raw)
    (vec (keep (fn [[flag ok]] (when-not (true? ok) flag)) (flags (:world raw) final)))))

;; The activation disappears on resume. Compare the delivery against the
;; pre-commit queue and winning wait edge, independently of opaque task results.
(defn- peer-delivery [w edge result]
  (let [a (s/act-find w (:creditor edge))]
    [(:run a) (when (= s/am-select (:mode a))
                (some #(when (= (:id edge) (:edge %)) (:idx %)) (:members a)))
     result]))

(defn- expected-mail-deliveries [w [tag r operand :as item]]
  (let [idx (when (= tag :select) (peek item))
        [op x v] (case tag
                   :select (get operand idx)
                   :post [:put r operand]
                   :close [:close r]
                   :put [:put operand (nth item 3)]
                   :take [:take operand])
        source (when x (s/source-find w x))]
    (when (= s/sk-mailbox (:kind source))
      (case op
        :close (->> (:edges w)
                    (filter #(en/waiter-ok w x %))
                    (sort-by :id)
                    (map #(peer-delivery w % (if (pos? (:send-code %)) :refused :closed)))
                    (reduce (fn [seen [run :as result]]
                              (if (contains? seen run) seen (assoc seen run result))) (sorted-map))
                    vals (sort-by first))
        :put (let [receiver (s/edge-find w (mb/mail-peer w x false))]
               (cond-> []
                 (and (:open source) receiver) (conj (peer-delivery w receiver v))
                 (and (not= tag :post) (or (not (:open source)) (mb/mail-can-send w source)))
                 (conj [r idx (if (:open source) :accepted :refused)])))
        :take (when (st/run-current w r)
                (let [sender (s/edge-find w (mb/mail-peer w x true))
                      queue (seq (:queue source))]
                  (cond-> []
                    sender (conj (peer-delivery w sender :accepted))
                    (or queue sender (not (:open source)))
                    (conj [r idx (cond queue (first queue)
                                       sender (dec (:send-code sender))
                                       :else :closed)]))))))))

(defn- filled-links
  "Positions delivered by this item, in slot order. A ready any stops at
   its first winner, and all stops on its first failure. Host waits in a
   fork retain demand but their callbacks belong to the originating world."
  [before init [op x ds mode :as item]]
  (case op
    (:host-await :observe) [x]
    :await
    (when (st/run-current before x)
      (reduce (fn [out d]
                (if (en/fast-ready before d)
                  (cond
                    (= s/res-err (:tag (st/deb-result before d))) (reduced out)
                    (= mode :any) (reduced [d])
                    :else (conj out d))
                  out)) [] ds))
    (:append :stream-read)
    (when (or (= op :append) (seq (nth item 4)))
      (let [tail (:tail (s/source-find before x))]
        (when (some (fn [e]
                      (and (= tail (:debtor e))
                           (if (s/host-cred e)
                             (not (and init (s/edge-find init (:id e))))
                             (some #(and (s/mem-has (:id e) (:members %))
                                         (en/act-receives before %)) (:acts before)))))
                    (:edges before))
          [tail])))
    nil))

(defn- pending-reads
  "Infer the required follow-up commits independently of the logged
   credits. Repeated and out-of-order reads cannot release credit twice."
  [pending before after init item]
  (reduce (fn [queue d]
            (let [p (s/source-find after d)
                  x (when (= s/sk-link (:kind p)) (:tail p))
                  source (when (and x (pos? x)) (s/source-find after x))]
              (if (and source (stream/credit-open source) (pos? (:next p))
                       (>= (:max p) (:state source))
                       (not-any? (fn [[id _ idx]] (and (= id x) (> idx (:max p)))) queue))
                (conj queue [x d (inc (:max p))])
                queue)))
          (if (= :stream-read (first item)) (vec (next pending)) (or pending []))
          (filled-links before init item)))

(defn- reads-at-cut [log from init]
  ;; A replay may start between a delivery and its last refill. Recover
  ;; the outstanding reads from the projections of just that turn.
  (when (and (pos? from) (= :stream-read (get-in log [from :item 0])))
    (let [start (loop [i (dec from)]
                  (if (and (pos? i) (= :stream-read (get-in log [i :item 0])))
                    (recur (dec i)) i))
          prior (some :proj (rseq (subvec log 0 start)))]
      (loop [i start w (if prior (resync prior) (or init s/empty-world)) pending []]
        (if (= i from)
          pending
          (let [{:keys [item proj]} (nth log i)
                after (resync proj w)]
            (recur (inc i) after (pending-reads pending w after init item))))))))

;; Reconstruct the writers from the pre-state, independently of the
;; activation results logged by the engine. A scope can close a writer’s
;; stream and cancel that writer in the same item.
(defn- stream-delivery-diffs [before after {:keys [item accepted stream-deliveries]}]
  (when (and accepted
             (or (seq stream-deliveries)
                 (some #(and (= s/sk-stream (:kind %)) (pos? (:max %))) (:sources before))))
    (let [[tag x _ _ writes] item
          logged (set (map first stream-deliveries))
          writers (for [e (sort-by :id (:edges before))
                        :when (and (pos? (:send-code e)) (en/waiter-ok before (:debtor e) e))
                        :let [s (s/source-find before (:debtor e))]
                        :when (and (= s/sk-stream (:kind s)) (:open s))]
                    [(:id s) (:run (s/act-find before (:creditor e)))])
          refill (when (= tag :stream-read)
                   (take (count writes) (for [[id run] writers :when (= id x)] [run true])))
          closed (for [[id run] writers
                       :when (and (not (:open (s/source-find after id)))
                                  (or (logged run) (= s/act-active (:act (s/run-find after run)))))]
                   [run false])
          expected (vec (sort-by first (concat refill closed)))
          actual (vec (sort-by first stream-deliveries))]
      (when (not= actual expected)
        [{:table :stream-deliveries :engine actual :model expected}]))))

(defn- mail-diffs [before after {:keys [item proj accepted mail-deliveries mail-closures]}]
  (when (and accepted (contains? proj :mailboxes))
    (let [op (first item)
          direct (when (#{:post :put :take :select} op)
                   (expected-mail-deliveries before item))
          ;; Nested scopes may retire in a different order from their
          ;; creation. Use the logged close order, and derive the winning
          ;; wait edge at each source independently from the pre-state.
          closed? (fn [id]
                    (let [s (s/source-find before id)]
                      (and (= s/sk-mailbox (:kind s)) (:open s)
                           (not (:open (s/source-find after id))))))
          active? (fn [rid] (= s/act-active (:act (s/run-find after rid))))
          logged (set (map first mail-deliveries))
          implicit (for [id mail-closures
                         [rid :as result] (expected-mail-deliveries before [:close id])
                         ;; The same item can cancel a run before or after
                         ;; closing its mailbox. Validate any transient wake
                         ;; it reports, and require every surviving wake.
                         :when (or (active? rid) (logged rid))]
                     result)
          expected (->> (concat direct implicit) (group-by first) vals (map first) (sort-by first) vec)
          actual (vec (sort-by first mail-deliveries))
          ;; A missing closure and its missing result must not cancel out.
          missing (some (fn [a]
                          (when (and (active? (:run a)) (not (logged (:run a))))
                            (some (fn [m]
                                    (let [e (s/edge-find before (:edge m))]
                                      (when (and (= s/ek-wait (:kind e)) (closed? (:debtor e)))
                                        (:run a))))
                                  (:members a))))
                        (:acts before))]
      (cond-> []
        (or missing (not= expected actual))
        (conj {:table :mail-deliveries :engine actual :model expected :missing-run missing})
        (or (not= (count mail-closures) (count (set mail-closures)))
            (not-every? closed? mail-closures))
        (conj {:table :mail-closures :engine mail-closures :field :invalid-close})))))

(defn step-checked
  "world-step plus flags: {:world :accepted :failed-flags :raw}, :raw the raw transition's world."
  [w it]
  (let [raw (raw-step w it)
        o (en/then-rule-r raw)]
    {:world (:world o) :accepted (:accepted o) :raw (:world raw)
     :failed-flags (failed-flags raw (:world o))}))

;; ===========================================================================
;; §4.3 supply: the outermost journal item that runs a router's close obligation carries its terminal
;; supply {R {:tag :outcome :aliases}} (engine `log-accept!`). The alias identities are the engine's (the
;; model's values are opaque): `router-ev` items hand them to the model before the item. The due duties are
;; the model's own: every router running before the item and terminal after its raw transition, its tag, its
;; outcome (T's error; the cancelled signal; none for the end) and one alias per pending reply, none while T21 winds down.

(defn supply-ev-items
  "The `router-ev` items of an entry's supply, in router order."
  [supply]
  (mapv (fn [[x {:keys [aliases]}]] (item :router-ev x (vec aliases))) (sort-by key supply)))

(defn- router-row [w x] (some #(when (= x (:id %)) %) (:routers w)))

(defn model-supply
  "{R {:tag :outcome :aliases n}}: the obligations the item from `w` to raw world `raw` ran."
  [w raw release?]
  (into (sorted-map)
        (for [x (:routers w)
              :when (zero? (:state x))
              :let [y (router-row raw (:id x))]
              :when (and y (pos? (:state y)))
              :let [tag (kw-of router-states (:state y))
                    t (s/source-find raw (:t x))]]
          [(:id x) {:tag tag
                    ;; :cancelled carries the model's cancelled signal (T14, T28); T may have ended before (T21's
                    ;; close of the root scope's sources)
                    :outcome (case tag :ended nil :cancelled r/cancelled-code (:state t))
                    :aliases (if release? 0 (count (:pending x)))}])))

(defn supply-diffs
  "The engine's supply against the model's due supply: a missing or extra entry, a tag, outcome or alias
  count that differs."
  [engine-supply model]
  (vec (for [x (sort (set/union (set (keys engine-supply)) (set (keys model))))
             :let [e (get engine-supply x) m (get model x)
                   e' (when e {:tag (:tag e) :outcome (when (not= :ended (:tag e)) (:outcome e))
                               :aliases (count (:aliases e))})]
             :when (not= e' m)]
         {:table :supply :id x :field (cond (nil? e) :missing (nil? m) :extra :else :entry) :engine e :model m})))

;; ===========================================================================
;; Driver

(defn roundtrip
  "Adapter self-check: commits whose projection does not survive proj->world -> world->proj
  (a mapping bug, or information the model does not hold): [{:commit :diffs}]."
  [log]
  (binding [*legacy-absent* (sample-legacy-absent log)]
  (vec (keep-indexed (fn [i {:keys [proj]}]
                       (when proj
                         (let [d (diff proj (world->proj (proj->world proj)))] (when (seq d) {:commit i :diffs d}))))
                     log))))

(def proj-format
  "The projection format the oracle compares (verify's `proj-format`), which every recorded log states in its
  data: a file `{:proj-format :log}`, or a family's world spec `{:log :proj-format ...}`. 2: a realized link's
  `:sources :state` is its payload ([:ok v] or [:err e]) apart from the next link (`:next`), nil before its
  realization."
  2)

(def fixture-dir "The shipped fixtures' directory." "test/spindel/oracle")

(def legacy-format-fixtures
  "Recorded files without a projection format, kept as recorded: the canonical paths of the shipped fixtures named
  in test/spindel/oracle/legacy-format.edn (grouped by why they are not re-recorded; spindel.oracle-fields-test
  checks it names exactly the format-less fixtures). Only these files read without a format, their links
  normalized (`legacy-links`); any other file without a format is refused, a copy elsewhere under a listed name
  too."
  (delay (into #{} (comp cat (map #(.getCanonicalPath (io/file fixture-dir %))))
               (vals (edn/read-string (slurp (io/file fixture-dir "legacy-format.edn")))))))

(defn- legacy-links
  "A legacy fixture's link rows in the current encoding. Before format 2 the engine projected an unrealized
  link's `:state` as 0 (nil interned) and a realized one's as one opaque Nat (its value and next link interned
  together). An unrealized link's 0 becomes nil. A realized link's payload is derived from the fixture's own
  engine items: `[:link-realize L tag v next]` (tag 2 an error, else a value; the end's v is nil's 0),
  `[:append s v next]` and `[:close s tag e]` on the tail the stream projected before. A realized link whose
  payload the log does not show (realized in its parent before a fork) loses `:state`: unchecked, which
  legacy-absent.edn lists for its file. `:next` compares as recorded."
  [entries]
  (let [link? #(= :link (kw-of source-kinds (:kind %)))]
    (loop [es entries prev nil paid {} out []]
      (if-let [{:keys [item accepted proj] :as e} (first es)]
        (let [[tag & args] item
              tail (fn [s] (get-in prev [:sources s :tail]))
              by (fn [x t v] (if x (assoc paid x (if (= 2 t) [:err v] [:ok v])) paid))
              paid (if-not accepted
                     paid
                     (case tag
                       :link-realize (let [[l t v] args] (by l t v))
                       :append (let [[s v] args] (by (tail s) 1 v))
                       :close (let [[s t err] args] (by (tail s) t err))
                       paid))
              fix (fn [[id x]]
                    [id (cond (not (link? x)) x
                              (vector? (:state x)) x
                              (zero? (long (:version x)))
                              (if (= 0 (:state x))
                                (assoc x :state nil)
                                (throw (ex-info "an unrealized legacy link with a state" {:link id :row x})))
                              (contains? paid id) (assoc x :state (paid id))
                              :else (dissoc x :state))])]
          (recur (rest es) (or proj prev) paid
                 (conj out (cond-> e (map? (:sources proj)) (update-in [:proj :sources] #(into (empty %) (map fix) %))))))
        out))))

(defn- check-format! [name where f]
  (when-not (= proj-format f)
    (throw (ex-info (str name ": " (if (nil? f) "a recorded log without a projection format" "an unknown projection format")
                         (when where (str " (" where ")")))
                    {:file name :world where :proj-format f}))))

(defn recorded-log
  "The log in a recorded file's data `x` (`read-log`), from `file` (a path or File): `{:proj-format :log}` gives its
  log; a family recording (`{:spec {world {:log :proj-format ...}}}`, or `{:samples {name {:spec ...}}}`) is
  returned whole, each world's spec stating the format. A log with another format, or none, is refused, apart
  from a journal without one at the canonical path of a `legacy-format-fixtures` fixture (`legacy-links`); a
  named file that states the format is read as any other. A log carries its file name as `:sample` metadata, which
  selects the fields `replay` tolerates missing (`legacy-absent-by-sample`)."
  [file x]
  (let [f (io/file file)
        name (.getName f)
        tag #(vary-meta % assoc :sample name)]
    (cond
      (and (map? x) (contains? x :log))
      (do (check-format! name nil (:proj-format x)) (tag (vec (:log x))))
      (and (map? x) (or (:spec x) (:samples x)))
      (do (doseq [[fam spec] (if (:samples x) (map (fn [[k v]] [k (:spec v)]) (:samples x)) [[nil (:spec x)]])
                  [w {f :proj-format}] spec]
            (check-format! name (if fam [fam w] w) f))
          x)
      (and (vector? x) (contains? @legacy-format-fixtures (.getCanonicalPath f)))
      (tag (legacy-links x))
      :else (check-format! name nil nil))))

(defn read-log
  "A recorded log file (`recorded-log`)."
  [path]
  (recorded-log path (edn/read-string (slurp (io/file path)))))

(defn- cells [ds] (set (map (juxt :table :id :field) ds)))

(defn stage-b-log? [log] (boolean (some #(#{:owned-done :normalize} (first (:item %))) log)))

(def ^:dynamic *lexical-steps*
  "When bound to an atom, `replay` adds each lexical-family step it takes, `{:w :owners :world-id :item :out}`:
  `(family-lexical-raw cells world-id item) = out` where `cells` maps every world id to a cell of `w` owned by
  `(get owners id 0)` (kernel replay restates them as certificates)."
  nil)

(defn- lexical-step [w world-id native-resources request-events [tag & args]]
  (let [path (:owners (last args))
        owners (into {} (map vec (partition 2 1 path)))
        cells (fn [id] (sys/map->Cell {:world w :owner (get owners id 0) :unborn false :rpend false}))
        apply-item (fn [kind & fields]
                     (let [it (into [(:idx (get @lexical-ctors kind))] fields)
                           out (sys/family-lexical-raw cells world-id it)]
                       (when *lexical-steps*
                         (swap! *lexical-steps* conj {:w w :owners owners :world-id world-id :item it :out out}))
                       out))]
    (case tag
      :finally-enter (let [[run region] args] (apply-item :register run region))
      :finalizer-enter (let [[run region outcome [value prior] success failure] args]
                         (apply-item :enter run (cleanup/->FinalizerBody region outcome value success failure prior)))
      :await-finalization
      (let [[run origin region sequence target success failure witness] args
            {:keys [operation declared terminal cached]} witness
            [decl-origin decl-target lineage] declared
            owner (if (map? decl-target) (:world decl-target) decl-target)
            decl (cleanup/->CleanupDeclaration (or operation 0) (or decl-origin 0) (or owner 0)
                                               (or (:resource decl-target) 0) (vec lineage))
            token (cleanup/->CleanupToken origin run region sequence)]
        (apply-item :wait run (target-wait token target (or operation 0) (not (or terminal cached)) success failure)
                    (vec (keys owners)) decl (if cached [3 (first cached)] [0])
                    (boolean terminal) (vec (get native-resources owner))))
      :cleanup-complete
      (let [[origin run region sequence outcome] args
            token (cleanup/->CleanupToken origin run region sequence)
            failed? (= outcome :error)
            step (apply-item :deliver token failed?)]
        (cond-> step
          (:accepted step)
          (assoc :sealed-resume (:resume (cleanup/complete-boundary
                                          (:boundary (first (:finalizers (s/run-find w run))))
                                          world-id token failed?)))))
      :finalizer-exit (let [[run region tag value] args]
                        (let [requested (if (some? request-events)
                                          (boolean (some #{[:request world-id]} request-events))
                                          (:released w))
                              step (apply-item :exit run region (= tag 2) value requested)
                              control (:control (en/t26-finish w run region (= tag 2) value requested))]
                          (cond-> step control
                            (assoc :exit-route [(nth [:returned :unwind :cancelled] (first control)) (last control)
                                                (if (= 2 (first control)) true
                                                    (let [result (second control)] [(:value result) (vec (:failures result))]))])))))))

(defn- fork-births [entries]
  (into #{} (keep (fn [{:keys [accepted item]}]
                    (when (and accepted (#{:fork :fork-host} (first item))) (peek item)))) entries))

(defn- savepoint-arms [world entries]
  (into #{} (keep (fn [{:keys [accepted item]}]
                    (when (and accepted (= :arm (first item)) (= :savepoint (nth item 2 nil)))
                      [world (peek item)]))) entries))

(defn- ownership-evidence? [births arms entry]
  (let [{:keys [declared owners owner-cuts]} (last (:item entry))
        [origin target path] declared
        child (if (map? target) (:world target) target)
        edges (:owner-events entry)
        [declaration observation] owner-cuts
        valid-path? (fn [cut path]
                      (let [events (take cut edges)
                            graph (reduce (fn [g [c p _ _ designated :as edge]]
                                            (cond
                                              (= 2 (count edge)) (assoc g c p)
                                              (and (= :instance c) (:close-operation? (last (:item entry))) designated)
                                              (assoc g p designated)
                                              :else g)) {} events)
                            born (into births (keep (fn [[tag instance source arm]]
                                                     (when (and (= :instance tag) (arms [source arm])) instance)))
                                       events)]
                        (and (= child (first path)) (every? born path)
                             (every? (fn [[c p]] (= p (graph c))) (partition 2 1 path)))))]
    (and (int? declaration) (int? observation) (<= 0 declaration observation)
         (= observation (count edges)) (some #{origin} path)
         (valid-path? declaration path)
         (or (empty? owners) (valid-path? observation owners)))))

(defn- check-operation
  "One physical registration and one terminal result per local capability.
   The counter is sampled at the physical adapter entry, separately from
   installation of the logical waiter. A fork never registers the copy."
  [operations w world-id [tag & args] accepted starts]
  (if-not accepted [operations nil]
    (case tag
      :await-finalization
      (let [[_ _ _ _ _ _ _ {:keys [operation declared cached]}] args
            prior (get operations operation)
            registrations (+ (or (:starts prior) 0) (or starts 0))
            issue (cond
                    (not (pos-int? operation)) :missing-operation
                    (and prior (not= declared (:declared prior))) :changed-declaration
                    (or (not (#{0 1} starts)) (> registrations 1)) :registration-count
                    (and cached (not (and prior (= 1 registrations)))) :unregistered-cache
                    (and (:result prior) (not= cached (:result prior))) :changed-cache)]
        [(assoc operations operation (cond-> (assoc prior :declared declared :starts registrations)
                                       cached (assoc :result cached))) issue])
      :cleanup-complete
      (let [[_ rid _ _ route value _ operation] args
            [_ _ waiter] (:boundary (first (:finalizers (s/run-find w rid))))
            prior (get operations operation)
            result [value (= route :error)]
            forked? (not= world-id (:origin (:token waiter)))
            issue (cond
                    (not (#{:value :error :forked} route)) :unknown-delivery-route
                    (not= forked? (= route :forked)) :wrong-origin-route
                    (not= operation (:operation waiter)) :wrong-operation
                    (and (not forked?) (not= 1 (:starts prior))) :registration-count
                    (and (not forked?) (:result prior) (not= result (:result prior))) :changed-terminal-result)]
        [(if forked? operations (assoc-in operations [operation :result] result)) issue])
      [operations nil])))

(defn- valid-handoff? [[route k result] [receiver failed? cancelled? chain]]
  (and (= k receiver) (= failed? (not= route :returned))
       (if (= route :cancelled) cancelled? (= chain result))))

(defn- await-cursor [w run]
  ;; C-INS includes unread prefix candidates on a body restart. The cursor
  ;; counts only edges already visited by this run (or its captured prefix).
  (let [cid (:of run)
        unread (:prefix-reads (s/comp-find w cid))]
    (count (filter #(and (rt/dep-of cid %)
                         (< (:at %) (:effect-index run))
                         (en/revisited-edge unread %))
                   (:edges w)))))

(defn- refusal-state-issues
  [w required? {:keys [item accepted refusal-state] :as entry}]
  (when (and (false? accepted) (= :await (first item))
             (or required? (contains? entry :refusal-state)))
    (let [run (s/run-find w (second item))
          expected {:next-id (:next-id w)
                    :effect-index (:effect-index run)
                    :cursor (when run (await-cursor w run))}]
      (into []
            (keep (fn [field]
                    (let [before (get-in refusal-state [:before field])
                          after (get-in refusal-state [:after field])
                          model (field expected)]
                      (cond
                        (not (and (nat-int? before) (nat-int? after)))
                        {:field field :reason :missing-or-invalid :before before :after after}

                        (not= before after)
                        {:field field :reason :changed :before before :after after}

                        (not= before model)
                        {:field field :reason :model-before :before before :model model}))))
            [:next-id :effect-index :cursor]))))

(defn replay
  "Replays `log` through the model. Options: :format (default `log-format`), :strict? (no
  `pending-deviations`; with :deviations, only those), :from (first commit index, default 0: start at
  `empty-world`, else re-sync from the projection of commit from - 1), :resync-on-divergence?
  (default false: lockstep, re-sync only after skipped items), :max-diffs (per divergence, 8),
  :checked-step (the pure model step with flags, default `step-checked`), :fail-fast? (stop
  after the first divergence or skipped item), :logged-only? (require explicit
  schedule, slice exit and finalizer items), :init (the model world to start from, default `empty-world`: a fork's log starts from its
  parent's world at the fork commit), :family? (the log is of a world with forks: `align` the
  allocator before every item), :worlds? (keep the model world after every commit as :worlds),
  :unborn? (an instance's log: a `[:release-world]` before its activation, the first
  `:resource-fire`, is E4's release of an unborn instance, engine.clj `release-unborn`),
  :i15? (require body witnesses on accepted commits; automatic for instrumented logs),
  :refusal-state? (require snapshots on every refused await; any refused await
  with :refusal-state {:before ... :after ...} is checked automatically, with
  :next-id, the acting run's :effect-index and :cursor in both snapshots),
  :sealed-from (C2, Z#74: the world is sealed from this commit on; seal makes no item, and an item the
  model's `seal-shut` refuses there, a host source change outside a slice, is refused unchanged, as the
  layer-2 `cstep` does), :first-items (model items applied after the first commit's `[:retire-local]` within that
  commit: a derived world's `[:inherit z]`, `first-commit-items`), :derived? (the log is of a derived world: with
  :first-items its first gate entry must be T28, without them it must not be; either mismatch is a divergence at
  commit 0, flagged `t28-flag`). Returns the summary map."
  [log & {:keys [format from resync-on-divergence? max-diffs strict? deviations init family? worlds? unborn? owned? sealed-from first-items derived?
                 i15? refusal-state? native-resources family-births family-arms world-id close-events finalizer-cuts fail-fast? logged-only? checked-step] :or {world-id 1 from 0 max-diffs 8 checked-step step-checked}}]
  (binding [*deviations* (if strict? (or deviations {}) pending-deviations)
            *e4-released* (volatile! false)
            *legacy-absent* (sample-legacy-absent log)]
  (let [fmt (or format (log-format log))
        ;; Older logs encode the initial empty queue as an opaque positive
        ;; Nat. Only the new format uses a positive maximum for capacity.
        credit-format? (boolean (some #(or (contains? (:proj %) :stream-credit)
                                            (#{:stream-read :append-park} (first (:item %)))) log))
        mail-format? (boolean (some #(or (contains? (:proj %) :mailboxes)
                                          (#{:put :select} (first (:item %)))
                                          (= :capacity (get-in % [:item 3 0]))) log))
        t28-at-0 (t28-first? log)
        t28 (when (zero? from) (t28-flag log first-items derived?))
        coherence (when (or i15? (some #(contains? % :witnesses) log))
                    (let [previous (if (pos? from)
                                     (:proj (last (filter :proj (take from log))))
                                     (when init (world->proj init)))]
                      (group-by #(+ from (:commit %))
                                (i15/check-log (drop from log) previous))))
        ;; logs with `[:finally-enter st]`/`[:finally-exit st]` items (sample 4 on) need no
        ;; implicit finally regions or cleanup exits
        explicit-finally? (or logged-only? (some #(#{:finally-enter :finally-exit} (first (:item %))) log))
        ;; logs with `[:slice-exit r]` items (Z#49, sample 7 on) need no implicit exits
        explicit-exits? (or logged-only? (some #(= :slice-exit (first (:item %))) log))
        ;; C1c stage B: the inherited markers (W-NORMALIZE) are the markers of the world the log starts from
        norm0 (mapv :id (:forks (or init s/empty-world)))
        ;; a log of an engine with the stage B counts (it commits `[:owned-done]` / `[:normalize]` somewhere in the
        ;; family: `replay-family` passes it); older logs count nothing at the fork effect
        owned? (if (some? owned?) owned? (stage-b-log? log))]
  (loop [i from
         w (if (zero? from) (or init s/empty-world)
               ;; started from a projection: the cut is the initial world's (fork = snapshot), until T21
               (let [w (resync (:proj (nth log (dec from))))]
                 (cond-> w (and init (not (:released w))) (assoc :base (:base init 0)))))
         prev (when (pos? from) (:proj (nth log (dec from))))
         acc {:pending-reads (when credit-format? (reads-at-cut log from init))
              :format fmt :commits (- (count log) from) :checked 0 :markers 0 :skipped {} :resyncs 0
              :implicit-schedules 0 :implicit-finally 0 :divergences [] :skipped-ids 0
              :worlds (when worlds? [])}]
    (if (or (>= i (count log))
            (and fail-fast? (or (seq (:divergences acc)) (seq (:skipped acc))
                                (seq (:refusal-state-issues acc)) (seq (:model-coherence acc))
                                (contains? coherence (dec i)))))
      (let [by-i (into (sorted-map) (map (juxt :commit identity)) (:divergences acc))
            coherence (merge-with into coherence (:model-coherence acc))
            by-i (reduce-kv (fn [ds commit issues]
                              (if (< commit i)
                                (update ds commit #(-> (or % {:commit commit :item (:item (nth log commit))})
                                                       (assoc :class :real :i15 issues)
                                                       (update :failed-flags (fnil conj []) :i15)))
                                ds))
                            by-i coherence)
            by-i (reduce-kv (fn [ds commit issues]
                              (update ds commit #(-> (or % {:commit commit :item (:item (nth log commit))})
                                                     (assoc :class :real :refusal-state issues)
                                                     (update :failed-flags (fnil conj []) :refusal-state))))
                            by-i (:refusal-state-issues acc))
            by-i (cond-> by-i
                   t28 (update 0 #(-> (or % {:commit 0 :item (:item (first log))})
                                      (assoc :class :real :t28 t28)
                                      (update :failed-flags (fnil conj []) t28))))
            divs (vals by-i)]
        (assoc (dissoc acc :operations :model-coherence :refusal-state-issues :pending-reads) :divergences
               (mapv (fn [d]
                       (let [next-d (by-i (inc (:commit d)))]
                         (assoc d :caught-up?
                                (and (empty? (set/intersection (cells (:diffs-all d))
                                                               (cells (:diffs-all next-d))))
                                     (not (and (:i15 d) (:i15 next-d)))))))
                     divs)
               :n-divergences (count divs)
               :n-real (count (filter #(= :real (:class %)) divs))
               :n-granularity (count (filter #(= :granularity (:class %)) divs))))
      (let [{:keys [item accepted proj allocator-before witnesses] :as entry} (nth log i)
            ev (set (:relative-ids entry))
            w (if allocator-before (skip-to w allocator-before) w)
            ctx {:w w :post proj :prev prev :credit-format? credit-format? :mail-format? mail-format?}
            a (adapt fmt ctx item)
            keep (fn [acc after]
                   (cond-> acc
                     worlds? (update :worlds conj after)
                     (and accepted (map? witnesses)
                          (not (coherence-model/coherent? w after witnesses)))
                     (assoc-in [:model-coherence i] [{:reason :model-coherence :commit i :item item}])))]
        (cond
          (and unborn? (= :release-world (first item))
               (not-any? #(and (:accepted %) (= :resource-fire (first (:item %)))) (take i log)))
          (let [_ (vreset! *e4-released* true)
                w1 (cond-> (en/release-unborn w) (and family? proj (nil? allocator-before)) (skip-relatives (:next-id proj) ev))
                ;; E4's discard runs no obligation (phase :discard): no supply
                ds (into (if proj (diff proj (world->proj w1)) []) (supply-diffs (:supply entry) {}))
                div? (or (not= accepted true) (seq ds))]
            (recur (inc i) w1 (or proj prev)
                   (cond-> (keep (update acc :checked inc) w1)
                     div? (update :divergences conj {:commit i :item item :model-items [:release-unborn] :class :real
                                                     :accepted {:engine accepted :model true}
                                                     :n-diffs (count ds) :diffs (vec (take max-diffs ds)) :diffs-all ds}))))
          (:lexical a)
          (let [w0 (if (and family? proj (nil? allocator-before)) (skip-relatives w (:next-id proj) ev) w)
                exit? (= :finalizer-exit (first item))
                cut (when exit? (nth item 9 nil))
                observed-cut (when exit? (get finalizer-cuts [world-id (second item) (nth item 2)]))
                prefix (if close-events
                         (when observed-cut (subvec close-events 0 observed-cut))
                         (:request-events entry))
                raw (lexical-step w0 world-id native-resources prefix item)
                outcome (en/then-rule-r raw)
                w1 (:world outcome)
                [operations issue] (check-operation (:operations acc) w0 world-id item accepted (:adapter-starts entry))
                failed (failed-flags raw w1)
                ds (cond-> (if proj (diff proj (world->proj w1)) [])
                     credit-format? (into (stream-delivery-diffs w0 w1 entry))
                     mail-format? (into (mail-diffs w0 w1 entry))
                     ;; a lexical item runs no close obligation in the model
                     (seq (:supply entry)) (into (supply-diffs (:supply entry) {}))
                     issue (conj {:table :runs :field :cleanup-operation :issue issue})
                     (and exit? (or close-events (:request-events entry) (> (count item) 9))
                          (not (and (vector? prefix)
                                    (= prefix (:request-events entry))
                                    (= cut (count prefix))
                                    (= (nth item 8 nil) (boolean (some #{[:request world-id]} prefix))))))
                     (conj {:table :runs :field :request-cut})
                     (and (= :await-finalization (first item)) accepted
                          (not (ownership-evidence? (into (conj (or family-births #{}) world-id)
                                                          (fork-births (take i log)))
                                                    (into (or family-arms #{}) (savepoint-arms world-id (take i log)))
                                                    entry)))
                     (conj {:table :runs :field :declaration-ownership})
                     (and (= :finalizer-exit (first item)) accepted
                          (not (valid-handoff? (:exit-route raw) (:handoff entry))))
                     (conj {:table :runs :id (second item) :field :handoff
                            :engine (:handoff entry) :model (:exit-route raw)})
                     (and (= :cleanup-complete (first item)) accepted
                          (not= (nth item 7 nil) (:sealed-resume raw)))
                     (conj {:table :runs :id (nth item 2) :field :sealed-resume
                            :engine (nth item 7 nil) :model (:sealed-resume raw)})
                     (and (= :finalizer-exit (first item)) accepted
                          (not= (subvec (vec item) 5 8) (:exit-route raw)))
                     (conj {:table :runs :id (second item) :field :exit-route
                            :engine (subvec (vec item) 5 8) :model (:exit-route raw)}))]
            (recur (inc i) w1 (or proj prev)
                   (cond-> (keep (assoc (update acc :checked inc) :operations operations) w1)
                     (or (not= accepted (:accepted outcome)) (seq ds) (seq failed))
                     (update :divergences conj {:commit i :item item :model-items [item] :class :real
                                                :accepted {:engine accepted :model (:accepted outcome)}
                                                :failed-flags failed :n-diffs (count ds)
                                                :diffs (vec (take max-diffs ds)) :diffs-all ds}))))
          (or (:owned-done a) (:normalize a))
          (let [w1 (cond-> (if-let [[sc c] (:owned-done a)] (ow/owned-done-world w sc c) (ow/drain-world w norm0))
                     ;; id-less items: the family counter (W-NEXT) moves with the relatives' allocations
                     (and family? proj (nil? allocator-before)) (skip-relatives (:next-id proj) ev))
                ds (if proj (diff proj (world->proj w1)) [])
                div? (or (not= accepted true) (seq ds))]
            (recur (inc i) w1 (or proj prev)
                   (cond-> (keep (update acc :checked inc) w1)
                     div? (update :divergences conj {:commit i :item item :model-items [] :class :real
                                                     :accepted {:engine accepted :model true}
                                                     :n-diffs (count ds) :diffs (vec (take max-diffs ds)) :diffs-all ds}))))
          (:bump a)
          (let [c (:bump a)
                rr (when-let [r (:fork-run a)] (s/run-find w r))
                sc (when rr (en/cur-scope w rr))
                ;; the child's id: a host fork's is the item's first id; a body fork's follows the three ids of the
                ;; child's resource, activation and wait edge (`fork-effect`, T17's order)
                first-id (+ (or allocator-before (:next-id w)) (if (:fork-run a) body-fork-ids 0))
                wc (skip-to w c)
                w1 (if (and owned? rr (en/own-ok wc sc)) (ow/own-world wc sc c) (skip-to w (inc c)))
                ds (if proj (diff proj (world->proj w1)) [])
                div? (or (not (true? accepted))
                         (if allocator-before (not= c first-id) (< c first-id))
                         (seq ds))]
            (recur (inc i) w1 (or proj prev)
                   (cond-> (keep (update acc :checked inc) w1)
                     div? (update :divergences conj {:commit i :item item :model-items [] :class :real
                                                     :n-diffs (count ds) :diffs (vec (take max-diffs ds)) :diffs-all ds}))))
          (:diagnostic a)
          (recur (inc i) w prev (-> acc (update-in [:diagnostics (:diagnostic a)] (fnil inc 0)) (keep w)))
          (:skip a)
          (let [w1 (if proj (resync proj w) w)]
            (recur (inc i) w1 (or proj prev)
                   (-> acc (update-in [:skipped (:skip a)] (fnil inc 0)) (update :resyncs inc) (keep w1))))
          :else
          (let [main (:item a)
                cl (when (and main proj (not explicit-finally?)) (implicit-cleanup w proj))
                w (reduce (fn [w it] (:world (checked-step w it))) w cl)
                ex (when (and main proj (not explicit-exits?)) (implicit-exits w proj))
                w (reduce (fn [w it] (:world (checked-step w it))) w ex)
                wf (when (and main (not explicit-finally?)) (implicit-finally w proj main))
                w (or wf w)
                pre (when (and main (not logged-only?)) (implicit-schedule w main))
                s0 (when pre (checked-step w pre))
                w0 (if s0 (:world s0) w)
                n0 (:next-id w0)
                w0 (if (and family? main (nil? allocator-before)) (align w0 main proj ev) w0)
                ;; §4.3: the alias identities of the obligations the item runs; refused once released (no live
                ;; obligation after T21): a supply there is a divergence
                [w0 ev-refused] (reduce (fn [[w rs] it] (let [o (en/raw w it)] [(:world o) (if (:accepted o) rs (conj rs it))]))
                                        [w0 []] (when main (supply-ev-items (:supply entry))))
                s1 (when main
                     (if (and sealed-from (>= i sealed-from) (if (keyword? (first main))
                                                 (case (first main)
                                                   :credit-append
                                                   (sys/seal-shut true w0 [(ctor-idx :append) (second main) 0 0])
                                                   :mailbox-post (sys/seal-shut true w0 (into [(ctor-idx :post)] (rest main)))
                                                   :mailbox-close (sys/seal-shut true w0 [(ctor-idx :close) (second main) 0 0])
                                                   false)
                                                 (sys/seal-shut true w0 main)))
                       {:world w0 :accepted false}
                       (checked-step w0 main)))
                ;; a derived world's first commit: T28, then `inherit` (layer 2's `retire-cell`)
                s2 (when (and s1 (= i from 0) (seq first-items) t28-at-0)
                     (reduce (fn [o it] (let [o2 (checked-step (:world o) it)]
                                          (assoc o2 :failed-flags (into (:failed-flags o) (:failed-flags o2)))))
                             {:world (:world s1) :failed-flags []} first-items))
                w1 (cond s2 (:world s2) s1 (:world s1) :else w0)
                ;; F7, after the item: the family counter is shared and the projection reads it at the commit, so a
                ;; relative's allocation can land after the item's own ids and before the projection (two worlds
                ;; committing concurrently). Only the recorded relatives' ids are skipped (`skip-relatives`); `align`
                ;; is the same before the item.
                n1 (:next-id w1)
                w1 (if (and family? (or main (= :world-state (:marker a))) (nil? allocator-before) proj)
                     (skip-relatives w1 (:next-id proj) ev)
                     w1)
                m-acc (if main (:accepted s1) true)
                issues (refusal-state-issues w0 refusal-state? entry)
                acc (cond-> acc (seq issues) (assoc-in [:refusal-state-issues i] issues))
                ;; the first commit's `inherit` runs a fork's owed obligations: their supply is on its T28 entry
                sup (when (and main (or (seq (:supply entry)) (some #(zero? (:state %)) (:routers w0))))
                      (supply-diffs (:supply entry)
                                    (merge (model-supply w0 (if (:accepted s1) (or (:raw s1) (:world (raw-step w0 main))) w0)
                                                         (= (ctor-idx :release-world) (first main)))
                                           (when s2
                                             (:supply (reduce (fn [{:keys [world supply]} it]
                                                                (let [raw (:world (en/raw world it))]
                                                                  {:world (:world (checked-step world it))
                                                                   :supply (merge supply (model-supply world raw false))}))
                                                              {:world (:world s1) :supply {}} first-items))))))
                sup (into (vec sup) (map (fn [it] {:table :supply :id (second it) :field :refused-ev :engine it :model nil})) ev-refused)
                pending (when (and credit-format? accepted (seq (:stream-credit proj)))
                          (pending-reads (:pending-reads acc) w0 w1 init item))
                expected (first (:pending-reads acc))
                actual (when (= :stream-read (first item)) (vec (take 3 (rest item))))
                acc (if (seq pending) (assoc acc :pending-reads pending) (dissoc acc :pending-reads))
                sup (cond-> sup
                      (and credit-format? (or (not= expected actual)
                                              (and actual (not accepted))
                                              (and (seq pending) (= (inc i) (count log)))))
                      (conj {:table :stream-credit :field :delivery :engine actual :model expected :pending pending})
                      ;; A refused append carries no fresh link id. Check
                      ;; its capacity decision independently of allocation.
                      (and credit-format? (not accepted) (= :append (first item)) (= :full (:reason entry))
                           (let [source (s/source-find w0 (second item))]
                             (or (not source) (not (stream/credit-open source)) (stream/stream-room source))))
                      (conj {:table :stream-credit :field :spurious-full})
                      (and credit-format? accepted
                           (not (and (contains? proj :stream-credit) (contains? proj :credit-positions))))
                      (conj {:table :stream-credit :field :missing-projection})
                      (and mail-format? accepted
                           (not (and (contains? proj :mailboxes) (contains? proj :pending-puts))))
                      (conj {:table :mailboxes :field :missing-projection})
                      credit-format? (into (stream-delivery-diffs w0 w1 entry))
                      mail-format? (into (mail-diffs w0 w1 entry)))
                ds (into (if proj (diff proj (world->proj w1)) []) sup)
                dq (when (seq ds) (into (diff (world->proj (resync proj)) (world->proj w1)) sup))
                ff (vec (concat (:failed-flags s0) (:failed-flags s1) (:failed-flags s2)))
                div? (or (not= accepted m-acc) (seq ds) (seq ff) (and s0 (not (:accepted s0))))
                acc (cond-> (keep (update (update acc (if main :checked :markers) inc)
                                          :skipped-ids + (- (:next-id w0) n0) (- (:next-id w1) n1)) w1)
                      pre (update :implicit-schedules inc)
                      (seq cl) (update :implicit-cleanup (fnil + 0) (quot (count cl) 2))
                      (seq ex) (update :implicit-exits (fnil + 0) (count ex))
                      wf (update :implicit-finally inc)
                      div? (update :divergences conj
                                   {:commit i :item item :model-items (into (vec (remove nil? [pre main])) (when s2 first-items)) :implicit-finally (boolean wf)
                                    :accepted {:engine accepted :model m-acc}
                                    :implicit-schedule-refused (boolean (and s0 (not (:accepted s0))))
                                    :failed-flags ff :n-diffs (count ds) :diffs (vec (take max-diffs ds))
                                    ;; :granularity = only the slice-exit / resume lag differs
                                    :class (if (and (= accepted m-acc) (empty? ff) (empty? dq)
                                                    (not (and s0 (not (:accepted s0)))))
                                             :granularity :real)
                                    :n-diffs-quiesced (count dq) :diffs-quiesced (vec (take max-diffs dq))
                                    :diffs-all ds}))]
            (if (and div? resync-on-divergence? proj)
              (recur (inc i) (resync proj w1) proj (update acc :resyncs inc))
              (recur (inc i) w1 (or proj prev) acc))))))))))

(defn summary
  "The report map without the full diff lists."
  [res]
  (update res :divergences (partial mapv #(dissoc % :diffs-all))))

(defn run-file [path & opts] (summary (apply replay (read-log path) opts)))

(defn worlds
  "The model world after each entry of the single-world log `log`, one per entry, as `replay` steps it
  (lexical items, the implicit steps of archived formats, the recorded refusals). For checks over every
  commit's world; a bare `(adapt ...)` + `world-step` misses the items `adapt` routes to the lexical family."
  [log & opts]
  (:worlds (apply replay log :worlds? true opts)))

;; ===========================================================================
;; C1 world completion (spec T21, Z#67): derived state, compared against the engine's
;; host-observation sidecar (`log-sample-N-observations.edn`: a vector of {:step :log-length {world
;; n} :obs {world {:complete? :released? :runs :kids :token}}} at settled host checkpoints).
;; The model keeps no counter, token or flag for it (the engine logs none):
;;   runs       the run rows (every unretired task and computation run, cleanup included)
;;   complete?  released and (an unborn instance, or no run left and every owned child world
;;              complete); a child world counts from its creation commit in its owner's log
;;   kids       the accepted children that are not complete (and not collected): exact (nil = 0). A
;;              child counts for its owner from its creation: a host fork's obligation is reserved
;;              before its commit, under the source's gate for the default owner and, for a
;;              designated owner, before its holder is dispatched, also into a busy owner (spec
;;              §8.1 F7, sample 23a); an instance from its activation. A designated owner already
;;              closing reserves nothing (F7): no fixture has it, and telling it apart would need
;;              the reservation's evidence (the engine's close events), so every born host fork counts
;; Tokens are the engine's exactly-once bookkeeping of the same relation and are not compared.

(defn read-observations [path]
  (let [f (io/file path)] (when (.exists f) (edn/read-string (slurp f)))))

(defn replay-family
  "Replays the worlds of a family. `spec`: {world {:log entries :from p :at i :kind k :owner o}}
  with kind :root (from empty-world), :fork-host / :instance (from world p's world after its
  commit i: the fork-host commit, the savepoint's arm), :fork (the fork effect `[:fork r c]` at
  commit i of p, `fork-child` of p's world before it); :owner (default p) is the world that owns
  it (completion). Set :refusal-state? on a world's spec to require refused
  await snapshots in its log. Returns {world {:res :init}}."
  [spec & {:keys [strict? deviations fail-fast? logged-only? checked-step close-events i15?] :or {checked-step step-checked}}]
  (let [ids (into {} (map (fn [[key {:keys [kind from at id engine-id]}]]
                            [key (or engine-id id (case kind :root 1
                                         (:fork :fork-host) (last (:item (nth (:log (spec from)) at)))
                                         :instance nil))]) spec))
        finalizer-cuts (into {} (keep-indexed (fn [i [tag & key]]
                                                  (when (= tag :finalizer-cut) [(vec key) i])))
                             close-events)
        owned? (or (some? close-events) (boolean (some (comp stage-b-log? :log) (vals spec))))
        births (into (into #{} (keep (fn [[key {:keys [kind]}]]
                                       (when (= :root kind) (ids key))) spec))
                     (mapcat #(fork-births (:log %)) (vals spec)))
        arms (into #{} (mapcat (fn [[key {:keys [log]}]] (savepoint-arms (ids key) log)) spec))
        native-resources (into {} (for [[key {:keys [log]}] spec]
                                    [(ids key) (keep (fn [{:keys [accepted item proj]}]
                                                       (when (and accepted (= :arm (first item)) (= :op (nth item 2 nil)))
                                                         (s/resource-find (proj->world proj) (last item)))) log)]))]
    (loop [todo (keys spec) out {}]
    (if-let [k (first (filter #(let [p (:from (spec %))] (or (nil? p) (contains? out p))) todo))]
      (let [{:keys [log at kind refusal-state?] parent :from} (spec k)
            pw (fn [n] (let [{:keys [res init]} (out parent)] (if (zero? n) init (nth (:worlds res) (dec n)))))
            ;; a derived world (layer 2's fork-cell / fork-effect-cell / inst-cell, `derive-world`) starts with
            ;; `inherit`, z the instance's pending activation, the savepoint's resource (the arm's last field), 0 for
            ;; a fork; when its base holds fork-local runs, its first commit is T28 and `inherit` follows in it
            base (case kind
                   :root s/empty-world
                   (:fork-host :instance) (pw (inc at))
                   ;; the effect's ids start at the fork commit's allocator when the trace carries it (siblings
                   ;; may allocate between the parent's previous commit and the fork)
                   :fork (let [{:keys [item allocator-before]} (nth (:log (spec parent)) at)]
                           (:world (fork-effect (cond-> (pw at) allocator-before (skip-to allocator-before))
                                                (second item)))))
            z (if (= kind :instance) (peek (:item (nth (:log (spec parent)) at))) 0)
            ;; an instance is unborn until its activation (layer 2's `inst-world`)
            init (case kind :root base :instance (derive-world (assoc base :unborn true) z) (derive-world base z))
            world-id (ids k)
            res (replay log :strict? strict? :deviations deviations :world-id world-id :native-resources native-resources :family-births births :family-arms arms
                        :first-items (when-not (= kind :root) (first-commit-items base z)) :derived? (not= kind :root)
                        :family? true :init init :worlds? true :format :table :unborn? (= kind :instance)
                        :refusal-state? refusal-state? :i15? i15?
                        :fail-fast? fail-fast? :logged-only? logged-only? :checked-step checked-step :close-events close-events
                        :owned? owned? :finalizer-cuts finalizer-cuts)]
        (let [out (assoc out k {:res res :init init})]
          (if (and fail-fast? (or (seq (:divergences res)) (seq (:skipped res))))
            out
            (recur (remove #{k} todo) out))))
      out))))


;; ---------------------------------------------------------------------------
;; C1c stage A (spec Z#70): the completion ledger and host joins, derived as well. Sidecar fields (when present):
;;   :tasks  {id {:done? :retired? :materialized? :srow-present? :complete? :local}}  every task seen at a checkpoint so far
;;           (:local: Z#77, the fork-local mark)
;;   :scopes {id {:open? :present? :complete?}}                  every scope seen so far
;;   :pending-joins                                              live host joins: admitted, not yet delivered, not
;;                                                               withdrawn (engine #275; question 12)
;; Model side: spindel.ledger (`task-complete`, `scope-complete`; the run scope of task k is k + 2) and the
;; layer-2 host joins of spindel.layer2.sys (`join-ok`/`join-cell` admission, `deliver-cell`). A removed task or scope
;; reads as the ledger says: no task row = done and retired (its completion then needs only its run scope gone),
;; no scope row = complete. The engine materializes a run scope only when it immediately owns something (question
;; 11) and registers it then; the model creates it with the run. A task's run scope (k + 2) counts as seen, and
;; `srow-present?` as true, only once the sidecar reports the task `:materialized?` (engine #275); a run scope of no
;; task seen (a computation's) once it has owned something (a task, a source, a computation, a child scope or a
;; fork marker) in some model world so far. The model's `:materialized?` is that inference for the task's run
;; scope, compared with the sidecar's (question 11: the engine materializes a run scope only when it owns something).
;; Host joins are no log item: the family spec lists them as `:joins [[step target] ...]` per world, admitted before
;; checkpoint `step`, and withdrawals as `:withdraw [[step join-id] ...]` (join ids count the world's admitted joins
;; from 0), applied after that checkpoint's admissions and before its delivery.

(defn- owned-ids [w]
  (set (concat (map :owner (:tasks w)) (map :owner (:sources w)) (map :owner (:comps w))
               (map :parent (:scopes w)) (map :owner (:forks w)))))

(defn ledger-obs
  "The model's ledger observation of world `w` given `mat` (run scopes materialized so far) and the ids seen
  at earlier checkpoints `{:tasks #{} :scopes #{}}`: [obs seen']."
  [w mat seen]
  (let [scope-row (fn [s] (s/scope-find w s))
        shown? (fn [x] (or (not= 1 (:kind x)) (contains? mat (:id x))))
        seen {:tasks (into (:tasks seen) (map :id (:tasks w)))
              :scopes (into (:scopes seen) (map :id (filter shown? (:scopes w))))
              ;; Z#77: the mark of every task seen so far (a removed task keeps the one it had)
              :local-of (into (or (:local-of seen) {}) (map (juxt :id #(boolean (:local %))) (:tasks w)))}
        task (fn [k] (let [t (s/task-find w k)
                           sr (scope-row (lg/task-srow k))]
                       {:done? (if t (not= s/res-none (:tag (:result t))) true)
                        :retired? (if t (zero? (:run t)) true)
                        :srow-present? (boolean (and sr (contains? mat (:id sr))))
                        :complete? (lg/task-complete w k)
                        ;; Z#77: the task's fork-local mark (fixed at creation; a removed task keeps it)
                        :local (boolean (get (:local-of seen) k))}))
        scope (fn [x] (let [r (scope-row x)]
                        {:open? (boolean (and r (:open r))) :present? (some? r) :complete? (lg/scope-complete w x)}))]
    [{:tasks (into (sorted-map) (map (juxt identity task)) (:tasks seen))
      :scopes (into (sorted-map) (map (juxt identity scope)) (:scopes seen))}
     seen]))

(defn check-observations
  "Mismatches of the model's derived C1 state against the sidecar `obs` for the replayed family
  `fam` (replay-family of `spec`): a vector of {:step :world :field :engine :model}. C1c fields
  (`:tasks`, `:scopes`, `:pending-joins`) are compared when the sidecar has them."
  [spec fam obs]
  (let [step-idx (fn [s] (first (keep-indexed (fn [i o] (when (= s (:step o)) i)) obs)))
        at* (fn [k n] (let [{:keys [res init]} (fam k)] (if (zero? n) init (nth (:worlds res) (dec n)))))
        unborn-at? (fn [k n] (and (= :instance (:kind (spec k)))
                                  (not-any? #(and (:accepted %) (= :resource-fire (first (:item %))))
                                            (take n (:log (spec k))))))
        joins (vec (mapcat (fn [[k x]] (map (fn [[step t]] [k step t]) (:joins x))) spec))
        inherited-mat (fn inherited-mat [k]
                        (let [{p :from at :at} (spec k)]
                          (if p
                            (into (inherited-mat p) (comp (map (partial at* p)) (mapcat owned-ids))
                                  (range (min (+ at 2) (inc (count (:log (spec p)))))))
                            #{})))
        withdrawals (vec (mapcat (fn [[k x]] (map (fn [[step j]] [k step j]) (:withdraw x))) spec))
        c1 (fn [idx log-length]
             (let [accepted? (fn [c] ;; an instance is accepted at its activation (activate!)
                               (or (not= :instance (:kind (spec c)))
                                   (some #(and (:accepted %) (= :resource-fire (first (:item %))))
                                         (take (get log-length c 0) (:log (spec c))))))
                   at (fn [k] (at* k (get log-length k 0)))
                   exists? (fn [k] (let [{:keys [at] parent :from} (spec k)]
                                     (or (nil? parent) (> (get log-length parent 0) at))))
                   unborn? (fn [k] (unborn-at? k (get log-length k 0)))
                   ;; a child collected (no log item: the spec names the first checkpoint after it, `:collected-at`)
                   collected? (fn [c] (when-let [s (:collected-at (spec c))] (>= idx (step-idx s))))
                   owner (fn [c] (let [x (spec c)] (get x :owner (:from x))))
                   children (fn [k] (filter #(and (= k (owner %)) (exists? %) (accepted? %)) (keys spec)))
                   complete? (fn complete? [k]
                               (let [w (at k)]
                                 (boolean (and (:released w)
                                               (or (unborn? k)
                                                   ;; C1c stage B (questions 15, 16): no marker (W-OWNED-N, W-NORMALIZE)
                                                   (and (empty? (:runs w)) (empty? (:forks w))
                                                        (every? #(or (collected? %) (complete? %)) (children k))))))))]
               {:at at :unborn? unborn? :complete? complete?
                :model (fn [k] {:runs (count (:runs (at k))) :released? (boolean (:released (at k)))
                                :complete? (complete? k)
                                :open-kids (count (remove #(or (collected? %) (complete? %)) (children k)))})}))
        ;; C1c: per checkpoint and world, the ledger observation and the pending host joins (state carried
        ;; across checkpoints: the ids seen, the run scopes materialized, the cell's joins)
        c1c (first
             (reduce
              (fn [[out st] [idx {:keys [step log-length] eo :obs}]]
                (let [{:keys [at unborn? complete?]} (c1 idx log-length)]
                  (reduce
                   (fn [[out st] k]
                     (let [n (get log-length k 0)
                           {:keys [seen mat smat js] :or {seen {:tasks #{} :scopes #{}} smat #{} js []}} (st k)
                           ;; C1c stage B (gap A): materialization is a row flag a fork copies (K-SROW; fork-effect!
                           ;; materializes the forking run's scope before the boundary): a world starts with what its
                           ;; source had owned up to the fork commit
                           mat (or mat (inherited-mat k))
                           mat (into mat (comp (map (partial at* k)) (mapcat owned-ids)) (range (inc n)))
                           ;; question 11 / #275: a task's run scope is materialized as the sidecar says
                           et (get-in eo [k :tasks])
                           smat (into smat (keep (fn [[t o]] (when (:materialized? o) (lg/task-srow t)))) et)
                           task-scope? (fn [x] (contains? (into (:tasks seen) (keys et)) (- x 2)))
                           w (at k)
                           [lo seen] (ledger-obs w (into smat (remove task-scope?) mat) seen)
                           ;; cross-check of question 11: the sidecar's :materialized? is the model's "owned something"
                           lo (update lo :tasks (fn [m] (into (sorted-map) (map (fn [[t o]] [t (assoc o :materialized? (contains? mat (lg/task-srow t)))])) m)))
                           cell (fn [js] (sys/->Cell w true 0 0 [] (unborn? k) 0 [] (complete? k) js [] false false w false true))
                           admitted (reduce (fn [c [_ _ t]]
                                              (if (and (contains? (:tasks seen) t)
                                                       (sys/join-ok c 0 (sys/->TaskHandle 0 t)))
                                                (sys/join-cell c t)
                                                c))
                                            (cell js) (filter (fn [[jk js _]] (and (= jk k) (= js step))) joins))
                           withdrawn (reduce (fn [c [_ _ j]] (sys/withdraw-cell c j))
                                             admitted (filter (fn [[wk ws _]] (and (= wk k) (= ws step))) withdrawals))
                           js (vec (:joins (sys/deliver-cell withdrawn)))]
                       [(assoc out [idx k] (assoc lo :pending-joins (count (filter #(= sys/js-pending (:st %)) js))))
                        (assoc st k {:seen seen :mat mat :smat smat :js js})]))
                   [out st] (keys eo))))
              [{} {}] (map-indexed vector obs)))]
    (vec
     (for [[idx {:keys [step log-length] eo :obs}] (map-indexed vector obs)
           :let [{:keys [model at]} (c1 idx log-length)]
           [k e] eo
           :let [m (model k)
                 l (c1c [idx k])
                 ;; C1c stage B: the markers the world started with are its W-NORMALIZE (until `[:normalize]` drains
                 ;; them); the others are its own counts W-OWNED-N
                 mw (at k)
                 norm (set (map :id (:forks (:init (fam k)))))
                 mo (frequencies (keep #(when-not (norm (:id %)) (:owner %)) (:forks mw)))
                 mn (set (keep #(when (norm (:id %)) (:owner %)) (:forks mw)))]
           d (concat
              ;; F6: before a derived world's first gate entry its run count still includes the runs that
              ;; entry retires or collects, which the model drops at derivation: the sidecar reports it as
              ;; :pre-entry-runs, at least the model's count, in place of :runs. A world not entered has
              ;; committed nothing: its journal is empty at that checkpoint. A root has no first entry
              ;; to wait for: it never reports :pre-entry-runs
              (for [f [:runs :released? :complete?]
                    :when (not (and (= :runs f) (contains? e :pre-entry-runs)))
                    :when (not= (get e f) (get m f))]
                {:step step :world k :field f :engine (get e f) :model (get m f)})
              (when (contains? e :pre-entry-runs)
                (let [n (:pre-entry-runs e)]
                  (when (or (let [{:keys [kind from]} (spec k)] (or (nil? from) (not (#{:fork :fork-host :instance} kind))))
                            (contains? e :runs) (not (nat-int? n)) (not (nat-int? (:runs m))) (< n (:runs m))
                            (not= 0 (get log-length k)))
                    [{:step step :world k :field :pre-entry-runs :engine n :model (:runs m)
                      :log-length (get log-length k)}])))
              (when (not= (or (:kids e) 0) (:open-kids m))
                [{:step step :world k :field :kids :engine (:kids e) :model (:open-kids m)}])
              (for [t [:tasks :scopes] :when (contains? e t)
                    :let [et (get e t) mt (get l t)]
                    d (if (not= (set (keys et)) (set (keys mt)))
                        [{:step step :world k :field [t :ids] :engine (sort (keys et)) :model (sort (keys mt))}]
                        (for [[id er] et [f v] er :when (not= v (get-in mt [id f]))]
                          {:step step :world k :field [t id f] :engine v :model (get-in mt [id f])}))]
                d)
              (when (and (contains? e :pending-joins) (not= (:pending-joins e) (:pending-joins l)))
                [{:step step :world k :field :pending-joins :engine (:pending-joins e) :model (:pending-joins l)}])
              (when (and (contains? e :owned) (not= (into {} (:owned e)) mo))
                [{:step step :world k :field :owned :engine (:owned e) :model mo}])
              (when (and (contains? e :normalize) (not= (set (:normalize e)) mn))
                [{:step step :world k :field :normalize :engine (:normalize e) :model mn}]))]
       d))))

;; ---------------------------------------------------------------------------
;; §4.4 handle evidence (spindel 0.2, the command decision). A command decides its handle operand by one probe:
;; a snapshot of the row pointer and the released slot under the handle cell's monitor. `release!` flips the slot
;; under the same monitor, outside any gate, and its T19 item can follow the command in the journal either way, so
;; journal order cannot check a release race. In verify mode the flip, the probe, a creation's binding and a refused
;; creation each take a stamp from one per-family counter inside that monitor. The family's handle events are
;;   [:h-family f]                    the family's identity
;;   [:h-fork child cuts]             a fork's cuts ([ancestor cut] ..., nearest first)
;;   [:h-create hid]                  a creation's handle, returned before the creation commits
;;   [:h-alias hid creation]          an alias of a pending ref names its creation's handle
;;   [:h-bind hid s creator row]      hid bound to row: at its creation's commit, or at birth (a bound handle)
;;   [:h-release hid s]               the flip of handle hid's released slot
;;   [:h-refused hid s]               hid's creation was refused: it never binds
;;   [:h-probe hid s]                 a command's probe of hid
;;   [:h-unlogged hid s]              the probe's command committed on a row Rule R removed: no item (Z#40)
;;   [:h-abort hid s]                 the probe accepted, then the swap's updater threw: no commit, no refusal
;; and the evidence sits in the journals:
;;   :probe [hid s binding]          an accepted command (binding [creator row]), or a row or own-state refusal
;;                                   after its probe (binding nil for :kind and :removed)
;;   [:cas-stale row version] with :probe           a conditional write's failed comparison (§2.5, no change; replay
;;                                                   skips it without re-syncing)
;;   [:refused-local item reason hid s evidence]     a handle-local refusal (replay skips it without re-syncing):
;;     :released-handle  -                           a flip of hid came first
;;     :unbound          [creation :refused]         its creation's refusal stamped before the probe (§5.0: a
;;                                                   probe never meets a pending creation; :pending is a violation)
;;     :lineage          [row-family world-family creator row cuts]   the row is outside the deciding world
;; Every probe is answered by exactly one entry, and every entry names a probe. Each claim is compared with the
;; records at the probe's stamp: the row a refusal names with the handle's binding, an :unbound refusal with its
;; creation's refusal stamp (only a refused creation is legal evidence: a pending handle never reaches a probe,
;; §5.0 rule A), and every outcome but :released-handle with the absence of an earlier flip. This pass never re-syncs a replayed model; nil when the evidence agrees.

(defn- inherited-by?
  "Whether a world with id `world` and fork `cuts` ([ancestor cut] ..., nearest first) inherits row `row` created
  by `creator` (the engine's `inherited-id?`)."
  [world cuts creator row]
  (or (= creator world)
      (loop [l cuts]
        (when-let [[ancestor cut] (first l)]
          (when (< row cut)
            (or (= creator ancestor) (recur (rest l))))))))

(defn check-handle-evidence
  "The first mismatch of the §4.4 handle evidence in the journals of `family` ({key {:log :engine-id :from}})
  against the family's handle `events`, or nil."
  [family events]
  (let [of (fn [t] (filter #(= t (first %)) events))
        flips (into {} (map (fn [[_ hid s]] [hid s])) (reverse (of :h-release)))
        binds (group-by second (of :h-bind))
        refused (into {} (map (fn [[_ hid s]] [hid s])) (of :h-refused))
        creates (into #{} (map second) (of :h-create))
        aliases (into {} (map (fn [[_ hid c]] [hid c])) (of :h-alias))
        families (into #{} (map second) (of :h-family))
        forks (into {} (map (fn [[_ child cuts]] [child cuts])) (of :h-fork))
        probes (frequencies (map (fn [[_ hid s]] [hid s]) (of :h-probe)))
        bound-at (fn [hid s] (last (filter (fn [[_ _ bs]] (< bs s)) (binds hid))))
        ;; a commit that is no item of the log (Z#40, a removed row) answers its probe by an event
        ;; so does a swap whose updater threw after the probe accepted
        answered (volatile! (frequencies (map (fn [[_ hid s]] [hid s]) (concat (of :h-unlogged) (of :h-abort)))))
        answer! (fn [fail hid s]
                  (vswap! answered update [hid s] (fnil inc 0))
                  (when-not (probes [hid s]) (fail {:event :probe-unknown :hid hid :stamp s})))
        entry-issue
        (fn [k engine-id from i {:keys [item accepted probe]}]
          (let [fail #(assoc % :kind :handle-evidence :world k :commit i :item item)]
            (cond
              probe
              (let [[hid s binding] probe
                    f (flips hid)
                    ;; a conditional write's failed comparison (§2.5) read the validated row: its
                    ;; binding and row are checked as an accepted write's
                    validated? (or accepted (= :cas-stale (first item)))]
                (or (answer! fail hid s)
                    (when (and f (< f s)) (fail {:event :commit-after-release :flip f :stamp s}))
                    (when (or validated? binding)
                      (let [[_ _ _ bc brow :as b] (bound-at hid s)]
                        (cond
                          (nil? binding) (fail {:event :binding-missing})
                          (nil? b) (fail {:event :binding-unrecorded :hid hid :stamp s})
                          (not= binding [bc brow]) (fail {:event :binding :binding binding :recorded b})
                          (and validated? (not= brow (second item)))
                          (fail {:event :binding-row :binding binding}))))))

              (= :cas-stale (first item)) (fail {:event :stale-without-probe})

              (= :refused-local (first item))
              (let [[_ it reason hid s evidence] item
                    f (flips hid)]
                (or (answer! fail hid s)
                    (when (and (not= reason :released-handle) f (< f s))
                      (fail {:event :refused-after-release :reason reason :flip f :stamp s}))
                    (case reason
                      :released-handle
                      (let [f (flips hid)]
                        (when-not (and f (< f s)) (fail {:event :released-handle :flip f :stamp s})))
                      :unbound
                      (let [[creation state] evidence]
                        (cond
                          (not (creates creation)) (fail {:event :unbound-creation :creation creation})
                          (not (or (= hid creation) (= creation (aliases hid))))
                          (fail {:event :unbound-handle :hid hid :creation creation})
                          ;; §5.0 rule A: nothing on a pending handle reaches a probe (a body
                          ;; refuses at the call, a gate holder appends behind the creation, a
                          ;; free caller queues behind it): :pending evidence is a violation
                          (= state :pending) (fail {:event :unbound-pending :binds (binds hid)
                                                    :refused (refused creation) :stamp s})
                          (= state :refused) (when-not (some-> (refused creation) (< s))
                                               (fail {:event :unbound-refused :creation creation
                                                      :refused (refused creation) :stamp s}))
                          :else (fail {:event :unbound-evidence :evidence evidence})))
                      :lineage
                      (let [[row-family world-family creator row cuts] evidence
                            parent (some-> from family :engine-id)
                            [_ _ _ bc brow :as b] (bound-at hid s)]
                        (cond
                          ;; the row is the handle's, as bound before the probe, and the one the item names
                          (not= [creator row] [bc brow]) (fail {:event :lineage-row :evidence evidence :recorded b})
                          (not= row (second it)) (fail {:event :lineage-item :evidence evidence})
                          (not (and (= row-family world-family) (families world-family)))
                          (fail {:event :lineage-family :evidence evidence})
                          (not= (vec cuts) (vec (get forks engine-id [])))
                          (fail {:event :lineage-cuts :evidence evidence :recorded (get forks engine-id)})
                          (inherited-by? engine-id cuts creator row) (fail {:event :lineage-inherited :evidence evidence})
                          (and parent (seq cuts) (not= parent (ffirst cuts)))
                          (fail {:event :lineage-cut :parent parent :evidence evidence})))
                      (fail {:event :handle-local-reason :reason reason})))))))]
    (or (some
         (fn [[k {:keys [log engine-id from]}]]
           (some (fn [[i e]] (entry-issue k engine-id from i e)) (map-indexed vector log)))
         family)
        (some (fn [[p n]] (when (not= n (@answered p 0)) {:kind :handle-evidence :event :probe-unanswered :probe p :answers (@answered p 0)}))
              probes))))

(defn check-close-events
  "Check reservation and terminal receipts against ingress order and the model
   world after each receipt's local commit count. A reservation's journal
   index identifies its token independently of the child's id."
  [events spec replayed]
  (let [keys-by-id (into {} (map (fn [[k {:keys [engine-id]}]] [engine-id k])) spec)
        cut (fn [world n]
              (when-let [{:keys [init res]} (get replayed (keys-by-id world))]
                (when (nat-int? n) (if (zero? n) init (get (:worlds res) (dec n))))))
        locally-ready?
        (fn [world n w]
          (let [k (keys-by-id world)
                init (:init (get replayed k))
                inherited (set (map :id (:forks init)))
                prefix (take n (:log (spec k)))
                unborn? (and (= :instance (:kind (spec k)))
                             (not-any? #(and (:accepted %) (= :resource-fire (first (:item %)))) prefix))
                normalize? (and (seq inherited)
                                (not-any? #(and (:accepted %) (= [:normalize] (:item %))) prefix))
                owned? (some #(not (inherited (:id %))) (:forks w))]
            (and (:released w) (not owned?)
                 (or unborn? (and (empty? (:runs w)) (not normalize?))))))
        ;; A terminal fired by a run's retirement inside an item belongs after
        ;; that item's commit: the run is live before it and retired after it.
        terminal-ready?
        (fn [world n retired]
          (if retired
            (let [run? (fn [w] (some #(= retired (:id %)) (:runs w)))
                  before (cut world n)
                  after (cut world (inc n))]
              (and before after (run? before) (not (run? after))
                   (locally-ready? world (inc n) after)))
            (locally-ready? world n (cut world n))))
        empty-ledger (close/->CloseLedger false [] 0)]
    (:failure
     (reduce-kv
      (fn [{:keys [ledgers terminal children reservations cuts] :as state}
           index [kind world a b c d :as event]]
        (let [ledger (get ledgers world empty-ledger)
              admit? (when (= kind :reserve)
                       (case c
                         :foreign (not (:requested ledger))
                         (:local :transfer) (when-let [w (cut world d)] (not (:released w)))
                         nil))
              next (case kind
                     :request (close/close-request ledger)
                     :reserve (close/close-reserve ledger index (true? admit?))
                     :ack (close/close-ack ledger a)
                     ledger)
              valid? (case kind
                       :request (not (:requested ledger))
                       :finalizer-cut (not (contains? cuts [world a b]))
                       :reserve (and (boolean? admit?)
                                     (= b (when admit? (:debt next))))
                       :ack (and (= c (:debt next) (dec (:debt ledger)))
                                 (case b
                                   :done (contains? terminal (children a))
                                   :collected (not (or (contains? keys-by-id (children a))
                                                       (contains? terminal (children a))))
                                   ;; A move reserves the second owner before releasing
                                   ;; either the old token or the rejected reservation.
                                   :transfer (some #(not= world %) (vals (reservations (children a))))
                                   :rollback (some (fn [[token owner]] (and (< token a) (not= world owner)))
                                                   (reservations (children a)))
                                   false))
                       :terminal (and (= b (:debt ledger))
                                      (close/terminal-close ledger (boolean (terminal-ready? world a c))))
                       false)]
          (if (and valid? (or (not (contains? terminal world))
                              (and (= kind :reserve) (false? admit?))))
            (cond-> (assoc-in state [:ledgers world] next)
              (and (= kind :reserve) admit?) (assoc-in [:children index] a)
              (and (= kind :reserve) admit?) (assoc-in [:reservations a index] world)
              (= kind :terminal) (update :terminal conj world)
              (= kind :finalizer-cut) (update :cuts conj [world a b]))
            (reduced {:failure {:kind :model-replay :event :world-close :index index
                                :item event :ledger ledger}}))))
      {:ledgers {} :terminal #{} :children {} :reservations {} :cuts #{}} events))))
