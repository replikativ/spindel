(ns spindel.oracle.generated.driver
  "Run EDN programs on normal engine ingress and capture their committed states."
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.impl.engine :as impl]
            [org.replikativ.spindel.core :as core :refer [await await-all await-any spin task task-with track]]
            [org.replikativ.spindel.impl.host :as host]
            [org.replikativ.spindel.incremental :as inc]
            [org.replikativ.spindel.pubsub :as ps]
            [org.replikativ.spindel.seq :as as]
            [org.replikativ.spindel.impl.rows :as row #?@(:clj [:refer [alist acount anth aadd!]])]
            [org.replikativ.spindel.testing.verify :as verify])
  #?(:cljs (:require-macros [org.replikativ.spindel.impl.rows :refer [alist acount anth aadd!]]))
  #?(:clj (:import [java.util.concurrent Executor])))

(defn- scope-task [depth d x]
  (task
   (case depth
     1 (core/with-scope (task (await d)) x)
     2 (core/with-scope (core/with-scope (task (await d)) x))
     3 (core/with-scope (core/with-scope (core/with-scope (task (await d)) x))))))

(defn- keyed [s offset]
  (spin
   (let [ks (iv/get-new (track s))
         children (loop [ks (seq ks) out []]
                    (if-let [k (first ks)]
                      (recur (next ks) (conj out (core/with-key k (spin (+ offset k)))))
                      out))]
     (await-all children))))

(defn- keyed-for [s offset]
  (spin (inc/for-keyed [k (track s) :key identity] (+ offset k))))

(defn- chain-reader [owners tasks ready tick]
  ;; A cut can demote an owner and cancel its task while an earlier
  ;; await-any still has that task wired as a losing member.
  (spin
   (let [cancelled (loop [i (dec (count owners)) lost 0]
                     (if (neg? i)
                       lost
                       (let [failed (try (await-any [(nth tasks i) ready]) 0
                                         (catch #?(:clj Throwable :cljs :default) t (if (core/cancelled? t) 1 (throw t))))]
                         (when (< i (dec (count owners)))
                           (await-any [ready (nth owners (inc i))]))
                         (recur (dec i) (+ lost failed)))))
         value (iv/get-new (track tick))]
     (when (zero? value) (await-any [ready (first owners)]))
     [cancelled value])))

(defn- reshaped [branch left right tick]
  (spin
   (try [(iv/get-new (track (if (zero? @branch) left right)))
         (iv/get-new (track tick))]
        (finally nil))))

(defn- interrupted [branch left right tick gate]
  (spin
   (core/with-key @branch (task (await gate)))
   (try (track (if (even? @branch) left right))
        (track tick)
        (await gate)
        (finally nil))))

(defn- stale-adoption [owner old-task waiting ready never first-ready second-ready]
  (spin
   (let [first-value (try (await-any [old-task first-ready])
                          (catch #?(:clj Throwable :cljs :default) t (if (core/cancelled? t) :early (throw t))))]
     (if (= :early first-value)
       :early
       (let [value (await-any [waiting ready])]
         (await-any [second-ready owner])
         (task (await never))
         (await never)
         [first-value value])))))

(defn now-ns [] #?(:clj (System/nanoTime) :cljs (* 1000000 (.now js/performance))))

(defn- scheduler [{:keys [choices]} deadline]
  (let [queue (alist)
        metadata (alist)
        n (volatile! 0)
        decisions (volatile! [])
        ;; JVM: a submission from another thread (a host caller of `threaded-transfer!`) waits in the
        ;; inbox until the driver thread's next turn takes it, in the order submitted
        #?@(:clj [driver (Thread/currentThread)
                  inbox (java.util.concurrent.ConcurrentLinkedQueue.)
                  meta-inbox (java.util.concurrent.ConcurrentLinkedQueue.)])
        later! (fn ([f] #?(:clj (if (identical? driver (Thread/currentThread)) (aadd! metadata f) (.add meta-inbox f))
                           :cljs (aadd! metadata f)) nil)
                 ([f _delay] #?(:clj (if (identical? driver (Thread/currentThread)) (aadd! metadata f) (.add meta-inbox f))
                                :cljs (aadd! metadata f)) nil))
        enqueue! (fn [f] (aadd! queue f) nil)
        turn! (fn []
                #?(:clj (do (loop [] (when-let [r (.poll inbox)] (aadd! queue r) (recur)))
                            (loop [] (when-let [r (.poll meta-inbox)] (aadd! metadata r) (recur)))))
                (let [drainers (acount queue)
                      width (+ drainers (if (zero? (acount metadata)) 0 1))]
                  (when (pos? width)
                    (when (or (>= @n 20000) (>= (now-ns) deadline))
                      (throw (ex-info "controlled executor exhausted its turn or time budget"
                                      {:failure {:kind :scheduler :event :budget}})))
                    (let [at (mod (get choices @n 0) width)
                          metadata? (= at drainers)
                          runnable (if metadata?
                                     (host/remove-first! metadata)
                                     (let [f (anth queue at)]
                                       (host/remove-at! queue at)
                                       f))]
                      (vswap! n inc)
                      (vswap! decisions conj [width at (if metadata? :metadata :drainer)])
                      #?(:clj (.run ^Runnable runnable) :cljs (runnable))
                      true))))]
    {:executor #?(:clj (reify Executor
                         (execute [_ r] (if (identical? driver (Thread/currentThread)) (enqueue! r) (.add inbox r))))
                  :cljs nil)
     :enqueue! enqueue! :later! later! :turn! turn! :decisions decisions}))

(defn- drain! [{:keys [turn!]}]
  (while (turn!)))

(defn- await-reply! [{:keys [turn!]} reply instruction]
  (while (and (nil? @reply) (turn!)))
  (when (nil? @reply)
    (throw (ex-info "engine made no further progress toward a host reply"
                    {:failure {:kind :scheduler :event :missing-reply :instruction instruction}})))
  (let [[status v] @reply]
    (if (= status :ok) v (throw v))))

(defn- result [v error?]
  (if error?
    [:error (cond (core/cancelled? v) :cancelled
                  (= ::core/released (:type (ex-data v))) :released
                  (= ::core/forked (:type (ex-data v))) :forked
                  (= [::core/invalid :cycle] ((juxt :type :reason) (ex-data v))) :cycle
                  :else {:message (ex-message v) :data (ex-data v)})]
    [:ok v]))

(defn- demand-result [h]
  (let [r (volatile! [])]
    (core/value-async h (fn [v e] (vswap! r conj (result v e))))
    r))

(defn- last-index [w pred]
  (let [entries (verify/log w)]
    (last (keep-indexed (fn [i entry] (when (pred (:item entry)) i)) entries))))

(defn- by-world [] (sorted-map-by #(compare (str %1) (str %2))))

(defn- row-count-violations [^objects w proj {:keys [width depth fork-depth effects]}]
  (let [check (fn [field count limit]
                (when (> count limit) {:field field :count count :limit limit}))
        deps (frequencies (keep (fn [e] (when (= :dep (:kind e)) (:creditor e)))
                                (vals (:edges proj))))]
    (vec
     (remove nil?
             (concat
              [(check :lineage (count (aget w row/W-LINEAGE)) fork-depth)]
              (for [[_ {:keys [finalizers finalizer]}] (:runs proj)]
                (check :finalizers (+ (count finalizers) (if finalizer 1 0)) depth))
              (mapcat (fn [[_ {:keys [slots members]}]]
                        [(check :slots (count slots) width)
                         (check :members (count members) (count slots))]) (:acts proj))
              (mapcat (fn [[c {:keys [basis adoption]}]]
                        [(check :dep-edges (get deps c 0) (* 2 effects))
                         (check :basis-adoption (+ (count basis) (count (:basis adoption))) (* 2 effects))
                         (check :adoption-baselines (count (:baselines adoption)) effects)]) (:comps proj))
              (for [^objects x (host/mvals (aget w row/W-REG))
                    ;; Links reuse the delta-log slot for their push stream origin.
                    :when (and (= row/T-SOURCE (aget x row/TYPE))
                               (#{row/SRC-SIGNAL row/SRC-CELL} (aget x row/X-KIND)))]
                (check :delta-log (count (second (aget x row/X-DLOG))) 0)))))))

(defn- limits [instructions]
  (let [depths (reduce (fn [m {:keys [id world op]}]
                         (if (#{:fork :fork-owned :fork-after-cleanup :fork-effect-world :instantiate} op)
                           (assoc m id (inc (get m world 0)))
                           m))
                       {:root 0} instructions)
        max-arg (fn [op f] (reduce max 0 (for [cmd instructions :when (op (:op cmd))] (f (:args cmd)))))
        width (max 1
                   (max-arg #{:all :any} (comp count first))
                   (max-arg #{:signal} #(if (vector? (first %)) (count (first %)) 0))
                   (max-arg #{:write} #(if (vector? (second %)) (count (second %)) 0))
                   ;; a router's worker awaits its source and its control stream
                   (max-arg #{:pub :router-task :router-comp} (constantly 2)))]
    {:fork-depth (apply max (vals depths))
     :depth (max (max-arg #{:cleanup-task :close-task :vanished-key :reshaped-reads :interrupted
                            :creator-task-cycle :scope-cycle :m2-cycle :fg-task :fg-task-acyclic :fg-chain :fg-chain-cycle} (constantly 1))
                 ;; with-scope's region and the finally clause's
                 (max-arg #{:scoped-cleanup-task} (constantly 2))
                 (max-arg #{:scoped-task} first))
     :width (max width (max-arg #{:chain-reader :stale-adoption :dup-member} (constantly 2)))
     :effects (max (+ width 2) (max-arg #{:chain-reader} #(+ 2 (* 2 (count (first %))))))}))

(def ^:private cross-refusals
  "The refusal (`::core/invalid`, its `:reason`) each cross-family host operation must
   raise, changing neither world (§8.1 handle lineage, Z#74)."
  {:in-world :lineage :resolve-ref :lineage :merge :lineage :transfer :lineage :fork-owner :lineage
   :close-world :close-world :cleanup-operation :cleanup-operation})

(defn- refusal-kind [f]
  (try (f) :accepted
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
         (let [d (ex-data e)] (if (= ::core/invalid (:type d)) (:reason d) :refused)))))

(defn- merge-admission
  "L12/§9 for merging the sealed, conflict-free fork `child` into `parent`,
   observed before the call from the child's projection (its run rows, which
   include done runs awaiting cleanup, and its resources), its queues (ingress,
   callbacks, ready, resume, start, cleanup, inherited waits) and admissions,
   and the parent's state; not from the engine's merge predicate."
  [^objects parent ^objects child]
  (let [proj (verify/projection child)
        queued (or (not (host/mpsc-empty? (aget child row/W-INGRESS)))
                   (pos? (acount (aget child row/W-CALLBACKS)))
                   (and (not (aget child row/W-UNBORN))
                        (or (some? (aget child row/W-INHERITED-WAITS))
                            (some #(pos? (acount (aget child %))) [row/W-READY row/W-RESUME row/W-START row/W-CLEANUP]))))
        ;; L12: every inherited source the child changed must be a signal (a router the child inherited with
        ;; a live worker writes its streams there)
        fwd (aget child row/W-FWD)
        changed-other (count (for [[id [_ base _ base-read]] (aget child row/W-MBASE)
                                   :let [^objects cx (get fwd id)]
                                   :when (and cx
                                              (or (not= base (aget cx row/VERSION))
                                                  (and (some? base-read) (not= base-read (aget cx row/X-READ))))
                                              (not= row/SRC-SIGNAL (aget cx row/X-KIND)))]
                               id))
        ev {:runs (count (:runs proj)) :resources (count (:res proj)) :changed-other changed-other
            :admitting (host/kids-count (aget child row/W-ADMITTING)) :queued (boolean queued)
            :sealed (host/flag? (aget child row/W-SEALED)) :mergeable (some? (aget child row/W-MBASE))
            :child-gone (boolean (or (aget child row/W-RELEASED) (aget child row/W-UNBORN)))
            :parent-closed (boolean (or (aget parent row/W-RELEASED) (aget parent row/W-SHUT) (aget parent row/W-CLOSE)
                                        (host/flag? (aget parent row/W-SEALED))))}]
    (assoc ev :expected (and (:sealed ev) (:mergeable ev) (not (:child-gone ev)) (not (:parent-closed ev))
                             (zero? (:runs ev)) (zero? (:resources ev)) (zero? (:admitting ev)) (not queued)
                             (zero? changed-other)))))

;; A body also runs in a host fork that copies it before it ran: a task spawned and not yet started, or a
;; computation invalidated and not yet rerun. Its `pub` then makes a router in each world, so the boxes such
;; bodies fill are kept by creator world: :router-task's router, :router-comp's routers in run order. A `sub`
;; of world w takes w's own entry, else its nearest ancestor's (the one w inherits).
(defn- router-of [^objects w by-creator]
  (some by-creator (cons (aget w row/ID) (map first (aget w row/W-LINEAGE)))))

(defn- execute! [{:keys [worlds handles publications results boundaries trace pub-ops root-of]} w
                 {:keys [id world op args]}]
  (let [get-result #(get @results %)
        handle (fn [k]
                 (let [[origin h] (get @handles k)
                       addr [world k]]
                   (if (= origin world) h
                       (or (get-result addr)
                           (let [alias (core/in-world w h)]
                             (vswap! results assoc addr alias)
                             alias)))))
        [a b c] args
        out (fn [h] (vswap! handles assoc id [world h]))
        put (fn [x] (vswap! results assoc id x))]
    (case op
      :signal (out (core/signal w a))
      :deferred (out (core/deferred w))
      :track (let [s (handle a)] (out (spin (iv/get-new (track s)))))
      :derive (let [h (handle a)] (out (spin (await h))))
      :self-write (let [s (handle a)]
                    (out (spin (let [value (iv/get-new (track s))]
                                 (when (= b value) (core/write! s c))
                                 value))))
      :rerun (core/rerun! (handle a))
      :count-runs (let [n (atom a)] (out (spin (swap! n inc))))
      :vanished-key (let [tick (handle a)
                          branch (atom 0)]
                      (put branch)
                      (out (spin (core/with-key @branch (spin :child))
                                 (try (iv/get-new (track tick)) (finally nil)))))
      (:reshaped-reads :interrupted)
      (let [branch (atom 0)
            [left right tick gate] (mapv handle args)]
        (put branch)
        (out (if (= :interrupted op)
               (interrupted branch left right tick gate)
               (reshaped branch left right tick))))
      :change (do (reset! (get-result a) c) (core/write! (handle b) c))
      :stale-adoption (out (apply stale-adoption (handle a) @(get-result a) (map handle (rest args))))
      :cycle (let [target (volatile! nil)
                   inner (spin (await-all [(deref target)]))
                   outer (spin (await inner))]
               (vreset! target outer)
               (out outer))
      :creator-cycle
      (let [s (handle a)
            self (volatile! nil)
            cell (volatile! nil)
            creates? (fn [v] (or (nil? c) (= c v)))
            h (case b
                :direct (spin (let [v (iv/get-new (track s))]
                                (vreset! cell (when (creates? v) (spin [:k (await @self)])))
                                v))
                :sibling (spin (let [v (iv/get-new (track s))]
                                 (vreset! cell (when (creates? v)
                                                 (let [d (spin (await @self))]
                                                   (spin [:k (await d)]))))
                                 v))
                :nested (spin (let [v (iv/get-new (track s))]
                                (vreset! cell (when (creates? v)
                                                (spin (await (spin [:k (await @self)])))))
                                v))
                ;; K also awaits a chain only it holds: forward garbage behind
                ;; the cycle once it is let go
                :tail (let [d (reduce (fn [p _] (spin (inc (await p)))) (spin 0) (range 3))]
                        (spin (let [v (iv/get-new (track s))]
                                (vreset! cell (when (creates? v) (spin (do (await d) [:k (await @self)]))))
                                v))))]
        (vreset! self h)
        (put cell)
        (out h))
      :fg-task
      (let [s (handle a)
            g (handle b)
            self (volatile! nil)
            h (spin (let [v (iv/get-new (track s))
                          _t1 (task (await @self))
                          t2 (task (await g))]
                      (await t2)
                      v))]
        (vreset! self h)
        (out h))
      :fg-task-acyclic
      (let [s (handle a)
            g (handle b)
            h (spin (let [v (iv/get-new (track s))
                          t2 (task (await g))]
                      (await t2)
                      v))]
        (out h))
      :fg-chain
      (let [s (handle a)
            g (handle b)
            h (spin (let [v (iv/get-new (track s))
                          x (task (await g))
                          d (spin (await x))]
                      (await d)
                      v))]
        (out h))
      :fg-chain-cycle
      (let [s (handle a)
            g (handle b)
            self (volatile! nil)
            h (spin (let [v (iv/get-new (track s))
                          _t1 (task (await @self))
                          x (task (await g))
                          d (spin (await x))]
                      (await d)
                      v))]
        (vreset! self h)
        (out h))
      :creation (out @(get-result a))
      :cell (out @(get (get-result a) b))
      ;; C creates K, which awaits C and creates K2, which awaits K: two
      ;; cycles sharing K
      :nested-cycle
      (let [s (handle a)
            self (volatile! nil)
            kself (volatile! nil)
            cells {:k (volatile! nil) :k2 (volatile! nil)}
            h (spin (let [v (iv/get-new (track s))
                          k (spin (let [x (await @self)]
                                    (vreset! (:k2 cells) (spin [:k2 (await @kself)]))
                                    [:k x]))]
                      (vreset! kself k)
                      (vreset! (:k cells) k)
                      v))]
        (vreset! self h)
        (put cells)
        (out h))
      ;; T1's tasks: T3 awaits C; T2 (host-awaited, run scope materialized by
      ;; T4) parks inside a finally region that waits on a cleanup operation,
      ;; so a cancelled T2's run is done long before it retires
      :m2-cycle
      (let [s (handle a)
            g (handle b)
            ack (volatile! nil)
            op (impl/cleanup-operation w (@worlds c) (fn [ok err] (vreset! ack [ok err]) nil))
            self (volatile! nil)
            t2 (volatile! nil)
            h (spin (let [v (iv/get-new (track s))
                          t1 (task (let [_t3 (task (await @self))
                                         x (task (let [_t4 (task :x)]
                                                   (try (await g) (finally (core/await-finalization op)))))]
                                     (vreset! t2 x)
                                     (await g)
                                     v))]
                      (await t1)))]
        (vreset! self h)
        (put {:t2 t2 :ack ack})
        (out h))
      :m2-finish ((first @(:ack (get-result a))) b)
      ;; T1's tasks: T3 awaits C, T2 (host-awaited) awaits g2; T1 detaches T2
      ;; to the root scope after g1
      :detach-cycle
      (let [s (handle a)
            [g1 g2 g3] (mapv handle (rest args))
            self (volatile! nil)
            t2 (volatile! nil)
            h (spin (let [v (iv/get-new (track s))
                          t1 (task (let [_t3 (task (await @self))
                                         x (task (await g2))]
                                     (vreset! t2 x)
                                     (await g1)
                                     (impl/detach-to! x (impl/root-scope w))
                                     (await g3)
                                     v))]
                      (await t1)))]
        (vreset! self h)
        (put t2)
        (out h))
      :creator-task-cycle
      (let [s (handle a)
            g (handle b)
            n (or c 1)
            fin? (boolean (get args 3))
            self (volatile! nil)
            h (spin (let [v (iv/get-new (track s))]
                      (loop [i 0]
                        (when (< i n)
                          (if fin?
                            (task (try (await @self) (finally nil)))
                            (task (await @self)))
                          (recur (inc i))))
                      (await g)
                      v))]
        (vreset! self h)
        (out h))
      :scope-cycle
      (let [s (handle a)
            g (handle b)
            self (volatile! nil)
            t4 (volatile! nil)
            h (spin (let [v (iv/get-new (track s))
                          t1 (task (let [_t3 (task (await @self))]
                                     (if (= :explicit c)
                                       (core/with-scope (await g))
                                       (let [x (task (await g))]
                                         (vreset! t4 x)
                                         (await x)))
                                     v))]
                      (await t1)))]
        (vreset! self h)
        (put t4)
        (out h))
      :dup-member
      (let [s (handle a)
            kself (volatile! nil)]
        (out (spin (let [v (iv/get-new (track s))
                         k (spin (let [t (task (await-all [@kself @kself]))]
                                   (await t)))]
                     (vreset! kself k)
                     (if (= v b) (await k) v)))))
      :savepoint-cycle
      (let [self (volatile! nil)
            h (spin (let [k (task (let [_t (task (await @self))]
                                    [:k (core/savepoint :generated 0)]))]
                      (await k)))]
        (vreset! self h)
        (out h))
      ;; T21 wind-down (spec T21, option C): C's task K parks inside an explicit scope, so the scope's
      ;; nearest run is a computation-owned task's
      :comp-scope (let [g (handle a)]
                    (out (spin (let [k (task (core/with-scope (await g)))] (await k)))))
      ;; sample 91's shape: C awaits a fork-local task L (parked on `d`) after creating K, whose task T awaits
      ;; C; K parks at a savepoint. A derived world inherits L's run and retires it first (T28, §8.1 F6)
      :savepoint-cycle-local
      (let [d (handle a)
            self (volatile! nil)
            lt (task-with {:fork-local? true} (await d))
            h (spin (let [k (task (let [_t (task (await @self))]
                                    [:k (core/savepoint :generated 0)]))]
                      [(await lt) (await k)]))]
        (vreset! self h)
        (out h))
      ;; K2 (spawning T, which awaits C) parks at a savepoint at once; K1 parks
      ;; at one after `g`, so the world's last publication is K1's
      :savepoint-cycle2
      (let [g (handle a)
            self (volatile! nil)
            h (spin (let [k1 (task (do (await g) [:k1 (core/savepoint :generated 1)]))
                          _k2 (task (let [_t (task (await @self))] [:k2 (core/savepoint :generated 2)]))]
                      (await k1)))]
        (vreset! self h)
        (out h))
      :task-owner (let [gate (handle a)
                        child (volatile! nil)]
                    (put child)
                    (out (spin (vreset! child (task (await gate))) :owner)))
      :chain-reader (out (chain-reader (mapv handle a) (mapv #(deref (get-result %)) a)
                                       (handle b) (handle c)))
      :task (let [d (handle a)] (out (task (await d))))
      ;; §4.3 routers: a `Router` is no handle (it names its router in any world of the family): kept as a
      ;; result. :pub's, or the box a body's `pub` fills (a task's, a computation's runs'), by creator world
      ;; (`router-of`)
      :stream (out (core/stream))
      :pub (put (ps/pub (core/position (handle a)) :t))
      :router-task (let [box (volatile! nil)
                         src (core/position (handle a))
                         d (handle b)]
                     (put box)
                     (out (if c
                            (task-with {:fork-local? true} (do (vreset! box (ps/pub src :t)) (await d)))
                            (task (let [r (ps/pub src :t)]
                                    (vswap! box assoc (.-creator ^#?(:clj org.replikativ.spindel.impl.engine.Router :cljs impl/Router) r) r)
                                    (await d))))))
      :router-comp (let [seen (volatile! {})
                         sig (handle a)
                         src (core/position (handle b))
                         park (handle c)]
                     (put seen)
                     (out (spin (let [_ (iv/get-new (track sig))
                                      p (ps/pub src :t)]
                                  (vswap! seen update (.-creator ^#?(:clj org.replikativ.spindel.impl.engine.Router :cljs impl/Router) p) (fnil conj []) p)
                                  (await park)))))
      :sub (let [r (get-result a)
                 r (if (volatile? r) @r r)]
             (out (ps/sub (if (map? r) (router-of w r) r) b)))
      :comp-sub (out (ps/sub (nth (router-of w @(get-result a)) b) c))
      :append (let [[t x] b] (core/append! (handle a) {:t t :x x}))
      :close-stream (if (some? b)
                      (core/close! (handle a) (ex-info "generated close" {:value b}))
                      (core/close! (handle a)))
      ;; a subscription's elements to its end (the reply's position, read in a task)
      :topic (let [r (handle a)] (out (task (await (as/into [] (await r))))))
      :cleanup-task
      (let [ack (volatile! nil)
            op (impl/cleanup-operation w (@worlds a) (fn [ok err] (vreset! ack [ok err]) nil))]
        (put ack)
        (out (task (try b (finally (core/await-finalization op))))))
      ;; T21's wind-down keeps a run executing a finally clause (option C): its run scope and the explicit scope
      ;; around the clause stay open (the explicit scope makes the run scope own a row, so the projection shows it)
      :scoped-cleanup-task
      (let [ack (volatile! nil)
            op (impl/cleanup-operation w (@worlds a) (fn [ok err] (vreset! ack [ok err]) nil))]
        (put ack)
        (out (task (core/with-scope (try b (finally (core/await-finalization op)))))))
      ;; a task parked inside an explicit scope, with a finally clause: cancelled, it is done and in cleanup, not yet
      ;; in its finally clause, until its cleanup slice enters the clause
      :finally-task (let [d (handle a)] (out (task (try (core/with-scope (await d)) (finally nil)))))
      :close-task (let [target (@worlds a)]
                    (out (task (try b (finally (core/await-finalization (core/close-world! target)))))))
      :finish-cleanup ((first @(get-result a)) b)
      :fail-cleanup ((second @(get-result a)) (ex-info "generated cleanup failure" {:value b}))
      :all (let [hs (mapv handle a)] (out (spin (await-all hs))))
      :any (let [hs (mapv handle a)] (out (task (await-any hs))))
      :scoped-task (out (scope-task a (handle b) c))
      :with-key (out (keyed (handle a) b))
      :for-keyed (out (keyed-for (handle a) b))
      :publish (out (task (core/savepoint :generated a)))
      :observe (let [xs (volatile! [])
                     stop (core/observe! (handle a) (fn [v e] (vswap! xs conj (result v e))))]
                 (put {:values xs :stop stop}))
      :unobserve ((:stop (get-result a)))
      (:read :read-merged :watch-result) (put {:values (demand-result (handle a))})
      :watch-join (let [calls (volatile! 0)]
                    (core/on-joined (handle a) #(vswap! calls inc))
                    (put calls))
      :write (core/write! (handle a) b)
      :deliver (core/deliver! (handle a) b)
      :cancel (core/cancel-task! (handle a))
      :refused-delivery (let [before (count (verify/log w))
                              pre (verify/projection w)]
                          (core/deliver! (handle a) b)
                          (let [entry (nth (verify/log w) before nil)
                                post (verify/projection w)]
                            (when (false? (:accepted entry))
                              (vswap! trace conj {:world (core/world-id w) :index before :item (:item entry)
                                                  :next-id (:next-id post) :root (root-of w)}))
                            (put (assoc (select-keys entry [:item :accepted]) :preserved? (= pre post)))))
      (:fork :fork-owned :fork-after-cleanup)
      (do
        (when (= op :fork-after-cleanup) ((first @(get-result a)) b))
        (let [owner (when (= :fork-owned op) a)
              child (core/fork! w (cond-> {:mergeable? true} owner (assoc :owner (@worlds owner))))
              idx (last-index w #(= [:fork-host (core/world-id child)] %))]
          (vswap! boundaries assoc id (cond-> {:kind :fork-host :from world :at idx}
                                        owner (assoc :owner owner)))
          (vswap! worlds assoc id child)))
      ;; the `(fork)` effect in a task body (D3/Q4): one commit `[:fork r c]` takes the child's resource,
      ;; activation and wait edge, then the child world's id. The parent's copy keeps the child and awaits `a`;
      ;; in the child the run resumes at the effect with [:child nil] and returns :child
      :fork-effect (let [d (handle a)
                         child (volatile! nil)]
                     (put child)
                     (out (task (let [[side x] (core/fork)]
                                  (if (= side :parent)
                                    (do (vreset! child x) (await d))
                                    side)))))
      ;; the body fork's child world, once the effect committed (the instruction drains first)
      :fork-effect-world (let [child @(get-result a)
                               _ (when-not child
                                   (throw (ex-info "the body fork has not committed"
                                                   {:failure {:kind :tooling :event :fork-effect :instruction id}})))
                               c (core/world-id child)
                               idx (last-index w #(and (= :fork (first %)) (= c (last %))))]
                           (vswap! boundaries assoc id {:kind :fork :from world :at idx})
                           (vswap! worlds assoc id child))
      :seal (core/seal! w)
      ;; with the child's quiescence (§9) just before the call: independent evidence for a refusal
      :merge (let [c (get @worlds a)]
               (vswap! results assoc [:merge-evidence id] (merge-admission w c))
               (put (core/merge! w c)))
      ;; an operation of world w naming an object b of another family whose world and row ids collide with
      ;; w's; c is the other family's world the operation names (the fork F for merge, transfer, close-world
      ;; and cleanup-operation, b's world otherwise). Refused with the kind of `cross-refusals`: across the
      ;; call no world of either family commits, and w and c keep their projections and their ownership and
      ;; close state. :detach of w's task b to c's root scope is one refused item of w's log, naming that
      ;; task and scope
      :cross
      (let [raw (fn [k] (second (get @handles k)))
            other (@worlds c)
            all @worlds
            counts (fn [] (into {} (map (fn [[k ^objects x]] [k (acount (aget x row/W-LOG))])) all))
            evidence (fn [^objects x]
                       (let [h (aget x row/W-HOLDER)]
                         [(aget x row/W-RELEASED) (aget x row/W-CLOSE) (aget x row/W-COMPLETE)
                          (some-> (aget x row/W-SEALED) host/flag?) (some-> (aget x row/W-KIDS) host/kids-count)
                          ;; the token the kid cell holds (a move replaces it in place) and the holder's owner
                          (aget x row/W-CLOSING-KIDS) (some-> (aget x row/W-KID-TOKEN) host/kid-token)
                          (when h (aget ^objects h 0))]))
            same? (fn [x y] (and (= (count x) (count y)) (every? true? (map #(or (identical? %1 %2) (= %1 %2)) x y))))
            before (counts)
            pre [(verify/projection w) (verify/projection other)]
            ev [(evidence w) (evidence other)]
            expected (when (= :detach a)
                       [:detach (aget ^objects (aget ^objects (.-cell ^#?(:clj org.replikativ.spindel.impl.engine.Handle :cljs impl/Handle) @(get-result b)) 0) row/ID)
                        (aget ^objects (impl/root-scope other) row/ID)])
            outcome (refusal-kind
                     (case a
                       :in-world #(core/in-world w (raw b))
                       :resolve-ref #(core/resolve-ref w (core/world-ref (raw b)))
                       :merge #(core/merge! w other)
                       :transfer #(core/transfer! other w)
                       :fork-owner #(core/fork! w {:owner other :mergeable? true})
                       :close-world #(core/close-world! w other)
                       :cleanup-operation #(impl/cleanup-operation w other (fn [_ _] nil))
                       :detach #(impl/detach-to! @(get-result b) (impl/root-scope other))))
            after (counts)
            ^objects log (aget ^objects w row/W-LOG)]
        (put {:outcome outcome
              :expected expected
              :own (mapv #(select-keys (anth log %) [:item :accepted]) (range (before world) (acount log)))
              :grown (into {} (keep (fn [[k n]] (when (not= n (after k)) [k (- (after k) n)]))) before)
              :preserved? (= pre [(verify/projection w) (verify/projection other)])
              :evidence? (every? true? (map same? ev [(evidence w) (evidence other)]))}))
      ;; the local control of the cross-family detach: w's task, owned by its parent's run scope, detached
      ;; to w's root scope is accepted. Drained at once (awaited): the parent's body runs before a later
      ;; host fork could copy it, so the child is w's
      :inner-task (let [gate (handle a)
                        child (volatile! nil)]
                    (put child)
                    (out (task (vreset! child (task (await gate))) (await gate))))
      ;; after a drain: the parent task has run and made its child
      :detach-local
      (let [k (or @(get-result a)
                  (throw (ex-info "the inner task has not started"
                                  {:failure {:kind :tooling :event :detach-local :instruction id}})))
            ^objects log (aget ^objects w row/W-LOG)
            n (acount log)]
        (impl/detach-to! k (impl/root-scope w))
        (put {:expected [:detach (aget ^objects (aget ^objects (.-cell ^#?(:clj org.replikativ.spindel.impl.engine.Handle :cljs impl/Handle) k) 0) row/ID)
                         (aget ^objects (impl/root-scope w) row/ID)]
              :own (mapv #(select-keys (anth log %) [:item :accepted]) (range n (acount log)))}))
      ;; the fixture of a mergeable fork a with a retired task b its registry retains: b's row with its
      ;; result, and no run of b
      :retained-task (let [proj (verify/projection (@worlds a))
                           kid (aget ^objects (aget ^objects (.-cell ^#?(:clj org.replikativ.spindel.impl.engine.Handle :cljs impl/Handle) (second (get @handles b))) 0) row/ID)]
                       (put {:result (get-in proj [:tasks kid :result])
                             :runs (filterv #(= kid (:of %)) (vals (:runs proj)))}))
      ;; two root worlds' first signals: the same row ID, distinct values
      :aligned (let [[x y] (map #(second (get @handles %)) args)
                     rid (fn [h] (aget ^objects (aget ^objects (.-cell ^#?(:clj org.replikativ.spindel.impl.engine.Handle :cljs impl/Handle) h) 0) row/ID))]
                 (put {:ids [(rid x) (rid y)]}))
      ;; a task of w using a handle of another family in its body: the effect refuses (:lineage)
      :cross-body
      (let [h (second (get @handles b))]
        (out (task (try (case a
                          :write (core/write! h 1)
                          :track (track h)
                          :await (await h))
                        :accepted
                        (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
                          (let [d (ex-data e)] (if (= ::core/invalid (:type d)) (:reason d) :refused)))))))
      :release-world (core/release-world! w)
      ;; after a drain, once the new owner of world a was released: a is complete when the transfer `b`
      ;; moved it; when it was skipped (JS, a world that is not inline) its original owner keeps it, live
      :completed (put {:complete? (core/complete? (@worlds a)) :released? (boolean (aget ^objects (@worlds a) row/W-RELEASED))})
      :close-request (core/close-world! w (@worlds a))
      :publication (let [pub (get @publications world)]
                     (put pub))
      :instantiate (let [pub (get-result a)
                         child (core/instantiate pub)
                         idx (last-index w #(and (= :arm (first %)) (= (impl/publication-act pub) (last %))))]
                     (verify/inherit-coherence! w (impl/publication-act pub) child)
                     (vswap! trace conj {:instance-id (core/world-id child) :root (root-of w)})
                     (vswap! boundaries assoc id {:kind :instance :from world :at idx})
                     (vswap! worlds assoc id child))
      :activate (core/activate! w a)
      ;; S2, S7, S9 on the publication of this world. Before the call, the engine's publication state and the
      ;; world's log length: the oracle checks that the model's `pub-pending` (its savepoint armed at that commit)
      ;; is the engine's `:pending` (spindel.oracle.generated `pub-op-failure`, docs/readings.md L2-3)
      (:resume :abandon :dispose)
      (let [pub (get-result a)
            ;; the publication's world (the instruction may run on another world's host)
            k (some (fn [[k p]] (when (identical? p pub) k)) @publications)]
        (vswap! pub-ops conj {:world k :log-length (count (verify/log (@worlds k))) :act (impl/publication-act pub) :op op
                              :pending? (= :pending (impl/publication-phase pub))})
        (case op
          :resume (core/resume! pub b)
          :abandon (core/abandon! pub)
          :dispose (core/dispose! pub)))
      ;; S3 of a disposed publication is refused (the basis is gone)
      :instantiate-disposed (put (try (core/instantiate (get-result a)) :instantiated
                                      (catch #?(:clj Exception :cljs :default) e
                                        (let [d (ex-data e)] (when (= ::core/invalid (:type d)) (:reason d))))))
      (:observer-value :join-count :fence) nil)))

(defn- check! [failures {:keys [results]} {:keys [id op args world]}]
  (let [[a b] args
        found (get @results id)
        failure (case op
                  :read (let [values @(:values found)]
                          (when-not (and (= 1 (count values)) (contains? b (first values)))
                            {:expected b :actual values}))
                  :observer-value (let [values @(:values (get @results a))]
                                    (when-not (= b (peek values))
                                      {:expected b :actual values}))
                  :join-count (let [calls @(get @results a)]
                                (when (not= b calls) {:expected b :actual calls}))
                  :publication (when-not found {:expected :publication :actual nil})
                  ;; in a run of several families a fragment's fork can inherit another fragment's
                  ;; unfinished runs (the fragments interleave), so the child need not be quiescent (§9):
                  ;; a refusal is correct then, and only then. A :required merge is accepted
                  ;; every merge of a program is of a sealed, conflict-free fork of its parent: its outcome is
                  ;; the admission observed just before the call, in both directions; a :required merge's
                  ;; fixture must be admissible
                  :merge (let [{:keys [expected] :as evidence} (get @results [:merge-evidence id])]
                           (cond
                             (not= expected found) {:expected expected :actual found :evidence evidence}
                             (and (= :required b) (not (true? expected)))
                             {:expected :admissible-fixture :actual found :evidence evidence}))
                  ;; [h merge before after]: the merged value when the merge was accepted
                  :read-merged (let [values @(:values found)
                                     expected (if (true? (get @results b)) (nth args 3) (nth args 2))]
                                 (when-not (and (= 1 (count values)) (contains? expected (first values)))
                                   {:expected expected :actual values}))
                  :cross (let [{:keys [outcome own grown preserved? evidence? expected]} found]
                           (if (= :detach a)
                             (when-not (and (= :accepted outcome) preserved? evidence?
                                            (= [{:item expected :accepted false}] own)
                                            (= {world 1} grown))
                               {:expected [:refused expected] :actual found})
                             (when-not (and (= (cross-refusals a) outcome) (empty? own) (empty? grown) preserved? evidence?)
                               {:expected (cross-refusals a) :actual found})))
                  :detach-local (let [{:keys [own expected]} found]
                                  (when-not (= [{:item expected :accepted true}] own)
                                    {:expected [:accepted expected] :actual found}))
                  :retained-task (when-not (and (= :ok (first (:result found))) (empty? (:runs found)))
                                   {:expected :retained-done-task :actual found})
                  :aligned (let [[x y] (:ids found)]
                             (when-not (= x y) {:expected :same-row-id :actual (:ids found)}))
                  ;; :skipped only on JS for a world that is not inline (`top-level-transfer!`)
                  :transfer (when-not (or #?(:cljs (= :skipped found)) (= (nth args 2) found))
                              {:expected (nth args 2) :actual found})
                  :completed (let [moved (get @results b)]
                               (if (= :skipped moved)
                                 (when-not (= {:complete? false :released? false} found)
                                   {:expected :live-with-its-original-owner :actual found})
                                 (when-not (and (true? moved) (true? (:complete? found)))
                                   {:expected :complete :actual found :moved moved})))
                  :instantiate-disposed (when-not (= :disposed found) {:expected :disposed :actual found})
                  :refused-delivery (when-not (and (= :deliver (first (:item found)))
                                                   (false? (:accepted found)) (:preserved? found))
                                      {:expected :refusal :actual found})
                  nil)]
    (when failure
      (vswap! failures conj (assoc failure :kind :host :event op :instruction id)))))

(defn- entered-set [] #?(:clj (java.util.Collections/newSetFromMap (java.util.IdentityHashMap.)) :cljs (js/Set.)))
(defn- entered? [s w] #?(:clj (.contains ^java.util.Set s w) :cljs (.has s w)))
(defn- enter! [s w] (when w #?(:clj (.add ^java.util.Set s w) :cljs (.add s w))))

(defn- checkpoint
  "Each world's observations. A derived world not entered yet (`entered`, recorded as its gate is left,
   independently of its queues) reports its run count as :pre-entry-runs (F6): the runs its first entry
   retires or collects are still counted. Its journal is then empty, which the replay checks."
  [roots entered worlds step]
  {:step step
   :log-length (into (by-world) (map (fn [[k ^objects w]] [k (acount (aget w row/W-LOG))])) worlds)
   :obs (into (by-world)
              (map (fn [[k ^objects w]]
                     [k (assoc {:complete? (core/complete? w)
                                :released? (boolean (aget w row/W-RELEASED))
                                :kids (when-let [kids (aget w row/W-KIDS)] (host/kids-count kids))}
                               (if (and (not (contains? roots k)) (not (entered? entered w)))
                                 :pre-entry-runs
                                 :runs)
                               (aget w row/W-RUNS))]))
              worlds)})

(defn- handle-ids
  "Instruction id -> engine id of the row its handle names, for coverage."
  [handles]
  (into (sorted-map)
        (keep (fn [[id [_ h]]]
                (when (instance? #?(:clj org.replikativ.spindel.impl.engine.Handle :cljs impl/Handle) h)
                  (when-let [^objects x (aget ^objects (.-cell #?(:clj ^org.replikativ.spindel.impl.engine.Handle h
                                                                  :cljs ^impl/Handle h)) 0)]
                    [id (aget x row/ID)]))))
        handles))

(defn- split-families
  "The per-family parts of a run of `roots` (each root and its descendants are
   one family, whose world and row ids collide with the other families'): its
   worlds, its commit trace, its close and handle events, observations and
   publication operations, and the handle ids of its worlds."
  [roots root-of worlds family trace events-of handle-events-of observations pub-ops handles]
  (let [label-root (into {} (map (fn [[k w]] [k (root-of w)])) worlds)
        mine? (fn [r k] (= r (label-root k)))]
    (into (sorted-map)
          (map (fn [r]
                 [r {:family (into (by-world) (filter #(mine? r (key %))) family)
                     :trace (into [] (comp (filter #(= r (:root %))) (map #(dissoc % :root))) trace)
                     :close-events (events-of (worlds r))
                     :handle-events (handle-events-of (worlds r))
                     :observations (mapv (fn [cp]
                                           (-> cp
                                               (update :log-length #(into (by-world) (filter (fn [e] (mine? r (key e)))) %))
                                               (update :obs #(into (by-world) (filter (fn [e] (mine? r (key e)))) %))))
                                         observations)
                     :pub-ops (filterv #(mine? r (:world %)) pub-ops)
                     :ids (handle-ids (into {} (filter (fn [[_ [origin _]]] (mine? r origin))) handles))}]))
          roots)))

#?(:clj
   (defn- held-reply
     "The reply a host caller waits for (an engine `promise` made on that
      caller's thread). Waiting acknowledges the phase: `acks` gets
      [:waiting delivered? release!], every submission of the phase made
      before. A delivery, made in a turn, reaches the caller only once the
      driver calls release! after that turn."
     [^java.util.concurrent.BlockingQueue acks]
     (let [value (atom ::none)
           release (java.util.concurrent.CountDownLatch. 1)
           ack! #(.put acks [:waiting (fn [] (not= ::none @value)) (fn [] (.countDown release))])]
       (reify
         clojure.lang.IDeref
         (deref [_] (ack!) (.await release) @value)
         clojure.lang.IBlockingDeref
         (deref [_ ms timeout-val]
           (ack!)
           (if (.await release ms java.util.concurrent.TimeUnit/MILLISECONDS) @value timeout-val))
         clojure.lang.IPending
         (isRealized [_] (zero? (.getCount release)))
         clojure.lang.IFn
         (invoke [this x] (when (compare-and-set! value ::none x) this))))))

#?(:clj
   (defn- threaded-transfer!
     "C2 R6 transfer of `c` to `n` by a host caller on its own thread, the
      worlds not inline: the caller queues each phase (reservation, move) and
      waits for its reply while the driver thread runs the turns. The two
      alternate by explicit acknowledgement: the driver runs turns only after
      the caller acknowledged that it waits (`held-reply`; its submissions are
      in the inbox by then), releases the reply after the turn that delivered
      it, then waits for the caller's next acknowledgement or its end. So the
      schedule's choices decide as on one thread."
     [scheduler c n deadline]
     (let [acks (java.util.concurrent.LinkedBlockingQueue.)
           result (promise)
           t (Thread. ^Runnable (fn [] (deliver result (try (core/transfer! c n)
                                                            (catch Exception e [:error (ex-message e) (ex-data e)])))
                                  (.put acks [:done])))
           make-promise promise
           late! #(throw (ex-info "the transfer's host caller made no progress"
                                  {:failure {:kind :scheduler :event :transfer-caller}}))
           next-ack #(or (.poll acks (max 1 (quot (- deadline (now-ns)) 1000000)) java.util.concurrent.TimeUnit/MILLISECONDS)
                         (late!))]
       (.setDaemon t true)
       (with-redefs [promise (fn [] (if (identical? t (Thread/currentThread)) (held-reply acks) (make-promise)))]
         (.start t)
         (loop [[tag delivered? release!] (next-ack)]
           (when (= :waiting tag)
             ;; turns until the waited-for reply is delivered; released only after that turn
             (loop []
               (cond (delivered?) nil
                     ((:turn! scheduler)) (recur)
                     :else (late!)))
             (release!)
             (recur (next-ack))))
         (.join t 1000))
       @result)))

(defn- top-level-transfer!
  "C2 R6 transfer of world `c` to `n` from outside every gate (a host
   operation, B7), with every queue drained before and after. An inline world
   answers the call on the driver thread; otherwise (JVM) a host caller on
   another thread waits for the driver's turns (`threaded-transfer!`). On JS
   a world that is not inline would leave the caller waiting on the only
   thread: skipped there."
  [scheduler schedule worlds [c n] deadline]
  (drain! scheduler)
  (let [r (if (:inline? schedule)
            (try (core/transfer! (worlds c) (worlds n))
                 (catch #?(:clj Exception :cljs :default) e [:error (ex-message e) (ex-data e)]))
            #?(:clj (threaded-transfer! scheduler (worlds c) (worlds n) deadline)
               :cljs :skipped))]
    (drain! scheduler)
    r))

(defn run-program [{:keys [instructions roots]} schedule deadline]
  (let [roots (or roots [:root])
        scheduler (scheduler schedule deadline)
        limits (limits instructions)
        failures (volatile! [])
        trace (volatile! [])
        worlds (volatile! (zipmap roots (repeat nil)))
        ;; the worlds whose gate was entered (F6), recorded by the engine functions every entry runs
        entered (entered-set)
        root-of (fn [w]
                  (let [f (aget ^objects w row/W-FAMILY)]
                    (some (fn [r] (when (identical? f (aget ^objects (@worlds r) row/W-FAMILY)) r)) roots)))
        state {:worlds worlds :trace trace :handles (volatile! {}) :publications (volatile! {}) :pub-ops (volatile! [])
               :results (volatile! {}) :boundaries (volatile! (zipmap roots (repeat {:kind :root}))) :root-of root-of
               :entered entered}
        ;; one hook per family: its coherence ledger is keyed by world id, unique only within a family
        make-hook #(verify/delivery-coherence-hook
                    (fn [w item]
                      (try
                        (let [log (aget ^objects w row/W-LOG)
                              i (dec (acount log))
                              proj (:proj (anth log i))
                              violations (into (verify/violations w) (verify/key-violations w))
                              bounds (row-count-violations w proj limits)
                              event {:world (core/world-id w) :index i :item item
                                     :next-id (:next-id proj) :root (root-of w)}]
                          (vswap! trace conj event)
                          (when (seq violations)
                            (vswap! failures conj (assoc event :kind :rule-r :event (first item) :violations violations)))
                          (when (seq bounds)
                            (vswap! failures conj (assoc event :kind :row-bound :event (first item) :bounds bounds))))
                        (catch #?(:clj Exception :cljs :default) e
                          (vswap! failures conj {:kind :tooling :event :verify-hook :message (ex-message e)})))))
        make-hook #(vary-meta (make-hook) assoc ::core/refused-await
                              (fn [w i item]
                                (vswap! trace conj {:world (core/world-id w) :index i :item item :refused-await? true
                                                    :root (root-of w)})))
        keep-alive (alist)
        ticks (volatile! 0)
        tick-step #?(:clj (get schedule :ticks-per-read 0)
                     :cljs (/ (get schedule :ticks-per-read 0) 1000000))
        clock #?(:clj (fn ^long [] (long (vswap! ticks + tick-step)))
                 :cljs (fn [] (vswap! ticks + tick-step)))]
    (with-redefs [host/now clock
                  ;; F6 entry: a drain's turn, the turn after an inline item, or the first entry's collection
                  ;; of what the world inherited (each runs `first-entry!` first, or is it)
                  impl/run-turn-from! (let [f @#'impl/run-turn-from!]
                                        (fn [w n0 delivered0 t00] (enter! entered w) (f w n0 delivered0 t00)))
                  impl/turn-after-item! (let [f @#'impl/turn-after-item!]
                                          (fn ([w] (enter! entered w) (f w))
                                            ([w n delivered? t0] (enter! entered w) (f w n delivered? t0))))
                  impl/inherited-rule-r! (let [f @#'impl/inherited-rule-r!]
                                           (fn [w] (enter! entered w) (f w)))
                  #?@(:cljs [host/macrotask! (:enqueue! scheduler)])
                  ;; Fork closure schedules metadata pruning even without GC.
                  ;; Keep that dedicated executor FIFO and pump it between turns.
                  host/metadata-later! (:later! scheduler)
                  host/on-collect! (fn [x _] (aadd! keep-alive x) nil)]
      ;; every root is created with the same options and the same history before its first commit, so the
      ;; families' world and row ids collide
      (let [made (mapv (fn [_]
                         (verify/check-rule-r!
                          (core/world (merge (select-keys schedule [:inline? :budget :slice-ms])
                                             {:executor (:executor scheduler) :verify? true :hook (make-hook)}))))
                       roots)
            root (first made)]
        (doseq [r made]
          (core/install-handlers! r {:generated (fn [p]
                                                  (let [w (:world p)
                                                        label (some (fn [[k v]] (when (identical? w v) k)) @worlds)]
                                                    (vswap! (:publications state) assoc label p)))}))
        (vreset! worlds (zipmap roots made))
        (try
          (let [pending
                (reduce (fn [pending {:keys [id world op needs args] :as cmd}]
                          (doseq [k (sort needs)] (await-reply! scheduler (pending k) k))
                          (if (= :transfer op)
                            (let [r (top-level-transfer! scheduler schedule @worlds args deadline)]
                              ;; after the transfer: it drains, and the items it runs record their results
                              (vswap! (:results state) assoc id r)
                              ;; the owner the checkpoints (all after the last instruction) observe it under
                              (when (true? r) (vswap! (:boundaries state) assoc-in [(first args) :owner] (second args)))
                              (check! failures state cmd)
                              (assoc pending id (volatile! [:ok nil])))
                            (do
                              (when (#{:completed :detach-local :publication :observer-value :finish-cleanup :fail-cleanup :fork-after-cleanup :fork-effect-world :change :rerun} op) (drain! scheduler))
                              (let [w (@worlds world)
                                    reply (volatile! nil)]
                                (impl/host! w (fn []
                                                (core/with-world w
                                                  (vreset! reply
                                                           (try
                                                             (execute! state w cmd)
                                                             [:ok nil]
                                                             (catch #?(:clj Exception :cljs :default) e [:error e]))))))
                                (when (#{:read :read-merged :observer-value :merge :refused-delivery :instantiate-disposed :publication :cleanup-task :scoped-cleanup-task :close-task :change :rerun :close-request :join-count :fence :cross :detach-local :aligned :completed :inner-task :retained-task} op)
                                  (await-reply! scheduler reply id)
                                  (drain! scheduler)
                                  (check! failures state cmd))
                                (assoc pending id reply)))))
                        {} instructions)]
            (doseq [[id reply] (sort-by key pending)] (await-reply! scheduler reply id)))
          (catch #?(:clj Exception :cljs :default) e
            (vswap! failures conj (or (:failure (ex-data e))
                                      {:kind :tooling :event :execution :message (ex-message e)
                                       :data (ex-data e)}))))
        (drain! scheduler)
        (let [settled (checkpoint (set roots) entered @worlds :settled)
              ;; the worlds are released with their publications still pending: T21's wind-down cancels the
              ;; parked runs (spec T21, §8.2 option C), so the oracle replays it
              _ (doseq [[_ w] (sort-by (comp - core/world-id val) @worlds)]
                  (core/release-world! w))
              _ (drain! scheduler)
              obs (checkpoint (set roots) entered @worlds :finished)
              family (into (by-world)
                           (map (fn [[k w]]
                                  (let [log (verify/log w)
                                        ;; the close events are the family's (ids are unique in it)
                                        terminal? (some (fn [[tag id]] (and (= tag :terminal) (= id (core/world-id w))))
                                                        (verify/close-events w))]
                                    (when-not (and (core/complete? w)
                                                   terminal?
                                                   (zero? (host/kids-count (aget ^objects w row/W-KIDS)))
                                                   (nil? (aget ^objects w row/W-CLOSING-KIDS))
                                                   ;; E4: an instance released unborn is
                                                   ;; discarded as if dropped; its inherited
                                                   ;; rows go with the world object
                                                   (or (aget ^objects w row/W-UNBORN)
                                                       (= 1 (host/msize (aget ^objects w row/W-REG)))))
                                      (vswap! failures conj {:kind :host :event :final-state :world k
                                                             :observation (get-in obs [:obs k])}))
                                    [k (assoc (get @(:boundaries state) k)
                                              :log log :engine-id (core/world-id w) :refusal-state? true)]))) @worlds)
              ;; how the transfers and cross-family operations came out, for coverage
              by-id (into {} (map (juxt :id identity)) instructions)
              outcomes (frequencies (keep (fn [[id r]]
                                            (case (:op (by-id id))
                                              :transfer [:transfer (if (vector? r) :error r)]
                                              :cross [:cross (first (:args (by-id id))) (:outcome r)]
                                              nil))
                                          @(:results state)))
              base {:failures @failures :decisions @(:decisions scheduler) :limits limits :outcomes outcomes}]
          (if (= [:root] roots)
            (merge base {:family family :close-events (verify/close-events root) :handle-events (verify/handle-events root)
                         :observations [settled obs]
                         :trace (mapv #(dissoc % :root) @trace) :ids (handle-ids @(:handles state))
                         :pub-ops @(:pub-ops state)})
            (assoc base :families (split-families roots root-of @worlds family @trace verify/close-events verify/handle-events
                                                  [settled obs] @(:pub-ops state) @(:handles state)))))))))
