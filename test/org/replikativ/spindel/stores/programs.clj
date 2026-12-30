(ns org.replikativ.spindel.stores.programs
  "Random programs over world stores, one thing at a time. Every turn of a world, operation and
   deletion is an entry of one queue, taken in an order that the seed decides, also from
   within store functions. Beside each world a record is kept of the writes that it
   has to see: those at its cut and those that happened in it. After every step it is
   compared with what the layer and the store have."
  (:require [clojure.set :as set]
            [clojure.test :refer [is]]
            [org.replikativ.spindel.core :as sp :refer [task]]
            [org.replikativ.spindel.diagnostics :as diag]
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.fake-store :as fake]
            [org.replikativ.spindel.stores.holder :as holder])
  (:import [java.util Random]
           [java.util.concurrent Executor]))

(def ^:dynamic *run* nil)
(defn- rnd [n] (.nextInt ^Random (:rng *run*) (int n)))
(defn- pick [xs] (when (seq xs) (nth (vec xs) (rnd (count xs)))))
(defn- violation! [& what] (swap! (:violations *run*) conj (vec what)))
(defn- count! [k] (swap! (:counts *run*) update k (fnil inc 0)))

;; --- the queue ----------------------------------------------------------------
(defn- enqueue! [f] (swap! (:queue *run*) conj f) nil)
(defn- step-queue! "Runs one entry; false if there is none." []
  (let [q @(:queue *run*)]
    (when (seq q)
      (let [i (rnd (count q)) f (nth q i)]
        (swap! (:queue *run*) #(into (subvec % 0 i) (subvec % (inc i))))
        (f)
        true))))
(def ^:private inside @#'stores/*inside*)
(declare on-host! actions)
(defn- at
  "Called by the store where something else can happen: it runs other entries of the queue, or fails."
  [point]
  (let [depth (:depth *run*)]
    (when (< @depth 3)
      (swap! depth inc)
      (try (with-bindings {#'stores/*inside* false} (when (and @(:failing? *run*) (#{:branched :write :writing} point) (zero? (rnd 12))) ; a close in the middle
                                                      (on-host! (:close actions))
                                                      (dotimes [_ 8] (step-queue!)))
             (dotimes [_ (rnd 3)] (step-queue!)))
           (finally (swap! depth dec))))
    (when (and @(:failing? *run*) (zero? (rnd 25))) (count! [:failed point]) (throw (ex-info "store error" {:type ::store-error :point point})))))

(defn- on-host!
  "Runs `(f)` as the host, on a thread of its own. The queue goes on only while that
   thread waits, so there is still one order."
  [f]
  (let [result (promise)
        host (doto (Thread. ^Runnable (bound-fn* #(deliver result (try [(f)] (catch Throwable t [nil t]))))) (.setDaemon true) (.start))]
    (loop [idle 0]
      (cond (realized? result) nil
            (= Thread$State/RUNNABLE (.getState host)) (do (Thread/onSpinWait) (recur idle))
            (step-queue!) (recur 0)
            (< idle 2000) (do (Thread/sleep 1) (recur (inc idle)))
            :else (do (violation! :host-call-never-ends) (.interrupt host))))
    (let [[value error] (deref result 1000 [nil nil])]
      (if error (throw error) value))))

;; --- what a world has to see ----------------------------------------------------
(defn- expected [world] (get @(:expected *run*) (sp/world-id world)))
(defn- expect! [id seen] (swap! (:expected *run*) assoc id seen))
(defn- happened! [sid token] (swap! (:expected *run*) update-in [(sp/world-id (sp/current-world)) sid] (fnil conj #{}) token))

(defn- check! []
  (doseq [w @(:worlds *run*) :let [{:keys [map holder]} (::stores/stores (rw/g w rw/W-STATE))]
          :when (and holder (not (rw/g w rw/W-RELEASED)) (not (:sealed? @(:state holder))))
          [sid {:keys [version reg]}] map :let [s (get (:stores *run*) (second (:identity reg)))]]
    (cond (not (fake/protected? s version)) (violation! :unprotected (sp/world-id w) sid)
          (nil? (fake/content s version)) (violation! :gone (sp/world-id w) sid)
          (not= (get (expected w) sid) (fake/content s version))
          (violation! :wrong-content (sp/world-id w) sid :expected (get (expected w) sid) :found (fake/content s version)))))

;; --- the holders' own history (V9, V10) -------------------------------------------
(defn- abstract
  "The state of a holder in the proven model, `HolderReach` in
   formal/src/spindel/layer2/settlement.clj. Its deletion begins with the first step
   that is tried."
  [{:keys [sealed? anchor-done? operations children working? failure deleted?]} deleting?]
  {:sealed sealed? :world anchor-done? :host (and sealed? (empty? operations))
   :pending (set (keys children)) :deleted (or deleting? working? (some? failure) deleted?) :hooks deleted?})

(defn- explained?
  "Whether constructors of `HolderReach` lead from `a` to `b`: register, seal, world and host,
   ack, delete and hooks. A holder that never had an anchor counts as one whose world is
   complete from the start."
  [a b child-deleted?]
  (let [began? (fn [k] (and (b k) (not (a k))))
        added (remove (:pending a) (:pending b)) removed (remove (:pending b) (:pending a))]
    (and (every? #(or (b %) (not (a %))) [:sealed :world :host :deleted :hooks])
         (or (empty? added) (not (:sealed a)))
         (every? child-deleted? removed)
         (or (not (began? :world)) (:sealed b))
         (or (not (began? :host)) (:sealed b))
         (or (not (began? :deleted)) (and (:sealed b) (:world b) (:host b) (empty? (:pending b))))
         (or (not (began? :hooks)) (:deleted a))
         (or (= a b) (not (:hooks a))))))

(defn- watch-holder! [k]
  (swap! (:holders *run*) conj k)
  (let [deleting? (atom false)]
    (add-watch (:state k) *run*
               (fn [run _ old new]
                 (binding [*run* run]
                   (let [a (abstract old @deleting?) b (abstract new @deleting?)]
                     (when (:deleted b) (reset! deleting? true))
                     (when-not (explained? a b #(:deleted? @(:state (get-in old [:children %])))) (violation! :not-in-holder-reach (:id k) a b))
                     (when (and (:sealed? old) (seq (remove (set (keys (:operations old))) (keys (:operations new)))))
                       (violation! :entered-after-the-seal (:id k)))
                     (when-not (or (:working? old) (every? (fn [[r bs]] (every? (get-in new [:branches r] #{}) bs)) (:branches old)))
                       (violation! :branch-forgotten (:id k)))))))))

;; --- actions ------------------------------------------------------------------
(def ^:private allowed "What a task may get from the layer besides its value."
  #{::mine ::sp/forked ::store-error ::stores/closed ::stores/contention ::stores/unknown-store})

(defn- body [plan]
  (task
   (loop [[[op sid token how] & more] plan]
     (when op
       (let [before (get (expected (sp/current-world)) sid)
             error (try (case op
                          :write (let [r (stores/write sid (fn [h]
                                                             (swap! h conj token)
                                                             (case how
                                                               :throw (throw (ex-info "mine" {:type ::mine}))
                                                               :forked (do (swap! (:calls *run*) update token (fnil inc 0))
                                                                           (throw (ex-info "looks like the engine's" {:type ::sp/forked})))
                                                               @h))
                                                       {:contentions 50})]
                                   (happened! sid token) (count! :written)
                                   ;; the result is that of the attempt that happened, on what the world had
                                   (when (not= r (get (expected (sp/current-world)) sid)) (violation! :wrong-value token r))
                                   (when (not= how :ok) (violation! :error-swallowed token)))
                          :view (let [seen (stores/view sid identity)]
                                  (count! :viewed)
                                  (when-not (and (every? seen before) (every? (get (expected (sp/current-world)) sid) seen))
                                    (violation! :wrong-view sid seen))))
                        nil
                        (catch Throwable t (or (:type (ex-data t)) t)))]
         (when (and error (not= error ::sp/cancelled))
           (count! [:threw error])
           (when (or (not (allowed error))
                     ;; an injection of the engine has to stay in the layer
                     (and (= error ::sp/forked) (not (and (= op :write) (= how :forked))))) (violation! :unexpected-error op error)))
         (when (= error ::sp/cancelled) (throw (ex-info "cancelled" {:type ::sp/cancelled})))
         (recur more))))))

(defn- live [] (remove #(rw/g % rw/W-RELEASED) @(:worlds *run*)))
(defn- known! [w seen] (expect! (sp/world-id w) seen) (swap! (:worlds *run*) conj w) w)
(defmacro ^:private host [& body]
  `(try ~@body (catch clojure.lang.ExceptionInfo e#
                 (let [type# (:type (ex-data e#))]
                   (count! [:host type#])
                   (when-not (#{::store-error ::stores/closed ::stores/taken ::stores/contention ::sp/released} type#) (violation! :host-error type# (ex-message e#)))
                   nil))))

(defn- plan [n]
  (vec (for [_ (range (inc (rnd n)))]
         [(pick [:write :write :view]) (pick ["a" "a" "a" "b" "b" "b" "c"]) [(sp/world-id @(:root *run*)) (swap! (:tokens *run*) inc)] (pick [:ok :ok :ok :ok :throw :forked])])))

(defn- action "A host's action of the holder that is about to be made; it can fail." [kind]
  (let [run *run* n (count @(:holders *run*))]
    (fn [] (binding [*run* run] (at kind) (swap! (:actions run) conj [n kind])
                    (let [k (nth @(:holders run) n) left (seq (:branches @(:state k)))]
                      (when (and (= :after kind) left) (violation! :after-too-early (:id k))))))))

(def ^:private actions
  {:task (fn [] (when-let [w (pick (remove #{@(:root *run*)} (live)))]
                  (host (swap! (:tasks *run*) conj (sp/with-world w (body (plan 4)))))))
   :fork (fn [] (let [w (pick (live)) seen (atom nil)
                      note (fn [state {:keys [world-id]}] (reset! seen (expected w)) (expect! world-id @seen) state)]
                  (when w
                    (when-let [c (host (case (rnd 4)
                                         (0 1) (stores/fork! w {:init-state (if (zero? (rnd 12)) (fn [_ _] (throw (ex-info "init" {:type ::store-error}))) note)
                                                                :before (action :before) :after (action :after)})
                                         2 (sp/fork! w {:init-state note})
                                         3 (let [root @(:root *run*)]
                                               ;; one item, so the record is that of the cut
                                             (sp/host-call! w #(do (reset! seen (expected w)) (doto (sp/fork! w {:owner root}) (as-> c (expect! (sp/world-id c) @seen))))))))]
                      (count! :forked)

                      (swap! (:worlds *run*) conj c)))))
   :register (fn [] (when-let [w (pick (live))]
                      (let [sid (pick ["a" "b" "c" "d"]) s (pick (vals (:stores *run*)))
                            before (:map (::stores/stores (rw/g w rw/W-STATE)))]
                        (host (do (stores/register! w sid s)
                                  (count! :registered)
                                  (when (or (get before sid) (some #(= [:fake (:id s)] (:identity (:reg %))) (vals before))) (violation! :registered-twice sid)))))))
   :refresh (fn [] (let [w @(:root *run*)]
                     (host (let [canonical #(into {} (map (fn [s] [(:id s) (fake/content s (get-in @(:state s) [:branches "main"]))])) (vals (:stores *run*)))
                                 before (canonical)
                                 versions (stores/refresh! w)]
                             (count! :refreshed)
                             ;; what the application wrote before is there, whatever the layer says
                             (doseq [[sid version] versions :let [id (second (:identity (:reg (get-in (rw/g w rw/W-STATE) [::stores/stores :map sid]))))]]
                               (when-not (set/subset? (before id) (fake/content (get (:stores *run*) id) version)) (violation! :stale-refresh sid)))
                             (expect! (sp/world-id w)
                                      (into {} (for [[sid version] versions]
                                                 [sid (fake/content (get (:stores *run*) (second (:identity (:reg (get-in (rw/g w rw/W-STATE) [::stores/stores :map sid]))))) version)])))))))
   :app (fn [] (fake/app-write! (pick (vals (:stores *run*))) [:app (swap! (:tokens *run*) inc)]))
   :collect (fn [] (run! fake/collect! (vals (:stores *run*))))
   :cancel (fn [] (when-let [t (pick @(:tasks *run*))] (try (sp/cancel-task! t) (catch clojure.lang.ExceptionInfo _))))
   :release (fn [] (when-let [w (pick (remove #{@(:root *run*)} (live)))] (host (sp/release-world! w))))
   :close (fn [] (when-let [k (pick (remove #(= % (stores/holder @(:root *run*))) @(:holders *run*)))] (stores/close! k) (count! :closed)))})

(def ^:private menu (into [] (mapcat (fn [[n k]] (repeat n k)))
                          [[8 :task] [4 :fork] [1 :register] [1 :refresh] [1 :app] [2 :collect] [2 :cancel] [1 :release] [1 :close]]))

(defn- drain!
  "Until everything is deleted. The engine does some of its work on a thread of its own,
   so an empty queue is not yet the end; if a step failed, it is."
  []
  (loop [n 0 idle 0]
    (let [states (map #(deref (:state %)) @(:holders *run*))]
      (cond (> n 20000) (violation! :never-ends)
            (step-queue!) (do (check!) (recur (inc n) 0))
            (every? :deleted? states) nil
            (< idle (if (some :failure states) 20 3000)) (do (Thread/sleep 1) (recur n (inc idle)))))))

(defn- run-program*
  "Runs the program of `seed`: `n` actions, then the host closes the root world, and
   everything has to end. Returns {:violations :counts}."
  [seed n]
  (binding [*run* {:rng (Random. seed) :queue (atom []) :depth (atom 0) :failing? (atom (odd? seed)) :violations (atom []) :counts (atom {})
                   :worlds (atom []) :expected (atom {}) :holders (atom []) :tasks (atom []) :tokens (atom 0) :actions (atom []) :calls (atom {})
                   :root (atom nil)}]
    (binding [*run* (assoc *run* :stores {"a" (fake/fake-store "a" at) "b" (fake/fake-store "b" at) "c" (fake/fake-store "c" at)})]
      (let [run *run*
            root (sp/world {:budget (inc (rnd 4)) :inline? (zero? (rnd 2)) ; so forks fall between a result and the slice that takes it
                            :executor (reify Executor (execute [_ r] (binding [*run* run] (enqueue! #(.run ^Runnable r)))))})
            failing? @(:failing? *run*)]
        (reset! (:root *run*) root)
        (known! root {})
        (reset! (:failing? *run*) false)
        (when (pos? (rnd 5)) (on-host! #(stores/register! root "a" (get (:stores run) "a")))) ; or later, or only in forks
        (when (pos? (rnd 3)) (on-host! #(stores/register! root "b" (get (:stores run) "b"))))
        (expect! (sp/world-id root) (into {} (map (fn [sid] [sid #{}])) (keys (on-host! #(stores/versions root)))))
        (reset! (:failing? *run*) failing?)
        (dotimes [_ n]
          (when (empty? @(:violations *run*))
            (on-host! (actions (pick menu)))
            (check!)
            (dotimes [_ (rnd 5)] (step-queue!) (check!))))
        (reset! (:failing? *run*) false)
        (on-host! #(if (stores/holder root) (stores/close! root) (sp/release-world! root)))
        (drain!)
              ;; what failed is owed until it is asked for again
        (on-host! #(run! stores/retry! @(:holders run)))
        (drain!)
        (when (empty? @(:violations *run*))
          (doseq [k @(:holders *run*) :when (not (:deleted? @(:state k)))] (violation! :not-deleted (stores/status k)
                                                                                       (vec (for [w @(:worlds *run*) :when (not (sp/complete? w))]
                                                                                              (select-keys (diag/census w) [:runs :released? :resources :outstanding :complete? :rows-by-kind])))))
          ;; a world tries a write that throws once; only a fork tries it again
          (when (some #(> % (count @(:worlds *run*))) (vals @(:calls *run*))) (violation! :error-retried))
          (when-not (every? #(= 1 %) (vals (frequencies @(:actions *run*)))) (violation! :action-repeated))
          (doseq [[id s] (:stores *run*) :when (seq (fake/private-branches s))] (violation! :branches-left id (count (fake/private-branches s)))))
        {:violations @(:violations *run*) :counts @(:counts *run*)}))))

(defn- on-the-queue
  "Calls `(f)` with the threads of the layer replaced by the queue of the program that
   the caller, or the holder, belongs to."
  [f]
  (let [child-of! @#'stores/child-of! anchor-done! @#'stores/anchor-done! commit-registration! @#'stores/commit-registration!]
    (with-redefs-fn {#'stores/run-on! (fn [_ f] (let [run *run*] (enqueue! #(binding [*run* run] (f)))))
                     #'stores/child-of! (fn [parent actions] (doto (with-meta (child-of! parent actions) {:run *run*}) watch-holder!))
                     ;; what the world has to see is noted in the item that registers: a task can read it next
                     #'stores/commit-registration! (fn [w k sid store entry]
                                                     (let [run *run*]
                                                       (sp/host-call! w #(let [outcome (commit-registration! w k sid store entry)]
                                                                           (when (= ::stores/done outcome)
                                                                             (swap! (:expected run) assoc-in [(sp/world-id w) sid] (fake/content store (:version entry))))
                                                                           outcome))))
                     ;; a world's completion is told on a thread of the engine
                     #'stores/anchor-done! (fn [k] (binding [*run* (:run (meta k))] (anchor-done! k)))}
      f)))

(defn closing "Calls `(f)`, and closes what has been opened in this session meanwhile." [f]
  (let [holders #(:children @(:state @#'stores/session-holder)) before (keys (holders))]
    (try (f)
         (finally (let [ks (vals (apply dissoc (holders) before))]
                    (run! stores/close! ks)
                    (is (every? #(= :deleted (:status (stores/await-closed % 20000))) ks) "everything is closed in the end"))))))

(defn run-program "The program of `seed` with `n` actions." [seed n] (on-the-queue #(run-program* seed n)))

(defn run-programs
  "The first violation of the programs `seeds`, or nil, and how often each thing
   happened. Some programs run at the same time, each with its own queue."
  [seeds n]
  (on-the-queue
   (fn []
     (let [todo (atom (seq seeds)) found (atom nil) counts (atom {})
           worker #(loop []
                     (when-let [[seed] (first (swap-vals! todo next))]
                       (let [r (try (run-program* seed n) (catch Throwable t {:violations [[:threw t]]}))]
                         (swap! counts (partial merge-with +) (:counts r))
                         (when (seq (:violations r))
                           (reset! todo nil)
                           (compare-and-set! found nil {:seed seed :violation (first (:violations r))})))
                       (recur)))]
       (run! deref (doall (repeatedly 6 #(future (worker)))))
       (assoc @found :counts @counts)))))
