(ns spindel.host.model
  "An executable model of spindel's host boundary (engine-spec §5.0 H1–H4):
   threads, per-world gates, MPSC ingress, the drainer claim, executors with
   bounded workers, the finish reservation word, the after-gate lanes, T21,
   completion (mark, terminal publication, announcement), owner
   acknowledgements, and user callbacks that may block.

   One instruction is one atomic step: a lock operation, a CAS or read of a
   shared word, a queue operation, an atom swap, or a block of work under a
   gate that touches nothing another thread reads without that gate.
   Threads interleave at instruction boundaries; `step` is deterministic
   given the thread, so the only nondeterminism is the scheduler's choice.

   A state is a persistent map; scenarios are data (see `scenario`).")

;; ---------------------------------------------------------------------------
;; Scenario (static) data, bound per exploration

(def ^:dynamic *defs*
  "{:items {iid {:kind k ...}} :subs {sid {:kind :engine|:public :script [...]}}
    :budget n}"
  nil)

(defn- idef [iid]
  (cond (and (vector? iid) (= :release-of (first iid))) {:kind :release}
        (and (vector? iid) (= :ack-of (first iid))) {:kind :owner-ack}
        :else (or (get-in *defs* [:items iid]) (throw (ex-info "unknown item" {:iid iid})))))
(defn- sdef [sid] (or (get-in *defs* [:subs sid]) (throw (ex-info "unknown sub" {:sid sid}))))
(defn- budget [] (:budget *defs* 2))
(defn- bug?
  "Reintroduced historical bugs, for validating the explorer:
   :single-lane (r6), :fast-on-mark (r10), :split-announce (r12),
   :ack-first (#444 as merged: owner acknowledged before the announcement)."
  [k] (contains? (:bugs *defs*) k))

;; ---------------------------------------------------------------------------
;; State helpers

(defn world [s w] (get-in s [:worlds w]))
(defn- uw [s w f & args] (apply update-in s [:worlds w] f args))
(defn- aw [s w k v] (assoc-in s [:worlds w k] v))

(defn- push-k
  "Prepends `instrs` (in order) to thread `t`'s continuation."
  [s t instrs]
  (update-in s [:threads t :k] (fn [k] (into k (reverse (remove nil? instrs))))))

(defn- drop-op
  "Abandons the current host operation: drops the continuation up to and
   including its :end-op."
  [s t]
  (update-in s [:threads t :k]
             (fn [k] (let [more (drop-while #(not= :end-op (first %)) k)]
                       (apply list (rest more))))))

(defn- gates [s t] (get-in s [:threads t :gates] []))
(defn- holds? [s t w] (some #{w} (gates s t)))

(defn- item [s iid] (get-in s [:items iid]))
(defn- set-item [s iid k v] (assoc-in s [:items iid k] v))

(defn- word [s w] (:word (world s w)))
(defn- uword [s w f & args] (apply update-in s [:worlds w :word] f args))
(defn- retry-due? [{:keys [count want]}] (and (zero? count) want))

(defn- announced? [s w] (= :announced (:subs (world s w))))

(defn- work-pending?
  "handoff!'s racy read: queued ingress or internal work (an unborn
   instance's work waits; not modelled)."
  [s w]
  (let [x (world s w)]
    (or (seq (:ingress x)) (pos? (:runs x)))))

(defn- violation [s v] (update s :violations (fnil conj []) v))

;; ---------------------------------------------------------------------------
;; Instructions

(defmulti exec
  "Executes instruction `ins` (already popped) for thread `t` in state `s`.
   Returns the next state."
  (fn [_s _t ins] (first ins)))

(defmethod exec :end-op [s _ _] s)

;; --- waiting (user code or a blocking host call) -------------------------

(defn holds-cond? [s [kind a]]
  (case kind
    :announced (announced? s a)
    :delivered (pos? (get-in s [:delivered a] 0))
    :reply (pos? (get-in s [:items a :n] 0))
    :decided (#{:ran :refused} (:st (item s a)))
    :finished (:finished (world s a))
    :flag (contains? (:flags s) a)))

(defmethod exec :set-flag [s _ [_ f]] (update s :flags (fnil conj #{}) f))

(defmethod exec :assert-announced
  ;; a user check after learning of some completion
  [s _ [_ w]]
  (if (announced? s w) s (violation s [:not-announced w])))

(defmethod exec :wait [s _ _] s)   ; enabled only when its condition holds

;; --- host operations: admission -------------------------------------------

(defmethod exec :submit
  ;; [:submit w iid admit? inline?] ingress-body for a thread that does not
  ;; hold w's gate (a held gate runs the item directly: [:run-item ...])
  [s t [_ w iid admit? inline?]]
  (let [s (set-item s iid :st :new)]
    (if (holds? s t w)
      (push-k s t [[:run-item w iid]])
      (push-k s t (if admit?
                    [[:reserve w iid] [:admit w iid] [:entry w iid true inline?]]
                    [[:entry w iid false inline?]])))))

(defmethod exec :reserve
  ;; submit-enter!: CAS-increment unless released or closed
  [s t [_ w iid]]
  (let [{:keys [rel closed]} (word s w)]
    (if (or rel closed)
      (-> s (set-item iid :st :refused) (drop-op t))
      (uword s w update :count inc))))

(defmethod exec :admit
  ;; admit-world!: a plain read of W-RELEASED after the reservation
  [s t [_ w iid]]
  (if (:released (world s w))
    (-> s (set-item iid :st :refused) (drop-op t) (push-k t [[:unreserve w]]))
    (set-item s iid :adm true)))

(defmethod exec :unreserve
  ;; submit-leave!: the last one out with a deferred finish pokes the world
  [s t [_ w]]
  (let [s (uword s w update :count dec)]
    (if (retry-due? (word s w))
      (push-k s t [[:poke w]])
      s)))

(defmethod exec :leave-res
  ;; the fast path's submit-leave! once the gate is held: a due retry stays
  ;; in the word for the gate exit's handoff / the turn's end
  [s _ [_ w]]
  (uword s w update :count dec))

(defmethod exec :poke
  [s t [_ w]]
  (cond (holds? s t w) s
        (seq (gates s t)) (uw s (peek (gates s t)) update :after conj [:engine [[:handoff w]]])
        :else (push-k s t [[:handoff w]])))

(defmethod exec :entry
  ;; [:entry w iid reserved? inline?]
  [s t [_ w iid r? inline?]]
  (let [inline? (and inline? (:inline (world s w)))]
    (if (and inline? (nil? (:gate (world s w))))
      (-> s (aw w :gate t) (update-in [:threads t :gates] (fnil conj []) w)
          (push-k t [(when r? [:leave-res w]) [:fast w iid]]))
      (push-k s t (if inline?
                    [[:enqueue w iid] (when r? [:unreserve w]) [:process w]]
                    [[:enqueue w iid] (when r? [:unreserve w]) [:handoff w]])))))

(defmethod exec :enqueue
  ;; an admitted item must never reach a finished world (its token and
  ;; lineage are gone); internal items (registrations, completions) are
  ;; still drained there
  [s _ [_ w iid]]
  (let [s (-> s (uw w update :ingress conj iid) (set-item iid :st :queued))]
    (if (and (:finished (world s w)) (:adm (item s iid)))
      (violation s [:admitted-after-finish w iid])
      s)))

(defmethod exec :fast
  ;; ingress-held: the item runs now when nothing is queued
  [s t [_ w iid]]
  (if (empty? (:ingress (world s w)))
    (push-k s t [[:run-item w iid] [:turn w (budget)] [:gate-exit w]])
    (push-k s t [[:enqueue w iid] [:turn w (budget)] [:gate-exit w]])))

(defmethod exec :process
  ;; process!: try the gate; the loser returns at once
  [s t [_ w]]
  (if (nil? (:gate (world s w)))
    (-> s (aw w :gate t) (update-in [:threads t :gates] (fnil conj []) w)
        (push-k t [[:turn w (budget)] [:gate-exit w]]))
    s))

;; --- the turn under the gate -----------------------------------------------

(defmethod exec :turn
  [s t [_ w n]]
  (let [x (world s w)]
    (cond
      (and (pos? n) (seq (:ingress x)))
      (let [iid (first (:ingress x))]
        (-> s (uw w update :ingress (comp vec rest))
            (push-k t [[:run-item w iid] [:turn w (dec n)]])))
      (and (pos? n) (pos? (:runs x)))
      ;; one unit of internal work; a run retires after its unit
      (-> s (uw w update :runs dec) (push-k t [[:maybe-complete w] [:turn w (dec n)]]))
      :else (push-k s t [[:consume w] [:try-finish w]]))))

(defmethod exec :consume
  ;; maybe-finish-token!'s submit-consume!
  [s _ [_ w]]
  (if (retry-due? (word s w)) (uword s w assoc :want false) s))

(defmethod exec :try-finish
  [s t [_ w]]
  (let [x (world s w)]
    (if (and (not (:finished x)) (:released x) (zero? (:runs x)) (not (work-pending? s w)))
      (push-k s t [[:submit-close w]])
      s)))

(defmethod exec :submit-close
  [s t [_ w]]
  (if (zero? (:count (word s w)))
    (-> s (uword w assoc :closed true) (push-k t [[:recheck-finish w]]))
    (uword s w assoc :want true)))

(defmethod exec :recheck-finish
  [s _ [_ w]]
  (if (work-pending? s w)
    (uword s w assoc :closed false)
    (aw s w :finished true)))

(defmethod exec :gate-exit
  ;; process-held!/ingress-held's finally: take the after list, unlock, hand
  ;; off, run the after-gate lanes, hand off again
  [s t [_ w]]
  (let [cs (:after (world s w))]
    (-> s (aw w :after []) (aw w :gate nil)
        (update-in [:threads t :gates] pop)
        (push-k t [[:handoff w] (when (seq cs) [:run-after cs]) [:handoff w]]))))

(defmethod exec :handoff
  ;; handoff!: a read of the pending work, then (another access) the claim
  [s t [_ w]]
  (let [x (world s w)]
    (if (or (work-pending? s w) (retry-due? (:word x)))
      (push-k s t [[:claim w]])
      s)))

(defmethod exec :claim
  [s t [_ w]]
  (let [x (world s w)]
    (if (:sched x)
      s
      (-> s (aw w :sched true) (push-k t [[:execute (:exec x) [[:drain w]]]])))))

(defmethod exec :drain
  [s t [_ w]]
  (-> s (aw w :sched false) (push-k t [[:process w]])))

(defmethod exec :run-after
  ;; run-after!: under an enclosing gate everything moves to that gate's
  ;; list; else the engine lane, then the actions
  [s t [_ cs]]
  (if (seq (gates s t))
    (uw s (peek (gates s t)) update :after into cs)
    (if (bug? :single-lane)
      (push-k s t (mapcat second cs))
      (let [lane (fn [l] (mapcat second (filter #(= l (first %)) cs)))]
        (push-k s t (concat (lane :engine) (lane :action)))))))

;; --- executors -------------------------------------------------------------

(defn- workers-of [s e]
  (filter #(and (vector? %) (= :worker (first %)) (= e (second %))) (keys (:threads s))))

(defmethod exec :execute
  ;; a free worker starts the runnable; else it waits in the queue. Worker
  ;; threads are [:worker e n]; the number only tells them apart
  [s _ [_ e runnable]]
  (let [ws (workers-of s e)
        cap (get-in s [:execs e :workers])]
    (if (or (= cap :inf) (< (count ws) cap))
      (let [n (first (remove (set (map #(nth % 2) ws)) (range)))]
        (assoc-in s [:threads [:worker e n]] {:k (apply list (concat runnable [[:worker-done e]])) :gates []}))
      (update-in s [:execs e :queue] conj runnable))))

(defmethod exec :worker-done
  ;; the worker takes the next queued runnable or retires
  [s t [_ e]]
  (if-let [r (first (get-in s [:execs e :queue]))]
    (-> s (update-in [:execs e :queue] (comp vec rest))
        (push-k t (concat r [[:worker-done e]])))
    s))

;; --- items -----------------------------------------------------------------

(defn- mark-ran [s iid]
  (let [n (inc (get-in s [:items iid :n] 0))]
    (cond-> (-> s (set-item iid :n n) (set-item iid :st :ran))
      (> n 1) (violation [:double-run iid]))))

(defmethod exec :run-item
  [s t [_ w iid]]
  (if (and (= :two (:kind (idef iid))) (> (count (gates s t)) 1) (not (bug? :no-requeue)))
    ;; two-world-call!: reached in a nested entry (a turn of lo inside
    ;; another gate) it does not run: reserved (submit-hold!), it is queued
    ;; on lo again after the outermost gate (engine lane)
    (-> s (uword w update :count inc)
        (uw (first (gates s t)) update :after conj
            [:engine [[:enqueue-internal w iid] [:unreserve w] [:handoff w]]]))
    (exec s t [:run-item* w iid])))

(defmethod exec :run-item*
  [s t [_ w iid]]
  (let [s (mark-ran s iid)
        s (if (and (:finished (world s w)) (:adm (item s iid))) (violation s [:ran-after-finish w iid]) s)]
    (exec s t [:effect w (idef iid)])))

(defmethod exec :effect
  ;; an item's effect under w's gate
  [s t [_ w {:keys [kind] :as d}]]
  (case kind
      ;; a two-world item at top level: takes the second gate (blocking, in
      ;; the total gate order), runs its part there, leaves it; the second
      ;; gate's after-gate work passes to this gate
      :two (push-k s t [[:lock (:hi d)] [:effect (:hi d) (:part d)] [:unlock-nested (:hi d)]])
      ;; a host operation issued under this gate (a slice or callback):
      ;; ingress-body's held path on another world
      :host-op (push-k s t [[:submit (:w d) (:item d) true true] [:end-op]])
      ;; several effects in one item, in order (each its own step)
      :seq (push-k s t (for [p (:parts d)] [:effect w p]))
      :nop s
      ;; T21: the flag, then (another access) the word's released bit
      :release (if (:released (world s w)) s (push-k s t [[:t21-flag w] [:t21-word w]]))
      ;; on-complete / await-complete registration under the gate
      :reg-complete
      (let [sid (:sub d)
            subs (:subs (world s w))]
        (if (= subs :announced)
          (uw s w update :after conj [(if (= :engine (:kind (sdef sid))) :engine :action) [[:deliver sid]]])
          (aw s w :subs (conj subs sid))))
      ;; a child's acknowledgement to its owner (kid-done!'s owner item)
      :owner-ack (-> s (uw w update :kids dec) (push-k t [[:maybe-complete w]]))
      ;; an item with a reply (host-call!, value): the reply is the :ran status
      :reply s
      ;; a user callback queued for after the gate (an observer, a hook)
      :cb (uw s w update :after conj [:action (:script d)])
      ;; a host operation of another world from inside this item:
      ;; dispatch-after! (enqueue there, hand off after this gate)
      :send (let [{w2 :to i2 :item} d]
              (-> s (uw w2 update :ingress conj i2) (set-item i2 :st :queued)
                  (uw w update :after conj [:engine [[:handoff w2]]])))))

(defmethod exec :lock
  ;; enabled only when the gate is free (see enabled?)
  [s t [_ w]]
  (-> s (aw w :gate t) (update-in [:threads t :gates] conj w)))

(defmethod exec :unlock-nested
  [s t [_ w]]
  (let [cs (:after (world s w))
        outer (peek (pop (gates s t)))]
    (-> s (aw w :after []) (aw w :gate nil)
        (update-in [:threads t :gates] pop)
        (uw outer update :after into cs)
        (push-k t [[:handoff w]]))))

(defmethod exec :t21-flag [s _ [_ w]] (aw s w :released true))

(defmethod exec :t21-word
  [s t [_ w]]
  (let [owned (:owned (world s w))]
    (-> s (uword w assoc :rel true)
        ;; F2: a released owner closes its owned children (dispatch-after!)
        (uw w update :after into (for [c owned] [:engine [[:enqueue-internal c [:release-of c]] [:handoff c]]]))
        (push-k t [[:maybe-complete w]]))))

(defmethod exec :enqueue-internal
  ;; an internal item (no admission): enqueue only
  [s _ [_ w iid]]
  (-> s (uw w update :ingress conj iid) (set-item iid :st :queued)))

;; --- completion ------------------------------------------------------------

(defmethod exec :maybe-complete
  [s _ [_ w]]
  (let [x (world s w)]
    (if (and (:released x) (zero? (:runs x)) (zero? (:kids x)) (not (:complete x)))
      (-> s (aw w :complete true)
          (uw w update :after conj [:engine (if (bug? :ack-first)
                                              ;; #444 as merged: the owner acknowledged before the announcement
                                              [[:pub-outcome w] [:owner-ack w] [:announce w]]
                                              [[:pub-outcome w] [:announce w] [:owner-ack w]])])
          (uw w update :after conj [:action [[:notify w]]]))
      s)))

(defmethod exec :pub-outcome
  ;; close state: the report is out; take the close subscribers
  [s _ [_ w]]
  (let [subs (:close-subs (world s w))]
    (-> s (aw w :outcome true) (aw w :close-subs [])
        (aw w :pub-close subs))))

(defmethod exec :owner-ack
  [s t [_ w]]
  (if-let [o (:owner (world s w))]
    (-> s (aw w :acked true)
        (push-k t [[:enqueue-internal o [:ack-of w]] [:handoff o]]))
    (aw s w :acked true)))

(defn- announce-take [s t w set?]
  (let [subs (:subs (world s w))
        taken (if (= subs :announced) [] subs)
        s (aw s w :subs (if set? :announced []))
        eng (filter #(= :engine (:kind (sdef %))) taken)
        pub (remove #(= :engine (:kind (sdef %))) taken)]
    (-> s (uw w update :pub-taken into pub)
        (push-k t (for [sid eng] [:deliver sid])))))

(defmethod exec :announce
  ;; one atomic transition: pending list -> :announced, taking the list;
  ;; engine waits taken are delivered here
  [s t [_ w]]
  (let [s (if (:outcome (world s w)) s (violation s [:announced-before-published w]))
        ;; structured completion: an owner announces after its owned worlds
        s (if (every? #(announced? s %) (:owned (world s w))) s
              (violation s [:owner-announced-before-child w]))]
    (if (bug? :split-announce)
      (-> s (announce-take t w false) (push-k t [[:announce-set w]]))
      (announce-take s t w true))))

(defmethod exec :announce-set [s _ [_ w]] (aw s w :subs :announced))

(defmethod exec :notify
  ;; action lane: public close observers, then the completion callbacks
  [s t [_ w]]
  (let [x (world s w)]
    (push-k s t (concat (for [sid (:pub-close x)] [:deliver sid])
                        (for [sid (:pub-taken x)] [:deliver sid])))))

(defmethod exec :deliver
  [s t [_ sid]]
  (let [n (inc (get-in s [:delivered sid] 0))
        s (assoc-in s [:delivered sid] n)
        s (if (> n 1) (violation s [:double-delivery sid]) s)]
    (push-k s t (:script (sdef sid)))))

;; ---------------------------------------------------------------------------
;; Host operations (program ops), expanded into instructions

(defmethod exec :host
  ;; host!/host-call! with inline turns: [:host w iid]
  [s t [_ w iid]]
  (push-k s t [[:submit w iid true true] [:end-op]]))

(defmethod exec :two-call
  ;; two-world-call! from a host thread: an admitted item of lo, then the
  ;; reply wait (inline turns as :value)
  [s t [_ w iid]]
  (push-k s t [[:submit w iid true (not (false? (:blocking-inline *defs*)))] [:wait [:reply iid]] [:end-op]]))

(defmethod exec :value
  ;; a blocking host call (value, host-call!): submit, wait for the reply.
  ;; It combines inline like host! (default; the callback contract makes a
  ;; callback that waits for its runner's progress a user error);
  ;; :blocking-inline false registers without inline turns, like
  ;; await-complete (rejected 2026-12-06: ~50x per call, executor-driving
  ;; callers hang, and host! has the same hazard)
  [s t [_ w iid]]
  (push-k s t [[:submit w iid true (not (false? (:blocking-inline *defs*)))] [:wait [:reply iid]] [:end-op]]))

(defmethod exec :release-world
  [s t [_ w iid]]
  (push-k s t [[:submit w iid false true] [:end-op]]))

(defmethod exec :on-complete
  ;; registration through dispatch-after! (no admission)
  [s t [_ w iid]]
  (push-k s t [[:submit w iid false true] [:end-op]]))

(defmethod exec :await-complete
  ;; fast path on the announcement; else register without inline turns and
  ;; wait for the engine-lane delivery
  [s t [_ w iid sid]]
  (if (if (bug? :fast-on-mark) (:complete (world s w)) (announced? s w))
    (push-k s t [[:assert-published w]])
    (push-k s t [[:submit w iid false false] [:wait [:delivered sid]] [:assert-published w] [:end-op]])))

(defmethod exec :assert-published
  ;; whoever learns of the completion finds the report out and the owner acked
  [s _ [_ w]]
  (if (:outcome (world s w)) s
      (violation s [:completion-seen-before-published w])))

(defmethod exec :observe-close
  ;; [:observe-close w sid]: with the close lock: the report out -> at once
  ;; on this thread, else a subscriber
  [s t [_ w sid]]
  (if (:outcome (world s w))
    (push-k s t [[:deliver sid]])
    (uw s w update :close-subs conj sid)))

;; ---------------------------------------------------------------------------
;; Successors

(defn enabled? [s t]
  (let [k (get-in s [:threads t :k])]
    (when-let [ins (first k)]
      (case (first ins)
        :wait (holds-cond? s (second ins))
        :lock (nil? (:gate (world s (second ins))))
        true))))

(def local-ops
  "Instructions that access nothing another thread reads or writes without
   this thread's gate (expansions, bookkeeping under the held gate): fused
   with the step before them, so they are no interleaving points (a
   partial-order reduction; each still runs exactly as written)."
  #{:end-op :host :value :release-world :on-complete :submit :run-after
    :maybe-complete :owner-ack :notify :leave-res :poke})

(defn- step1 [s t]
  (let [k (get-in s [:threads t :k])
        ins (first k)
        s (exec (assoc-in s [:threads t :k] (rest k)) t ins)]
    (update-in s [:threads t :k] #(apply list %))))

(defn step
  "Thread `t` executes its next instruction, then any local ones after it.
   Finished threads are removed."
  [s t]
  (loop [s (step1 s t)]
    (let [k (get-in s [:threads t :k])]
      (cond (empty? k) (update s :threads dissoc t)
            (and (or (local-ops (first (first k)))
                     ;; a virtual-thread executor has no queue to race on
                     (and (= :worker-done (first (first k)))
                          (= :inf (get-in s [:execs (second (first k)) :workers]))))
                 (not (:violations s)))
            (recur (step1 s t))
            :else s))))

(defn canonical
  "Workers of one executor are interchangeable: renumbers them in the order
   of their continuations (symmetry reduction) and remaps gate holders."
  [s]
  (let [ws (filter #(and (vector? %) (= :worker (first %))) (keys (:threads s)))]
    (if (empty? ws)
      s
      (let [ren (into {} (mapcat (fn [[e ts]]
                                   (map-indexed (fn [i t] [t [:worker e i]])
                                                (sort-by (fn [t] [(hash (get-in s [:threads t :k])) (nth t 2)]) ts)))
                                 (group-by second ws)))]
        (if (every? (fn [[a b]] (= a b)) ren)
          s
          (-> s
              (update :threads (fn [th] (into {} (for [[t v] th] [(ren t t) v]))))
              (update :worlds (fn [xs] (into (sorted-map) (for [[w x] xs] [w (update x :gate #(ren % %))]))))))))))

(defn successors [s]
  (for [t (sort-by str (keys (:threads s))) :when (enabled? s t)]
    [[t (first (get-in s [:threads t :k]))] (canonical (step s t))]))
