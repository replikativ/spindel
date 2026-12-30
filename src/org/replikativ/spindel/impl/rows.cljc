(ns ^:no-doc org.replikativ.spindel.impl.rows
  "Row layouts (docs/engine-spec.md §2, §10.1).

   Rows are object arrays with named field indices. Every row starts with
   TYPE and ID. Debtor rows (computations, sources, tasks) share the fields
   WORLD..AT so edge code is kind-independent."
  (:require [org.replikativ.spindel.impl.host :as hs]))

#?(:clj
   (do
     (defn ^:no-doc cljs? [env] (some? (:ns env)))
     (defmacro ^:no-doc g [row i]
       (let [s (with-meta (gensym "row") {:tag 'objects})]
         `(let [~s ~row] (aget ~s ~i))))
     ;; -Dspindel.check-writes=true (tests): every row write first checks
     ;; that the processed world owns the row (fork isolation, §8.1). Read at
     ;; macro expansion, so production code has no check.
     (def ^:private check-writes? (Boolean/getBoolean "spindel.check-writes"))
     (defmacro ^:no-doc s! [row i v]
       (let [s (with-meta (gensym "row") {:tag 'objects})
             chk (when (and check-writes? (not (cljs? &env)))
                   `(check-owned! ~s ~i))]
         (if (cljs? &env)
           `(let [~s ~row] (aset ~s ~i ~v))
           #?(:jolt `(let [~s ~row] ~chk (aset ~s ~i ~v))
              :clj `(let [~s ~row] ~chk (clojure.lang.RT/aset ~s (int ~i) (clojure.lang.RT/box ~v)))))))
     ;; JVM: a Long field is unboxed inline (checkcast + longValue) instead
     ;; of a call to RT.longCast, which tiered C1 code does not inline; any
     ;; other value takes the `long` cast as before (same value or throw).
     (defmacro ^:no-doc gl [row i]
       (if (cljs? &env)
         `(long (g ~row ~i))
         (let [x (gensym "x")]
           `(let [~x (g ~row ~i)]
              (if (instance? Long ~x)
                (.longValue ~(with-meta x {:tag 'java.lang.Long}))
                (long ~x))))))
     (defmacro ^:no-doc gm
       "A row's container (list, map, deque, array) fetched to be mutated: in
        test builds (check-writes) the processed world must own the row."
       [row i]
       (if (and check-writes? (not (cljs? &env)))
         (let [s (with-meta (gensym "row") {:tag 'objects})]
           `(let [~s ~row] (check-owned! ~s ~i) (aget ~s ~i)))
         `(g ~row ~i)))
     (defn- al [] (with-meta (gensym "l") {:tag 'java.util.ArrayList}))
     ;; Only JVM primitive overloads need explicit boxing for Object slots.
     (defn- boxed [v] #?(:jolt v :clj `(clojure.lang.RT/box ~v)))
     (defmacro ^:no-doc alist [] (if (cljs? &env) `(cljs.core/array) `(java.util.ArrayList. 4)))
     (defmacro ^:no-doc acount [l] (if (cljs? &env) `(.-length ~l) (let [x (al)] `(let [~x ~l] (.size ~x)))))
     (defmacro ^:no-doc anth [l i] (if (cljs? &env) `(aget ~l ~i) (let [x (al)] `(let [~x ~l] (.get ~x (int ~i))))))
     (defmacro ^:no-doc aadd! [l v] (if (cljs? &env) `(.push ~l ~v) (let [x (al)] `(let [~x ~l] (.add ~x ~(boxed v))))))
     (defmacro ^:no-doc apop! [l] (if (cljs? &env) `(.pop ~l)
                                      (let [x (al)] `(let [~x ~l] (.remove ~x (int (dec (.size ~x))))))))
     (defmacro ^:no-doc aput! [l i v] (if (cljs? &env) `(aset ~l ~i ~v)
                                          (let [x (al)] `(let [~x ~l] (.set ~x (int ~i) ~(boxed v))))))
     (defmacro ^:no-doc aclear! [l] (if (cljs? &env) `(set! (.-length ~l) 0)
                                        (let [x (al)] `(let [~x ~l] (.clear ~x)))))
     (defmacro ^:no-doc acopy [l] (if (cljs? &env) `(.slice ~l)
                                      (let [x (al)] `(let [~x ~l] (java.util.ArrayList. ~x)))))))

;; M5 owner epochs: every row has one extra last slot holding the epoch of the
;; world incarnation that owns it.
;; MVCC forks (the fork-memory design): an epoch names its world and an
;; ordinal that advances at each fork the world makes. The world that owns a
;; row (its epoch stamps it) changes it in place; before its first change after
;; a fork it saves the row's state as a version on the row, for the forks that
;; may still read it (`[k m image]`: the state seen by forks with ordinal k..m).
;; `family` is the world's family object: IDs are unique only within a family,
;; so the owner test (`world` against a world's ID) is sound only after the
;; family matches (core `resolve-row`, `peek-row`).
(deftype ^:no-doc Epoch [world ^long ordinal family])
#?(:clj (doseq [v [#'->Epoch]] (alter-meta! v assoc :no-doc true)))
(defn ^:no-doc epoch [world ordinal family] (Epoch. world ordinal family))
(defn ^:no-doc epoch-family
  #?(:clj {:inline (fn [e] (let [t (with-meta (gensym "e") {:tag 'org.replikativ.spindel.impl.rows.Epoch})]
                             `(let [~t ~e] (.-family ~t))))})
  [^Epoch e] (.-family e))
(defn ^:no-doc epoch-world
  #?(:clj {:inline (fn [e] (let [t (with-meta (gensym "e") {:tag 'org.replikativ.spindel.impl.rows.Epoch})]
                             `(let [~t ~e] (.-world ~t))))})
  [^Epoch e] (.-world e))
(defn ^:no-doc epoch-ordinal ^long [^Epoch e] (.-ordinal e))

;; A fork's claim on its owner's versions at ordinal `ordinal`: held strongly
;; by the lineage of the fork and its descendants; the owner lists its cell
;; `[ordinal state rows owner]` (state :live, :shared or :dead). It ends when
;; collected, or earlier when its fork has finished and nothing was derived
;; from it (`shared` is sticky).
(deftype ^:no-doc Token [^long ordinal cell])
#?(:clj (doseq [v [#'->Token]] (alter-meta! v assoc :no-doc true)))
(defn ^:no-doc token [o cell] (Token. o cell))
(defn ^:no-doc token-cell [^Token t] (.-cell t))
(defn ^:no-doc token-dead?
  "Ended: :dead (its owner's prune is queued) or :pruned."
  [^Token t]
  (let [st (aget ^objects (.-cell t) 1)] (or (= :dead st) (= :pruned st))))
(defn ^:no-doc token-share! [^Token t]
  (let [^objects c (.-cell t)] (when (= :live (aget c 1)) (aset c 1 :shared))) nil)
(defn ^:no-doc token-finish!
  "Ends the token unless it was shared (called by its own world, serially
   with token-share!). True when it ended now."
  [^Token t]
  (let [^objects c (.-cell t)]
    (when (= :live (aget c 1)) (aset c 1 :dead) true)))

#?(:clj
   (defmacro ^:no-doc locking-row
     "The per-row monitor of the version protocol (a no-op on CLJS)."
     [r & body]
     (if (cljs? &env) `(do ~@body) `(locking ~r ~@body))))

(defn ^:no-doc new-row
  "A row of `size` fields plus three trailing slots: the ID of the world that
   created it (a fork's copy holds its origin row there instead; handle
   lineage, §8.1), its saved versions, and its owner epoch (always the last
   slot)."
  ^objects [epoch creator ^long size]
  (let [a (object-array (+ 3 size))]
    (aset a size creator)
    (aset a (+ 2 size) epoch)
    a))

#?(:clj (def ^:private ^Class objects-class (class (object-array 0))))

(defn- row? [x]
  #?(:clj (instance? objects-class x) :cljs (array? x)))

(defn ^:no-doc origin
  "The creator's own row for row `a`: `a` itself when the creating world
   made it, else (a fork's copy, or an image of one) the row it was copied
   from in its creator. Held, never read: every world that inherited the row
   resolves its own image from it (§8.1, F1)."
  ^objects [^objects a]
  (let [c (aget a (- (alength a) 3))]
    (if (row? c) c a)))

(defn ^:no-doc set-origin!
  "Fork copy `c` of row `r` (the reference it was resolved from) keeps the
   creator's own row: its creator slot points there."
  [^objects c ^objects r]
  (aset c (- (alength c) 3) (origin r)))

(defn ^:no-doc creator
  "The ID of the world that created row `a` (nil for a world row)."
  [^objects a]
  (let [c (aget a (- (alength a) 3))]
    (if (row? c) (aget ^objects c (- (alength ^objects c) 3)) c)))

(defn ^:no-doc stamp
  "The owner epoch of row `a`."
  #?(:clj {:inline (fn [a] (let [x (with-meta (gensym "a") {:tag 'objects})]
                             `(let [~x ~a] (aget ~x (dec (alength ~x))))))})
  [^objects a]
  (aget a (dec (alength a))))

(defn ^:no-doc versions
  #?(:clj {:inline (fn [a] (let [x (with-meta (gensym "a") {:tag 'objects})]
                             `(let [~x ~a] (aget ~x (- (alength ~x) 2)))))})
  [^objects a] (aget a (- (alength a) 2)))
(defn ^:no-doc set-versions!
  #?(:clj {:inline (fn [a v] (let [x (with-meta (gensym "a") {:tag 'objects})]
                               `(let [~x ~a v# ~v] (aset ~x (- (alength ~x) 2) v#))))})
  [^objects a v] (aset a (- (alength a) 2) v))

(def ^:no-doc processed-epoch
  "Set by core: the owner epoch of the world this thread processes, or nil."
  (volatile! (fn [] nil)))

(defn ^:no-doc check-owned!
  "Test builds (check-writes): a write to field `i` of row `r` must be by the
   world that owns it. World rows, rows written outside any world and rows
   without an owner slot are not checked."
  [^objects r i]
  (when (and (> (alength r) 2) (not= 0 (aget r 0)))   ; T-WORLD rows have no owner
    (when-let [e (@processed-epoch)]
      (let [own (aget r (dec (alength r)))]
        (when (and (some? own) (not (identical? e own)))
          (throw (hs/engine-made! (ex-info "write to a row the processed world does not own"
                                           {:type :org.replikativ.spindel.core/invalid :reason :invariant
                                            :row-type (aget r 0) :row (aget r 1) :field i})
                                  :invalid)))))))

;; Row types
(def ^:no-doc ^:const T-WORLD 0)
(def ^:no-doc ^:const T-SCOPE 1)
(def ^:no-doc ^:const T-COMP 2)
(def ^:no-doc ^:const T-TASK 3)
(def ^:no-doc ^:const T-RUN 4)
(def ^:no-doc ^:const T-SOURCE 5)
(def ^:no-doc ^:const T-EDGE 6)
(def ^:no-doc ^:const T-ACT 7)
(def ^:no-doc ^:const T-RES 8)
(def ^:no-doc ^:const T-ROUTER 9)     ; a `pub` router (§4.3): its worker, streams, pending replies and terminal link

(def ^:no-doc ^:const TYPE 0)
(def ^:no-doc ^:const ID 1)

;; World
(def ^:no-doc ^:const W-LOCK 2)
(def ^:no-doc ^:const W-NEXT 3)       ; long[1]: family id counter (ids >= 1, 0 = none)
(def ^:no-doc ^:const W-ROOT 4)       ; root scope
(def ^:no-doc ^:const W-READY 5)      ; computations to consider for dispatch
(def ^:no-doc ^:const W-RESUME 6)     ; filled activations to resume
(def ^:no-doc ^:const W-DRAINING 7)
(def ^:no-doc ^:const W-RQ 8)         ; rows whose retention count reached 0 (Rule R work)
(def ^:no-doc ^:const W-PINS 9)       ; row id -> [row pin-count]
(def ^:no-doc ^:const W-REG 10)       ; verify mode: id -> row
(def ^:no-doc ^:const W-LOG 11)       ; verify mode: commit log
(def ^:no-doc ^:const W-CALLBACKS 12) ; host callbacks to run after the drain
(def ^:no-doc ^:const W-INTERN 13)    ; verify mode: opaque value -> nat
(def ^:no-doc ^:const W-HOOK 14)      ; verify mode: (fn [w item]) after every commit
(def ^:no-doc ^:const W-START 15)     ; task runs whose first slice is pending
(def ^:no-doc ^:const W-CLEANUP 16)   ; [run ek]: cleanup slices of cancelled runs with finalizers
(def ^:no-doc ^:const W-INGRESS 17)   ; H1: MPSC queue of host items (fns)
(def ^:no-doc ^:const W-SCHEDULED 18) ; H2: atomic reference, the scheduled drainer (an atomic reference to the world until claimed) or nil
(def ^:no-doc ^:const W-EXEC 19)      ; the world's executor (drainer, offload)
(def ^:no-doc ^:const W-INLINE 20)    ; H2: host threads may process items inline
(def ^:no-doc ^:const W-BUDGET 21)    ; H2: items + slices per inline turn
(def ^:no-doc ^:const W-ROOTS 22)     ; observe edges and host waits (roots, §3.1) for T21
(def ^:no-doc ^:const W-RELEASED 23)
(def ^:no-doc ^:const W-EPOCH 24)     ; M5: this world's owner epoch (identity object)
(def ^:no-doc ^:const W-FWD 25)       ; M5: row ID -> this world's copy (stage 1b)
(def ^:no-doc ^:const W-ARMED 26)     ; armed resources: ordered set by ID (dormant in a fork, §8.1)
(def ^:no-doc ^:const W-DORMANT 27)   ; a fork's inherited armed resources, activated at its first turn
(def ^:no-doc ^:const W-SP-HANDLERS 28) ; savepoint handlers {site handler} (§8.2)
(def ^:no-doc ^:const W-MBASE 29)       ; a mergeable fork's basis: inherited source id -> its row at the fork (L12)
(def ^:no-doc ^:const W-MPARENT 30)     ; the world this fork merges into (its ID)
(def ^:no-doc ^:const W-PENDING-ACT 31) ; an instantiated fork's pending activation (S3)
(def ^:no-doc ^:const W-OWNED 32)       ; fork ownership: owner scope id -> [holders prune-threshold] (F2, E1)
(def ^:no-doc ^:const W-HOLDER 33)      ; this fork's holder in its owner's table (E1)
(def ^:no-doc ^:const W-UNBORN 34)      ; an instance before activate! (E4)
(def ^:no-doc ^:const W-AFTER 35)       ; child worlds to schedule after the gate is released (E3)
(def ^:no-doc ^:const W-PUB-WORLD 36)   ; designated owner until its kid token is installed (instance or other-owner fork)
(def ^:no-doc ^:const W-STATE 37)       ; app world state: one persistent map, forked by value (M6 R1)
(def ^:no-doc ^:const W-ATOMS 38)       ; fork-safe atoms: atom id -> [weak wrapper, value], forked by value (M6 R6)
(def ^:no-doc ^:const W-WATCHES 39)     ; detached weak watch index, never inherited
(def ^:no-doc ^:const W-FAMILY 40)      ; identity shared by a world and all its forks (handle lineage)
(def ^:no-doc ^:const W-SWEEP-GEN 41)  ; last completed family atom sweep
(def ^:no-doc ^:const W-SWEEP-PENDING 42) ; independent coalesced maintenance flag
(def ^:no-doc ^:const W-META-CLOSED 43) ; terminal metadata cleanup completed
(def ^:no-doc ^:const W-LINEAGE 44)    ; ([ancestor-id cut ordinal token map world-key] ...) nearest first: rows of an ancestor
                              ; below cut are inherited; that ancestor's rows are read at its `ordinal`
                              ; (`token` keeps those versions); `map` is its copy map at the fork
(def ^:no-doc ^:const W-TOKENS 45)     ; MVCC: the cells of this world's forks' tokens, by ascending ordinal
;; C1 world completion (c1-cancellation-joins-design.md W1-W2, R1-R2)
(def ^:no-doc ^:const W-RUNS 46)       ; unretired runs (every task and computation run, cleanup included)
(def ^:no-doc ^:const W-KIDS 47)       ; child-world obligations: host/kids counter, never inherited
(def ^:no-doc ^:const W-KID-TOKEN 48)  ; host/kid-cell: the owner's token [owner-weak done-flag] and a completed flag
(def ^:no-doc ^:const W-COMPLETE 49)   ; released, no run left, every owned child complete or collected
(def ^:no-doc ^:const W-COMPLETE-SUBS 50) ; completion subscriptions and announcement: an atom made with the world, the pending [live-flag cb] list until one transition to the announced marker (H2) announces completion and takes it; never inherited
(def ^:no-doc ^:const W-OUTSTANDING 51)   ; every resource until its acknowledgement (all phases), by ID
(def ^:no-doc ^:const W-DISCHARGE 52)  ; a fork's inherited non-armed outstanding resources, acknowledged at its first turn
(def ^:no-doc ^:const W-JOIN-SUBS 53)  ; C1c: host join subscriptions {task id -> list of [live-flag cb]}, never inherited
(def ^:no-doc ^:const W-OWNED-N 54)   ; C1c stage B: counted forks per owner scope {scope id -> [scope n]}, n > 0; never inherited
(def ^:no-doc ^:const W-NORMALIZE 55) ; C1c stage B: owner scopes a fork inherited counts on {scope id -> scope}, drained at its first turn
(def ^:no-doc ^:const W-SEALED 56)    ; C2 (§9): a flag (SC): host admissions and host source changes refused until unseal!
(def ^:no-doc ^:const W-ADMITTING 57) ; C2: host starts between their seal check and their enqueue (SC counter); §9 waits for 0
(def ^:no-doc ^:const W-LOCAL 58)    ; Z#77: unretired runs of fork-local tasks {run id -> run}; a fork starts with none
(def ^:no-doc ^:const W-RETIRE 59)   ; Z#77: the fork-local run sets inherited at the fork, retired at the first gate entry (T28)
(def ^:no-doc ^:const W-SHUT 60)      ; host admission shut: nil, :frozen (a savepoint basis: never run or changed, S1)
                             ; or :released (a fork effect's unpublished child, before and after its queued T21)
(def ^:no-doc ^:const W-SLICE 61)     ; H2: a turn's time slice in host/now ticks, 0 for none
(def ^:no-doc ^:const W-OBS-DELIVERIES 62) ; queued observe edge id -> newest result, host-local
(def ^:no-doc ^:const W-CALLBACK-DUE 63)   ; turn exhausted its budget before delivering any callback
(def ^:no-doc ^:const W-WAITING-FINALIZERS 64) ; run id -> run, persistent fork-time descriptor index
(def ^:no-doc ^:const W-INHERITED-WAITS 65)    ; inherited index needs first-activation failure
(def ^:no-doc ^:const W-CLOSE-FAILURES 66) ; current close report, ordered by run and lexical unwind
(def ^:no-doc ^:const W-CLOSE 67) ; request cut and shared terminal report, fresh in each world
(def ^:no-doc ^:const W-CLOSING-KIDS 68) ; strong until the owner processes this token's acknowledgement
(def ^:no-doc ^:const W-PURPLE 69) ; rows that may have lost their last root path: Rule R's backward search (§10.10)
(def ^:no-doc ^:const W-RUN-ROWS 70) ; the unretired runs W-RUNS counts, id -> run (host map, made on first use): T21 enumerates them
(def ^:no-doc ^:const W-HOST-CBS 71) ; host callbacks of the host edges this world made, edge id -> fn (host map, made on first use; never inherited, Z#45)
(def ^:no-doc ^:const W-ANCHOR 72) ; [world family]: what this world's handles reach it through; its completion after release clears the world (no world in a row)
(def ^:no-doc ^:const W-T21 73) ; T21 started: inherited rows are no longer admitted (A1), set before its Rule R
(def ^:no-doc ^:const W-FINISHED 74) ; finished (MVCC token ended): copies, merge bases and lineage maps relinquished (SF2)
(def ^:no-doc ^:const W-CUT 75) ; verify only: the IDs of the computations, tasks and sources visible at the cut
(def ^:no-doc ^:const W-PURPLE-SPARE 76) ; the empty list W-PURPLE is swapped with at a cycle pass (never inherited)
(def ^:no-doc ^:const W-RR-SCRATCH 77) ; Rule R's reusable search memo and stack, local to the world (never inherited)
(def ^:no-doc ^:const W-RQ-SPARE 78) ; the empty list W-RQ is swapped with at a Rule R round (never inherited)
(def ^:no-doc ^:const W-SUBMITTING 79) ; T21 finish reservation: host submissions between their release check and their enqueue (hs/submissions)
(def ^:no-doc ^:const W-ROUTERS 80)   ; router id -> router row (an index, not a Rule R root), forked by value
(def ^:no-doc ^:const W-PHASE 81)     ; the close obligations' phase: :release during T21's wind-down, else nil (:live)
(def ^:no-doc ^:const W-SUPPLY 82)    ; verify mode: the router supplies of the transition being committed, never inherited
(def ^:no-doc ^:const W-SUPPLY-HOLD 83) ; verify mode: nesting depth of an enclosing item (T21, T28) whose own entry takes the supply
(def ^:no-doc ^:const W-OWED 84)    ; router id -> router: the close obligations raised while unborn (E4), run at activate! (S4), never inherited
(def ^:no-doc ^:const W-RUNNING 85)  ; the IDs of the routers still :running (their obligation not run), ascending: T21's sweep, forked by value
(def ^:no-doc ^:const W-MAIL-DELIVERIES 86) ; verify only, consumed by the committing item
(def ^:no-doc ^:const W-STREAM-READS 87) ; successful deliveries pending credit before the next slice
(def ^:no-doc ^:const W-NEXT-LANE 88) ; first internal queue to try at the next service opportunity
(def ^:no-doc ^:const W-SERVICE 89)   ; one service marker in this world's ingress
(def ^:no-doc ^:const W-SIZE 90)

;; Scope
(def ^:no-doc ^:const S-PARENT 2)
(def ^:no-doc ^:const S-KIND 3)       ; :root :run :explicit
(def ^:no-doc ^:const S-OPEN 4)
(def ^:no-doc ^:const S-TASKS 5)      ; running tasks owned by the scope
(def ^:no-doc ^:const S-CHILDREN 6)   ; child scopes (explicit scopes, run scopes of owned tasks)
(def ^:no-doc ^:const S-WORLD 7)      ; the creating world's family (detach validation)
(def ^:no-doc ^:const S-SOURCES 8)    ; weak refs to sources owned by the scope, closed with it (T16, Z#18)
(def ^:no-doc ^:const S-PRUNE 9)      ; prune threshold for S-SOURCES
(def ^:no-doc ^:const S-HELD 10)      ; a run scope whose run is not retired (Z#52)
(def ^:no-doc ^:const S-TASK 11)      ; C1c: a run scope's task, recorded when the scope is materialized
(def ^:no-doc ^:const S-COMPLETE 12)  ; C1c: the scope row was removed (Z#18); set once
(def ^:no-doc ^:const S-LOCAL 13)     ; Z#77: the run scope of a fork-local task or a scope below one (fixed at creation)
(def ^:no-doc ^:const S-RUN 14)       ; a run scope's run (set when materialized): the reverse of run -> run scope
(def ^:no-doc ^:const S-DEAD 15)      ; found outside live by Rule R's search, which then queued its parent (once)
(def ^:no-doc ^:const S-OBLIG 16)     ; pending close obligations: router id -> router row, strong and counted (§4.3)
(def ^:no-doc ^:const S-SUBSCRIPTIONS 17) ; subscription id -> weak stream origin
(def ^:no-doc ^:const S-SIZE 18)

;; Debtor rows (computation, source, task)
(def ^:no-doc ^:const REMOVED 2)       ; set when Rule R removes the row (every mode): handles refuse it
(def ^:no-doc ^:const OUTS 3)         ; edges with this row as debtor
(def ^:no-doc ^:const REFS 4)         ; retention count: out-edges + basis memberships + pins (§10.10)
(def ^:no-doc ^:const HOT 5)          ; demand: observe/wait edges + dep edges of hot creditors (Q2)
(def ^:no-doc ^:const HANDLES 6)
(def ^:no-doc ^:const OWNER 7)        ; a computation created by a computation stores its creator ID
(def ^:no-doc ^:const VERSION 8)
(def ^:no-doc ^:const KEY 9)          ; creation key in the creator's basis
(def ^:no-doc ^:const AT 10)          ; creation site index in the creator's run
(def ^:no-doc ^:const HREF 11)        ; own rows: the current handle generation (fork = snapshot, Z#29)

;; Computation
(def ^:no-doc ^:const C-INPUTS 12)
(def ^:no-doc ^:const C-BODY 13)
(def ^:no-doc ^:const C-RUN 14)
(def ^:no-doc ^:const C-EPOCH 15)
(def ^:no-doc ^:const C-DONE-EPOCH 16)
(def ^:no-doc ^:const C-PENDING 17)
(def ^:no-doc ^:const C-RANK 18)
(def ^:no-doc ^:const C-RESULT 19)
(def ^:no-doc ^:const C-ERR 20)
(def ^:no-doc ^:const C-IDLE 21)
(def ^:no-doc ^:const C-VALIDITY 22)
(def ^:no-doc ^:const C-BASIS 23)     ; list of created rows
(def ^:no-doc ^:const C-ADOPT 24)     ; T11 adoption basis (list) or nil
(def ^:no-doc ^:const C-ADOPT-BASE 25); T11 adoption baselines: list of edges removed from the suffix, or nil
(def ^:no-doc ^:const C-INS 26)       ; dep edges, ordered by at
(def ^:no-doc ^:const C-QUEUED 27)
(def ^:no-doc ^:const C-RESTART 28)   ; T3 changed inputs: the next run restarts from the body
(def ^:no-doc ^:const C-FRAME 29)     ; creation keys of the creating entities and this one (§8.2 addresses)
(def ^:no-doc ^:const C-PATH 30)      ; the creating run's path at creation, nil if empty (§8.2 P3)
(def ^:no-doc ^:const C-BIND 31)      ; JVM: the creator's dynamic binding frame, each run's initial frame
(def ^:no-doc ^:const C-RUNS 32)      ; its unretired runs (the §3.2 tombstone count), as W-RUNS per world
(def ^:no-doc ^:const C-ADOPT-K 33)   ; the keyed part of the adoption basis: persistent map creation key -> row, or nil (Z#82)
(def ^:no-doc ^:const C-KEPT-K 34)    ; T11 restart from the body: the creations kept in the basis, creation key -> row, until re-created; or nil
(def ^:no-doc ^:const C-REJ 35)       ; Z#83: keyed basis rows the current run rejected, adoption rows until T12 or the next cut removes them from the basis; vector or nil
(def ^:no-doc ^:const C-UNREAD 36)    ; unread INS tail length; after reshape, map by [at debtor-id] until INS is reordered
(def ^:no-doc ^:const C-STARTED 37)   ; survives retirement and demotion, including an unfinished first run
(def ^:no-doc ^:const C-CREATOR 38)  ; the computation whose basis or adoption lists hold this row, while they do (reverse pointer, §10.10)
(def ^:no-doc ^:const C-BASES 39)    ; holders of adoption baselines on this row: nil, the holder row (one baseline), or a persistent map holder ID -> [holder count]
(def ^:no-doc ^:const C-DOOMED 40)   ; demoted by Rule R with nothing to keep: removed (when REFS reaches 0)
(def ^:no-doc ^:const C-OWNED 41)    ; weak refs to rows it still owns after they left its lists (a persistent vector): detached when it is removed (§3.3 step 2)
(def ^:no-doc ^:const C-OWNED-PRUNE 42) ; prune threshold for C-OWNED (as S-PRUNE)
(def ^:no-doc ^:const C-FOLD 43) ; immutable continuation state of a terminal sequence fold
(def ^:no-doc ^:const C-SIZE 44)

;; Task
(def ^:no-doc ^:const K-BODY 12)
(def ^:no-doc ^:const K-INPUTS 13)
(def ^:no-doc ^:const K-RUN 14)
(def ^:no-doc ^:const K-RESULT 15)
(def ^:no-doc ^:const K-ERR 16)
(def ^:no-doc ^:const K-DONE 17)
(def ^:no-doc ^:const K-FRAME 18)     ; as C-FRAME
(def ^:no-doc ^:const K-PATH 19)      ; as C-PATH
(def ^:no-doc ^:const K-LINK 20)      ; a realizer task: the link it realizes (C0)
(def ^:no-doc ^:const K-SROW 21)      ; C1c: its run's scope row, once materialized (outlives the run)
(def ^:no-doc ^:const K-COMPLETE 22)  ; C1c: done, run retired, run scope removed or never made; set once
(def ^:no-doc ^:const K-LOCAL 23)     ; Z#77: fork-local (fixed at creation)
(def ^:no-doc ^:const K-CREATOR 24)  ; as C-CREATOR
(def ^:no-doc ^:const K-BASES 25)    ; as C-BASES
(def ^:no-doc ^:const K-ROUTER 26)   ; a router's worker: the router's id while its obligation is registered
(def ^:no-doc ^:const K-SIZE 27)

;; Source
(def ^:no-doc ^:const X-KIND 12)
(def ^:no-doc ^:const X-VALUE 13)
(def ^:no-doc ^:const X-OPEN 14)
(def ^:no-doc ^:const X-READ 15)       ; bounded stream: read prefix, or coordinated reader state
(def ^:no-doc ^:const X-WAITERS 15)   ; mailbox/semaphore: ordered map of waiting takers by edge id
(def ^:no-doc ^:const X-MAX 16)       ; mailbox/stream capacity (nil = unbounded) or semaphore maximum (Z#62)
(def ^:no-doc ^:const X-PUTTERS 17)   ; mailbox/stream: ordered map of parked sends by edge id
(def ^:no-doc ^:const X-PUSH-ORIGIN 17) ; link: original row of the bounded stream that created it
(def ^:no-doc ^:const X-DLOG 17)      ; signal/cell: [from deltas] covering versions (from, version], or nil (§4.4)
(def ^:no-doc ^:const X-REPLY 15)     ; deferred: true for a router's reply, read-only to callers (§4.2)
(def ^:no-doc ^:const X-SIZE 18)
;; Link (an async-sequence position, C0): X-VALUE is [v next-handle], nil (the
;; end) or a failure box once VERSION is 1. Reuses the mailbox/semaphore slots.
(def ^:no-doc ^:const X-RTASK 15)     ; link: the running realizer task, or nil
(def ^:no-doc ^:const X-REALIZE 16)   ; link: [f s frame stream-id index] plus subscription id when present
(def ^:no-doc ^:const X-RETRIED 17)   ; link: the id of the world that spent its ::forked retry (B3), or nil

;; Router (§4.3): a debtor-shaped row (REMOVED, REFS, HANDLES, HREF), so its
;; `Router` values hold an allowance in its generation
(def ^:no-doc ^:const RT-STATE 12)    ; :running :ended :failed :cancelled
(def ^:no-doc ^:const RT-CTL 13)      ; the control stream, until the transition
(def ^:no-doc ^:const RT-TOPICS 14)   ; topic (a host value) -> index in RT-STREAMS, until the transition
(def ^:no-doc ^:const RT-PENDING 15)  ; FIFO (persistent queue) of pending reply rows, until the transition
(def ^:no-doc ^:const RT-T 16)        ; the terminal push link until the router is removed: held strongly while
                                      ; the obligation is registered, weakly once terminal (each `Router` pins it)
(def ^:no-doc ^:const RT-WORKER 17)   ; the worker task, until the transition
(def ^:no-doc ^:const RT-SCOPE 18)    ; the owning scope whose S-OBLIG names it, or nil (a computation's)
(def ^:no-doc ^:const RT-STAGED 19)   ; the worker's tagged outcome [tag o], written by its tagged catch
(def ^:no-doc ^:const RT-STREAMS 20)  ; the topic streams in creation (ascending ID) order, until the transition
(def ^:no-doc ^:const RT-CELL 21)     ; a weak reference to the `Router` cell its creation bound: E4 revokes the
                                      ; cell's pin on T (weak: the world never holds the allowance's carrier)
(def ^:no-doc ^:const RT-SIZE 22)

;; Resource (§1, T15-T18)
(def ^:no-doc ^:const Z-KIND 12)      ; :offload :timer :external
(def ^:no-doc ^:const Z-PHASE 13)     ; 0 armed, 1 fired, 2 cancelling
(def ^:no-doc ^:const Z-RESULT 14)
(def ^:no-doc ^:const Z-ERR 15)
(def ^:no-doc ^:const Z-CTL 16)       ; host control: offload wrapper or ScheduledFuture
(def ^:no-doc ^:const Z-DEADLINE 17)  ; timers: wall-clock deadline (ms), for re-arming in a fork (§8.1)
(def ^:no-doc ^:const Z-ORIGIN 18)    ; id of the world whose controller Z-CTL is (copies elsewhere drop it, F1)
(def ^:no-doc ^:const Z-SIZE 19)

(def ^:no-doc ^:const Z-ARMED 1)
(def ^:no-doc ^:const Z-FIRED 2)
(def ^:no-doc ^:const Z-CANCELLING 3)

;; Run
(def ^:no-doc ^:const R-WORLD 2)
(def ^:no-doc ^:const R-OF 3)
(def ^:no-doc ^:const R-EPOCH 4)
(def ^:no-doc ^:const R-SCOPE 5)      ; id of the run scope (row materialized on demand)
(def ^:no-doc ^:const R-ACT 6)        ; 0 active, 1 parked, 2 done
(def ^:no-doc ^:const R-MODE 7)       ; 0 normal, 1 unwinding
(def ^:no-doc ^:const R-SLICE 8)
(def ^:no-doc ^:const R-EIDX 9)
(def ^:no-doc ^:const R-FINS 10)      ; immutable lexical state, allocated at first entry
(def ^:no-doc ^:const R-RES 11)
(def ^:no-doc ^:const R-ACTV 12)      ; the activation the run is parked on
(def ^:no-doc ^:const R-CURSOR 13)    ; position in the computation's INS
(def ^:no-doc ^:const R-ORD 14)       ; creation ordinals per site
(def ^:no-doc ^:const R-SROW 15)      ; the run scope row, once materialized
(def ^:no-doc ^:const R-SCOPES 16)    ; open explicit scopes of the run, innermost last
(def ^:no-doc ^:const R-PATH 17)      ; the run's path, nil if empty (§8.2 P1-P3)
(def ^:no-doc ^:const R-BIND 18)      ; JVM: the run's dynamic binding frame between slices
(def ^:no-doc ^:const R-INFIN 19)     ; depth of executing finally clauses
(def ^:no-doc ^:const R-KEY 20)       ; the keys of the active `with-key` forms, outermost first, or nil (Z#82)
(def ^:no-doc ^:const R-KORD 21)      ; keyed creation counts: persistent map [site K] -> next n, or nil (Z#82)
(def ^:no-doc ^:const R-FORKED 22)    ; B3: [world-id ex], the ::forked a fork injected at its first turn, recorded on that world's image
(def ^:no-doc ^:const R-SIZE 23)

(def ^:no-doc ^:const ACT-ACTIVE 0)
(def ^:no-doc ^:const ACT-PARKED 1)
(def ^:no-doc ^:const ACT-DONE 2)

;; Edge
(def ^:no-doc ^:const E-KIND 2)
(def ^:no-doc ^:const E-CRED 3)       ; computation row, activation row, or the host marker (the callback is in W-HOST-CBS)
(def ^:no-doc ^:const E-DEBTOR 4)
(def ^:no-doc ^:const E-CONT 5)       ; continuation k, or nil = restart
(def ^:no-doc ^:const E-ERRK 6)
(def ^:no-doc ^:const E-AT 7)
(def ^:no-doc ^:const E-ARMED 8)
(def ^:no-doc ^:const E-MARKED 9)
(def ^:no-doc ^:const E-SEEN 10)      ; debtor version last consumed, or nil
(def ^:no-doc ^:const E-PUT 11)      ; a mailbox put wait edge: [payload], including nil
(def ^:no-doc ^:const E-BASE 11)      ; track baseline value
(def ^:no-doc ^:const E-IDX 12)       ; position in the debtor's OUTS
(def ^:no-doc ^:const E-ACT 13)       ; activation while an unfilled member
(def ^:no-doc ^:const E-UNDELIVERED-BASE-VERSION 14) ; interval baseline version a re-awaited site saw, until its member is delivered
(def ^:no-doc ^:const E-ORIGIN 15)    ; host edges: id of the world whose host made them (Z#45)
(def ^:no-doc ^:const E-TRACK 15)     ; dep edges only: re-entry delivers a track interval
(def ^:no-doc ^:const E-SLOT 16)      ; its slot in the activation it is a member of; -1 when it fills several (a repeated operand)
(def ^:no-doc ^:const E-SIZE 17)

(def ^:no-doc ^:const EK-DEP 0)
(def ^:no-doc ^:const EK-WAIT 1)
(def ^:no-doc ^:const EK-OBSERVE 2)
(def ^:no-doc ^:const EK-SAVEPOINT 3)

;; Activation
(def ^:no-doc ^:const A-RUN 2)
(def ^:no-doc ^:const A-MODE 3)
(def ^:no-doc ^:const A-SLOTS 4)      ; object array of filled results ([v err?] pairs)
(def ^:no-doc ^:const A-REMAINING 5)
(def ^:no-doc ^:const A-R 6)
(def ^:no-doc ^:const A-E 7)
(def ^:no-doc ^:const A-INLINE 8)     ; the awaiting frame is still on the host stack (I10)
(def ^:no-doc ^:const A-MEMBERS 9)    ; object array: the unfilled member edge per slot (Z#7), nil once filled
(def ^:no-doc ^:const A-WINNER 10)    ; `any`: the slot that resumed it
(def ^:no-doc ^:const A-RESULT 11)    ; the delivery, once resumed at the fill (T6/T9)
(def ^:no-doc ^:const A-RESUMED 12)
(def ^:no-doc ^:const A-SIZE 13)

(def ^:no-doc ^:const SRC-SIGNAL 0)
(def ^:no-doc ^:const SRC-CELL 1)
(def ^:no-doc ^:const SRC-DEFERRED 2)
(def ^:no-doc ^:const SRC-MAILBOX 3)
(def ^:no-doc ^:const SRC-SEMAPHORE 4)
(def ^:no-doc ^:const SRC-LINK 5)     ; once-cell of an async sequence (C0)
(def ^:no-doc ^:const SRC-STREAM 6)   ; push-stream producer: X-VALUE is its tail link (C0)

(def ^:no-doc kind-names [:signal :cell :deferred :mailbox :semaphore :link :stream])
