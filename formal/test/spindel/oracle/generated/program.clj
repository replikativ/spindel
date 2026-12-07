(ns spindel.oracle.generated.program
  "Seeded EDN programs. Instruction ids also name the results they produce."
  (:require [clojure.edn :as edn])
  (:import [java.util Random]))

(defn- choose [^Random rng xs] (nth xs (.nextInt rng (count xs))))
(def ^:private base-fragments
  [:reactive :all :any :scope :cancel :keyed :fork :savepoint :refusal :cleanup :cycle
   :world-close :close-reservation :rerun :vanished-key :reshaped-reads :interrupted
   :redispatch-chain :stale-adoption :stale-result :fork-effect])

;; §4.3 routers (PR 10(b)), in the default pool and in the :router pool:
;;   :router       a host `pub` with two subscribers served before the source's elements (one for an
;;                 unsubscribed topic), the source closed or failed, then a late `sub` (T's alias)
;;   :router-task  `pub` in a task body; a `sub` served or still queued when the task is cancelled
;;                 (T14) or completes (its run scope's close cancels the worker): ::cancelled
;;   :router-comp  `pub` in a computation body: the re-run's cut cancels the first run's worker (T11),
;;                 the second run's router serves
;;   :router-fork  a host fork of a world with a router: made on the host (the child's copy serves its
;;                 own `sub`), or by a fork-local task (the child's first entry retires it, T28: its
;;                 `sub` is late, ::cancelled); the parent's router serves on
;; Every world is released at the end (T21: the workers still running are cancelled, phase :release).
(def router-fragments [:router :router-task :router-comp :router-fork])

;; Retention-cycle fragments (spec §3.2-3.3, §10.10). Rule R reclaims a
;; cycle of references once nothing reaches it, and keeps one a root still
;; reaches by a path the counts do not see:
;;   :creator-cycle       a creation that depends on its creator: direct,
;;                        through a sibling, nested, or with forward garbage
;;                        behind it; adopted or released by a re-run
;;   :creator-task-cycle  one or two tasks awaiting their creator, optionally
;;                        inside finally regions (their cleanup order)
;;   :scope-cycle         a task of C's task awaits C; held by an open explicit
;;                        scope or a host-awaited sibling task, or by nothing
;;   :dup-member          a task awaits (await-all [K K]) of its creator K
;;   :nested-cycle        two cycles sharing a row
;;   :m2-cycle            a host-awaited sibling cancelled while its cleanup
;;                        waits: its run is done long before it retires
;;   :detach-cycle        the host-awaited sibling is detached to the root
;;   :fg-task             C parks on a task of its own that awaits a deferred
;;                        (forward garbage when C is let go), beside a task
;;                        awaiting C; :fg-task-acyclic without that task
;;   :fg-chain            the same through a computation D of C's that
;;                        awaits the task (forward garbage two deep), with
;;                        a task awaiting C in :fg-chain-cycle
;;   :savepoint-cycle     held by a pending publication (root 6) or an unborn
;;                        instance's pending activation (root 5); a second
;;                        pending savepoint that an instance does not hold
;;   :savepoint-cycle-fork  a cycle held only by the pending publication; a
;;                        host fork's first item observes C, which the fork
;;                        collected before it (§8.1 F6)
;;   :savepoint-cycle-instance  the second shape's instance is activated
;;                        first: C, K2 and T, garbage there, are collected
;;                        before K1 resumes
;;   :savepoint-cycle-local  sample 91's shape (Z#77, §8.1 F6): C awaits a
;;                        fork-local task L besides the savepoint cycle; with
;;                        C held only by the pending publication (root 6), a
;;                        host fork or an instance (root 5; released unborn
;;                        or activated) is entered: its T28 fails L, whose
;;                        ::forked reaches C's parked run before the derived
;;                        world collects what only the parent's roots held
;; The savepoint fragments are in the default pool since the model's layer 1
;; carries the world's own publications (root 6) and a derived world's pending
;; activation (root 5, `Item.inherit`). Pools: the gate's `:pool` option
;; (:default, :cycle, :savepoint) or `:fragments`.
(def cycle-fragments [:creator-cycle :creator-task-cycle :scope-cycle :dup-member
                      :nested-cycle :m2-cycle :detach-cycle :fg-task :fg-task-acyclic
                      :fg-chain :fg-chain-cycle])
;;   :wind-down           T21's wind-down (spec T21, option C): a host fork F is released (an
;;                        instruction) holding a task executing a finally clause inside an
;;                        explicit scope (its cleanup wait finishes after T21: the run is cancelled
;;                        keeping its boundary, its run scope and that scope stay open), C's task
;;                        parked inside an explicit scope (closed by the second phase: its nearest
;;                        run is a computation-owned task's) and a run parked at a savepoint whose
;;                        publication is still pending (cancelled: root 6 empties); the savepoint
;;                        cycle is optionally let go first, so only the publication holds it. S7 or S9
;;                        (abandon, dispose; an instance of an abandoned publication) before the release,
;;                        S2, S7 or S9 after it (racing T21's commit or after it). The publishing run is
;;                        the savepoint cycle's or a plain task of F's root scope. Optionally a task
;;                        with a finally clause is cancelled just before the release.
(def savepoint-fragments [:savepoint-cycle :savepoint-cycle-fork :savepoint-cycle-instance :savepoint-cycle-local
                          :wind-down])

;; The default pool includes the cycle and savepoint fragments.
(def fragments (into (into (into base-fragments cycle-fragments) savepoint-fragments) router-fragments))

(defn- emit! [instructions world op args needs]
  (let [id (count @instructions)]
    (vswap! instructions conj {:id id :world world :op op :args args
                               :needs (into (if (number? world) #{world} #{}) needs)})
    id))

(defn- fragment! [instructions ^Random rng size kind root]
  (let [n (inc (.nextInt rng (min 4 size)))
        x (.nextInt rng 30)
        y (+ x 1 (.nextInt rng 30))
        add (partial emit! instructions root)
        read! (fn [h value & after]
                (add :read [h #{[:ok value]}] (cons h after)))]
    (case kind
      :reactive
      (let [s (add :signal [x] [])
            c (reduce (fn [dep _] (add :derive [dep] [dep]))
                      (add :track [s] [s]) (range (dec n)))
            o (add :observe [c] [c])
            r0 (read! c x o)
            w (add :write [s y] [s r0])
            r1 (read! c y w)
            check (add :observer-value [o [:ok y]] [o r1])]
        (add :unobserve [o] [o check]))

      (:all :any)
      (let [ds (mapv (fn [_] (add :deferred [] [])) (range (inc n)))
            ts (mapv #(add :task [%] [%]) ds)
            join (add kind [ts] ts)
            watch (if (= :all kind) (add :watch-result [join] [join]) join)
            deliveries (mapv (fn [d] [d (+ x d)]) ds)
            order (if (.nextBoolean rng) (reverse deliveries) deliveries)
            first-delivery (first order)
            [first-d first-v] first-delivery
            d0 (add :deliver [first-d first-v] [first-d watch])
            ;; A fenced first delivery makes the winner independent of the executor.
            after (if (= :any kind) (read! join first-v d0) d0)
            rest-ds (mapv (fn [[d v]] (add :deliver [d v] [d after])) (rest order))]
        (when (= :all kind)
          (apply read! join (mapv second deliveries) d0 rest-ds)))

      :redispatch-chain
      (let [gate (add :deferred [] [])
            ready (add :signal [x] [])
            tick (add :signal [0] [])
            owners (mapv (fn [_] (add :task-owner [gate] [gate])) (range (+ 2 n)))
            stops (mapv #(add :observe [%] [%]) owners)
            reader (add :chain-reader [owners ready tick] (concat owners stops [ready tick]))
            observe (add :observe [reader] [reader])
            first-read (read! reader [0 0] observe)
            released (mapv #(add :unobserve [%] [% first-read]) stops)
            changed (add :write [tick y] (cons tick released))
            last-read (read! reader [(count owners) y] changed)]
        (add :unobserve [observe] [observe last-read]))

      :stale-adoption
      (let [never (add :deferred [] [])
            gain (add :deferred [] [])
            first-ready (add :deferred [] [])
            second-ready (add :deferred [] [])
            first-set (add :deliver [first-ready x] [first-ready])
            second-set (add :deliver [second-ready y] [second-ready])
            owner (add :task-owner [never] [never])
            stop (add :observe [owner] [owner])
            started (read! owner :owner stop)
            waiting (add :task [gain] [gain])
            ready (add :signal [y] [])
            reader (add :stale-adoption [owner waiting ready never first-ready second-ready]
                        [started waiting ready never first-set second-set])
            watched (add :observe [reader] [reader])
            parked (add :fence [] [watched])
            cold (add :unobserve [stop] [stop parked])
            delivered (add :deliver [gain x] [gain cold])
            final-read (read! reader :early delivered)]
        (add :unobserve [watched] [watched final-read]))

      :stale-result
      (let [s (add :signal [x] [])
            c (add :self-write [s x y] [s])
            stop (add :observe [c] [c])
            first-read (read! c y stop)
            equal-write (add :write [s y] [first-read])
            stable (read! c y equal-write)]
        (add :unobserve [stop] [stable]))

      :rerun
      (let [c (add :count-runs [x] [])
            stop (add :observe [c] [c])
            first-read (read! c (inc x) stop)
            live-rerun (add :rerun [c] [first-read])
            second-read (read! c (+ 2 x) live-rerun)
            idle (add :unobserve [stop] [second-read])
            idle-rerun (add :rerun [c] [idle])]
        (read! c (+ 3 x) idle-rerun))

      :vanished-key
      (let [tick (add :signal [x] [])
            c (add :vanished-key [tick] [tick])
            o (add :observe [c] [c])
            before (read! c x o)
            after (add :change [c tick y] [before])]
        (add :unobserve [o] [(read! c y after)]))

      :reshaped-reads
      (let [left (add :signal [x] [])
            right (add :signal [y] [])
            tick (add :signal [0] [])
            c (add :reshaped-reads [left right tick] [left right tick])
            o (add :observe [c] [c])
            before (read! c [x 0] o)
            changed (add :change [c tick 1] [before])
            after (read! c [y 1] changed)
            changed (add :write [tick 2] [after])
            again (read! c [y 2] changed)]
        (add :unobserve [o] [again]))

      :interrupted
      (let [tick (add :signal [0] [])
            left (add :signal [x] [])
            right (add :signal [y] [])
            gate (add :deferred [] [])
            c (add :interrupted [left right tick gate] [left right tick gate])
            o (add :observe [c] [c])
            last-step (reduce (fn [prev i] (add :change [c tick i] [prev])) o (range 1 (+ 3 n)))
            finish (add :deliver [gate x] [last-step])
            result (read! c x finish)]
        (add :unobserve [o] [result]))

      :scope
      (let [d (add :deferred [] [])
            t (add :scoped-task [(min 3 n) d x] [d])]
        (read! t x))

      :cancel
      (let [d (add :deferred [] [])
            t (add :task [d] [d])
            w (add :watch-result [t] [t])
            c (add :cancel [t] [t w])]
        (add :observer-value [w [:error :cancelled]] [w c]))

      :cleanup
      (let [target (add :fork [] [])
            t (add :cleanup-task [target x] [target])]
        (if (.nextBoolean rng)
          (let [watch (add :watch-result [t] [t])
                cancel (add :cancel [t] [t watch])
                observed (add :observer-value [watch [:error :cancelled]] [watch cancel])]
            (add :finish-cleanup [t y] [t observed]))
          (let [copy (add :fork-after-cleanup [t y] [t])]
            (read! t x copy)
            (emit! instructions copy :read [t #{[:error :forked]}] [t copy]))))

      :world-close
      (let [target (add :fork [] [])
            resource (emit! instructions target :fork [] [target])
            held (emit! instructions target :cleanup-task [resource x] [resource])
            joining (add :close-task [target y] [target held])
            copy (add :fork [] [joining])
            watch (add :watch-result [joining] [joining copy])
            joined (add :watch-join [joining] [joining copy])
            cancel (add :cancel [joining] [joining watch joined])
            observed (add :observer-value [watch [:error :cancelled]] [watch cancel])
            pending (add :join-count [joined 0] [joined observed])
            inherited (emit! instructions copy :read [joining #{[:error :forked]}] [joining pending])
            finish (add (choose rng [:finish-cleanup :fail-cleanup]) [held x] [held inherited])]
        (add :join-count [joined 1] [joined finish]))

      :close-reservation
      (let [owner (add :fork [] [])
            origin (add :fork [] [])
            accepted (emit! instructions origin :fork-owned [owner] [owner])
            close (add :close-request [owner] [accepted])]
        (emit! instructions origin :fork-owned [owner] [close]))

      :keyed
      (let [xs (vec (range 1 (+ n 2)))
            s (add :signal [xs] [])
            c (add (choose rng [:with-key :for-keyed]) [s x] [s])
            o (add :observe [c] [c])]
        (reduce (fn [prev ks]
                  (let [w (add :write [s ks] [s prev])]
                    (read! c (mapv #(+ x %) ks) w)))
                (read! c (mapv #(+ x %) xs) o)
                [(vec (reverse xs)) (conj (subvec xs 1) (inc (peek xs)))]))

      :fork
      (let [s (add :signal [x] [])
            chain (reductions (fn [p _] (emit! instructions p :fork [] [s])) root (range n))
            [parent child] (take-last 2 chain)
            changes (emit! instructions child :write [s y] [s])
            check (emit! instructions parent :read [s #{[:ok x]}] [s changes])
            cs (emit! instructions child :read [s #{[:ok y]}] [s changes])]
        (if (.nextBoolean rng)
          (let [seal (emit! instructions child :seal [] [cs])
                merge-result (emit! instructions parent :merge [child] [seal check])]
            ;; the merged value (y), or x where the merge may be refused (`:read-merged`)
            (emit! instructions parent :read-merged [s merge-result #{[:ok x]} #{[:ok y]}] [s merge-result]))
          (emit! instructions child :release-world [] [cs])))

      ;; the `(fork)` effect in a task body: the body fork's commit takes four ids (the child's resource,
      ;; activation and wait edge, then the child world), so its child id is the pre-item counter + 3; the
      ;; child's copy of the run returns :child, the parent's the delivered value
      :fork-effect
      (let [d (add :deferred [] [])
            t (add :fork-effect [d] [d])
            child (add :fork-effect-world [t] [t])
            in-child (emit! instructions child :read [t #{[:ok :child]}] [t child])
            delivered (add :deliver [d x] [d in-child])]
        (read! t x delivered))

      :router
      (let [s (add :stream [] [])
            p (add :pub [s] [s])
            published (add :fence [] [p])
            a (add :sub [p :a] [p published])
            b (add :sub [p :b] [p published])
            served (add :fence [] [a b])
            ea (add :append [s [:a x]] [s served])
            eb (add :append [s [:b y]] [s ea])
            ec (add :append [s [:c x]] [s eb])
            err (when (.nextBoolean rng) y)
            closed (add :close-stream [s err] [s ec])
            late (add :sub [p :late] [p closed])
            failed #{[:error {:message "generated close" :data {:value err}}]}
            topic! (fn [h value]
                     (let [t (add :topic [h] [h closed])]
                       (add :read [t (if err failed #{[:ok value]})] [t])))]
        (topic! a [{:t :a :x x}])
        (topic! b [{:t :b :x y}])
        (topic! late []))

      :router-task
      (let [s (add :stream [] [])
            d (add :deferred [] [])
            t (add :router-task [s d false] [s d])
            published (add :fence [] [t])
            a (add :sub [t :a] [t published])
            ;; served, or still queued at the worker's cancel
            after (if (.nextBoolean rng) (add :fence [] [a]) a)
            end (if (.nextBoolean rng) (add :cancel [t] [t after]) (add :deliver [d x] [d after]))
            topic (add :topic [a] [a end])]
        (add :read [topic #{[:error :cancelled]}] [topic]))

      :router-comp
      (let [sig (add :signal [x] [])
            s (add :stream [] [])
            park (add :deferred [] [])
            c (add :router-comp [sig s park] [sig s park])
            o (add :observe [c] [c])
            first-run (add :fence [] [o])
            a (add :comp-sub [c 0 :a] [c first-run])
            served (add :fence [] [a])
            changed (add :write [sig y] [sig served])
            second-run (add :fence [] [changed])
            b (add :comp-sub [c 1 :a] [c second-run])
            served2 (add :fence [] [b])
            e (add :append [s [:a x]] [s served2])
            closed (add :close-stream [s nil] [s e])
            ta (add :topic [a] [a closed])
            tb (add :topic [b] [b closed])
            ra (add :read [ta #{[:error :cancelled]}] [ta])
            rb (read! tb [{:t :a :x x}])]
        (add :unobserve [o] [o ra rb]))

      :router-fork
      (let [s (add :stream [] [])
            d (add :deferred [] [])
            local? (.nextBoolean rng)
            p (if local? (add :router-task [s d true] [s d]) (add :pub [s] [s]))
            published (add :fence [] [p])
            a (add :sub [p :a] [p published])
            served (add :fence [] [a])
            child (emit! instructions root :fork [] [served])
            cb (emit! instructions child :sub [p :b] [p child])
            ce (emit! instructions child :append [s [:b y]] [s cb])
            cc (emit! instructions child :close-stream [s nil] [s ce])
            ct (emit! instructions child :topic [cb] [cb cc])
            cr (emit! instructions child :read [ct (if local? #{[:error :cancelled]} #{[:ok [{:t :b :x y}]]})] [ct])
            pe (add :append [s [:a x]] [s served cr])
            pc (add :close-stream [s nil] [s pe])
            pt (add :topic [a] [a pc])]
        (when (.nextBoolean rng) (emit! instructions child :release-world [] [cr]))
        (read! pt [{:t :a :x x}]))

      :savepoint
      (let [t (add :publish [x] [])
            p (add :publication [t] [t])
            i (add :instantiate [p] [p])
            a (emit! instructions i :activate [y] [])
            c (emit! instructions i :read [t #{[:ok y]}] [t a])
            r (add :resume [p x] [p i])]
        (read! t x r c))

      :refusal
      (let [s (add :deferred [] [])
            c (add :deliver [s x] [s])
            w (add :refused-delivery [s y] [s c])]
        (read! s x w))

      :cycle
      (let [c (add :cycle [] [])]
        (add :read [c #{[:error :cycle]}] [c]))

      ;; C2 R6 (spec Z#74): a host fork C of the root (or of a root-owned fork O) changes owner to
      ;; another root-owned fork N, then optionally back to the root; moving C to itself is refused.
      ;; Releasing N releases C when C is N's. A top-level operation: the driver runs it outside every
      ;; gate, on inline schedules only
      :transfer
      (let [s (add :signal [x] [])
            mid (when (.nextBoolean rng) (add :fork [] []))
            child (if mid (emit! instructions mid :fork [] [mid s]) (add :fork [] [s]))
            owner (add :fork [] [])
            written (emit! instructions child :write [s y] [s child])
            moved (add :transfer [child owner true] [child owner written])
            self (add :transfer [child child false] [moved])
            back? (.nextBoolean rng)
            back (if back? (add :transfer [child root true] [self]) self)
            r (emit! instructions child :read [s #{[:ok y]}] [s back])]
        ;; still owned by the new owner: releasing it closes the child, which completes; its old owner
        ;; no longer counts it (the checkpoints' :kids). A transfer skipped (JS, not inline) leaves it live
        (if back?
          (when (.nextBoolean rng)
            (emit! instructions owner :release-world [] [owner r]))
          (let [gone (emit! instructions owner :release-world [] [owner r])]
            (add :completed [child moved] [child gone]))))

      ;; C tracks s and creates a computation that depends on C: directly
      ;; (K awaits C), through a sibling (K awaits D, D awaits C, both created
      ;; by C) or through a nested creation (C creates D, D creates K and awaits
      ;; it, K awaits C). With `stop`, C creates it only while s holds x, so the
      ;; write's re-run releases it from C's adoption basis; otherwise the re-run
      ;; adopts it. Both are observed, then let go in either order; C is read
      ;; again, and after a second write (a re-run of the demoted C).
      :creator-cycle
      (let [s (add :signal [x] [])
            shape (choose rng [:direct :sibling :nested :tail])
            stop (when (.nextBoolean rng) x)
            c (add :creator-cycle [s shape stop] [s])
            oc (add :observe [c] [c])
            r0 (read! c x oc)
            k (add :creation [c] [c r0])
            ok (add :observe [k] [k])
            rk0 (read! k [:k x] ok)
            w1 (add :write [s y] [s rk0])
            r1 (read! c y w1)
            rk1 (read! k [:k y] r1)
            [o1 o2] (if (.nextBoolean rng) [ok oc] [oc ok])
            u1 (add :unobserve [o1] [o1 rk1])
            u2 (add :unobserve [o2] [o2 u1])
            r2 (read! c y u2)
            w2 (add :write [s (inc y)] [s r2])]
        (read! c (inc y) w2))

      ;; C creates a task T that awaits C, then parks on the deferred g; letting
      ;; go of C leaves C's run and T's run parked on each other's demand.
      :creator-task-cycle
      (let [s (add :signal [x] [])
            g (add :deferred [] [])
            c (add :creator-task-cycle [s g (inc (.nextInt rng 2)) (.nextBoolean rng)] [s g])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            u (add :unobserve [oc] [oc parked])
            d (add :deliver [g y] [g u])]
        (read! c x d))

      ;; C creates T1 and awaits it; T1 spawns T3, which awaits C, then parks on
      ;; g inside an open explicit scope or by awaiting a sibling task T4. With
      ;; `held` the host awaits T4. C is let go, then g is delivered and C read.
      :scope-cycle
      (let [s (add :signal [x] [])
            g (add :deferred [] [])
            shape (choose rng [:explicit :sibling])
            held (and (= :sibling shape) (.nextBoolean rng))
            c (add :scope-cycle [s g shape] [s g])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            hold (when held
                   (let [t4 (add :creation [c] [c parked])]
                     (add :watch-result [t4] [t4])))
            u (add :unobserve [oc] (cond-> [oc parked] hold (conj hold)))
            settled (add :fence [] [u])
            d (add :deliver [g y] [g settled])]
        (read! c x d))

      ;; P tracks s and creates K, whose task awaits (await-all [K K]) and which
      ;; awaits that task; P awaits K while s holds x. The write makes P stop
      ;; awaiting K but keep creating it; then P is let go and read again.
      :dup-member
      (let [s (add :signal [x] [])
            p (add :dup-member [s x] [s])
            op (add :observe [p] [p])
            parked (add :fence [] [op])
            w1 (add :write [s y] [s parked])
            r1 (read! p y w1)
            u (add :unobserve [op] [op r1])
            w2 (add :write [s (inc y)] [s u])]
        (read! p (inc y) w2))

      ;; C tracks s, spawns T2 = (task (await g)) and parks on it (with
      ;; :fg-task also a task awaiting C); C is let go, so T2's cancel must
      ;; reach C's parked run before C is demoted (§3.3 step 1.2 before 1.3)
      (:fg-task :fg-task-acyclic :fg-chain :fg-chain-cycle)
      (let [s (add :signal [x] [])
            g (add :deferred [] [])
            c (add kind [s g] [s g])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            u (add :unobserve [oc] [oc parked])
            settled (add :fence [] [u])
            d (add :deliver [g y] [g settled])]
        (read! c x d))

      ;; C creates K (K awaits C), K creates K2 (K2 awaits K); all three are
      ;; observed and read, let go in some order, and C is read again
      :nested-cycle
      (let [s (add :signal [x] [])
            c (add :nested-cycle [s] [s])
            oc (add :observe [c] [c])
            r0 (read! c x oc)
            k (add :cell [c :k] [c r0])
            ok (add :observe [k] [k])
            rk (read! k [:k x] ok)
            k2 (add :cell [c :k2] [c rk])
            ok2 (add :observe [k2] [k2])
            rk2 (read! k2 [:k2 [:k x]] ok2)
            order (let [l (java.util.ArrayList. [oc ok ok2])] (java.util.Collections/shuffle l rng) (vec l))
            last-u (reduce (fn [prev o] (add :unobserve [o] [o prev])) rk2 order)]
        (read! c x last-u))

      ;; M2: T1's sibling task T2, host-awaited, with a materialized run scope,
      ;; is cancelled while a finally region waits on a cleanup operation; C is
      ;; let go before, and the cleanup finishes after
      :m2-cycle
      (let [s (add :signal [x] [])
            g (add :deferred [] [])
            target (add :fork [] [])
            c (add :m2-cycle [s g target] [s g target])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            t2 (add :cell [c :t2] [c parked])
            hw (add :watch-result [t2] [t2])
            u (add :unobserve [oc] [oc hw])
            settled (add :fence [] [u])
            cancel (add :cancel [t2] [t2 settled])
            waiting (add :fence [] [cancel])
            finish (add :m2-finish [c y] [c waiting])]
        (add :fence [] [finish]))

      ;; D: T1 detaches its host-awaited sibling T2 to the root scope after g1;
      ;; C is let go before
      :detach-cycle
      (let [s (add :signal [x] [])
            [g1 g2 g3] (repeatedly 3 #(add :deferred [] []))
            c (add :detach-cycle [s g1 g2 g3] [s g1 g2 g3])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            t2 (add :creation [c] [c parked])
            hw (add :watch-result [t2] [t2])
            u (add :unobserve [oc] [oc hw])
            settled (add :fence [] [u])
            d1 (add :deliver [g1 x] [g1 settled])
            moved (add :fence [] [d1])
            d2 (add :deliver [g2 y] [g2 moved])
            d3 (add :deliver [g3 y] [g3 d2])]
        (read! c x d3))

      ;; C creates task K and awaits it; K spawns T, which awaits C, and parks at
      ;; a savepoint. C is let go while the publication is pending, which keeps
      ;; the cycle live (root 6). Optionally an instance is made and written
      ;; while unborn (its pending activation keeps the cycle, root 5), then
      ;; released unborn. C is observed again: its run must still be the parked
      ;; one, so resuming the publication completes C. (Resumed or activated
      ;; while nothing else holds the cycle, the run would be garbage, §3.3.)
      ;; The second shape parks two tasks: K2 (whose task awaits C) first, K1
      ;; after `g`; the instance of K1's publication holds K1 only (T-c).
      ;; a host fork of a world whose pending publication alone holds C, K
      ;; and T: the fork collects them at its first gate entry, before its
      ;; first item (here observing C) can re-root them
      :savepoint-cycle-fork
      (let [c (add :savepoint-cycle [] [])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            p (add :publication [c] [c parked])
            u (add :unobserve [oc] [oc p])
            settled (add :fence [] [u])
            f (add :fork [] [settled])
            seen (emit! instructions f :observe [c] [f])
            checked (emit! instructions f :fence [] [seen])
            again (add :observe [c] [c checked])
            r (add :resume [p x] [p again])
            done (read! c [:k x] r)]
        (add :unobserve [again] [again done]))

      ;; C (on the fork-local L and K) is let go with the publication pending; a host fork, or an instance
      ;; released unborn or activated, enters its derived world, whose first item is T28. The parent keeps L
      :savepoint-cycle-local
      (let [d (add :deferred [] [])
            c (add :savepoint-cycle-local [d] [d])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            p (add :publication [c] [c parked])
            u (add :unobserve [oc] [oc p])
            settled (add :fence [] [u])
            entered (case (.nextInt rng 3)
                      0 (let [f (add :fork [] [settled])]
                          (emit! instructions f :signal [0] [f]))
                      1 (let [i (add :instantiate [p] [p settled])
                              touched (emit! instructions i :signal [0] [])]
                          (emit! instructions i :release-world [] [touched]))
                      2 (let [i (add :instantiate [p] [p settled])
                              act (emit! instructions i :activate [y] [])]
                          (emit! instructions i :release-world [] [act])))
            again (add :observe [c] [c entered])
            dl (add :deliver [d x] [d again])
            r (add :resume [p y] [p dl])
            done (read! c [x [:k y]] r)]
        (add :unobserve [again] [again done]))

      ;; a host fork F holds all three and is released by an instruction; the cleanup wait finishes after
      ;; T21, so F's finalizer completes and F completes
      :wind-down
      (let [f (add :fork [] [])
            in (fn [op args needs] (emit! instructions f op args (conj (set needs) f)))
            target (in :fork [] [])
            fin (in :scoped-cleanup-task [target x] [target])
            g (in :deferred [] [])
            c (in :comp-scope [g] [g])
            oc (in :observe [c] [c])
            ;; the publishing run: the savepoint cycle's, or a plain task of F's root scope (its run scope is in
            ;; the root's subtree: abandoned just before the release, the run is done, not retired, when T21 runs)
            plain? (.nextBoolean rng)
            k (if plain? (in :publish [x] []) (in :savepoint-cycle [] []))
            ok (if plain? k (in :observe [k] [k]))
            parked (in :fence [] [oc ok fin])
            p (in :publication [k] [k parked])
            let-go (if (and (not plain?) (.nextBoolean rng)) (in :unobserve [ok] [ok p]) p)
            ;; S7/S9 before the release: the parked run is cancelled (`[:cancel r]`); an abandoned publication
            ;; keeps its basis (an instance of it, released unborn), a disposed one drops it
            pre (case (.nextInt rng 4)
                  0 let-go
                  1 (in :abandon [p] [p let-go])
                  2 (let [d (in :dispose [p] [p let-go])] (in :instantiate-disposed [p] [p d]))
                  3 (let [ab (in :abandon [p] [p let-go])
                          i (in :instantiate [p] [p ab])
                          touched (emit! instructions i :signal [0] [])]
                      (emit! instructions i :release-world [] [touched])))
            ;; optionally a task cancelled just before the release: T21 may find its run done and in cleanup but not
            ;; yet in its finally clause (kept by the `done` half of `wind-kept`: its run scope stays open)
            pre (if (.nextBoolean rng)
                  (let [d2 (in :deferred [] [])
                        ft (in :finally-task [d2] [d2])
                        fp (in :fence [] [ft pre])]
                    (in :cancel [ft] [ft fp]))
                  pre)
            released (in :release-world [] [pre])
            ;; after it (racing T21, or after its commit): S2/S7 of the ended publication change nothing, and
            ;; disposing it drops the basis
            ;; from the root's host (F is released: no host turn there); the publication's world stays F
            settled (if (.nextBoolean rng) (add :fence [] [released]) released)
            post (case (.nextInt rng 4)
                   0 settled
                   1 (add :abandon [p] [p settled])
                   2 (add :resume [p x] [p settled])
                   3 (let [d (add :dispose [p] [p settled])] (add :instantiate-disposed [p] [p d])))]
        (add :finish-cleanup [fin y] [fin post]))

      ;; the second shape's instance (K1's publication) is activated first:
      ;; C, K2 and T are garbage there and go before K1 resumes
      :savepoint-cycle-instance
      (let [g (add :deferred [] [])
            c (add :savepoint-cycle2 [g] [g])
            oc (add :observe [c] [c])
            parked (add :fence [] [oc])
            u (add :unobserve [oc] [oc parked])
            d (add :deliver [g x] [g u])
            both (add :fence [] [d])
            p (add :publication [c] [c both])
            i (add :instantiate [p] [p])
            act (emit! instructions i :activate [y] [])
            gone (emit! instructions i :release-world [] [act])
            again (add :observe [c] [c gone])
            r (add :resume [p y] [p again])
            done (read! c [:k1 y] r)]
        (add :unobserve [again] [again done]))

      :savepoint-cycle
      (if (.nextBoolean rng)
        (let [g (add :deferred [] [])
              c (add :savepoint-cycle2 [g] [g])
              oc (add :observe [c] [c])
              parked (add :fence [] [oc])
              u (add :unobserve [oc] [oc parked])
              d (add :deliver [g x] [g u])
              both (add :fence [] [d])
              p (add :publication [c] [c both])
              i (add :instantiate [p] [p])
              touched (emit! instructions i :signal [0] [])
              gone (emit! instructions i :release-world [] [touched])
              again (add :observe [c] [c gone])
              r (add :resume [p y] [p again])
              done (read! c [:k1 y] r)]
          (add :unobserve [again] [again done]))
        (let [c (add :savepoint-cycle [] [])
              oc (add :observe [c] [c])
              parked (add :fence [] [oc])
              p (add :publication [c] [c parked])
              u (add :unobserve [oc] [oc p])
              settled (add :fence [] [u])
              before (if (.nextBoolean rng)
                       (let [i (add :instantiate [p] [p settled])
                             touched (emit! instructions i :signal [0] [])]
                         (emit! instructions i :release-world [] [touched]))
                       settled)
              again (add :observe [c] [c before])
              r (add :resume [p x] [p again])
              done (read! c [:k x] r)]
          (add :unobserve [again] [again done]))))))

;; Cross-family operations (§8.1 handle lineage, Z#74): `a` and `b` are the roots of two families whose world
;; and row ids collide, `aligned` their first signals (same row id, values `aligned-values`). A's mergeable fork
;; F changes A's signal and is sealed; then each host operation of a world of B that names an object of A is
;; refused (driver `cross-refusals`) without a commit in any world, a task of B whose body uses A's signal
;; fails :lineage, and B's detach of its own computation-owned task to A's root scope is a refused item of B's
;; log; the same detach of a scope-owned task to B's root scope is accepted (the control; the discriminating
;; foreign detach of a scope-owned task is a host test, multi-world-boundary-test, since a journal names the
;; scope by its id only). Both aligned signals keep their values. Then A merges F.
(def aligned-values {:root 1001 :root-b 2002})

(defn- cross-fragment! [instructions ^Random rng a b aligned]
  (let [x (.nextInt rng 30)
        y (+ x 1 (.nextInt rng 30))
        in-a (partial emit! instructions a)
        in-b (partial emit! instructions b)
        s (in-a :signal [x] [])
        c (in-a :track [s] [s])
        f (in-a :fork [] [s])
        changed (emit! instructions f :write [s y] [s f])
        sealed (emit! instructions f :seal [] [changed])
        ;; B's own target for the B-side worlds: a host fork of B
        bf (in-b :fork [] [])
        gate (in-b :deferred [] [])
        owner (in-b :task-owner [gate] [gate])
        stop (in-b :observe [owner] [owner])
        started (in-b :read [owner #{[:ok :owner]}] [owner stop])
        scoped (in-b :inner-task [gate] [gate])
        where (fn [] (if (.nextBoolean rng) b bf))
        ;; [kind object the world operated on, its needs]
        ops (mapv (fn [[kind k operand needs]]
                    (emit! instructions (where) :cross [kind k operand] (conj needs sealed bf)))
                  (let [l (java.util.ArrayList. ^java.util.Collection
                           [[:in-world s a [s]] [:in-world (aligned a) a []] [:resolve-ref c a [c]]
                            [:merge f f [f]] [:transfer f f [f]] [:fork-owner a a []] [:close-world f f [f]]
                            [:cleanup-operation f f [f]]])]
                    (java.util.Collections/shuffle l rng)
                    (vec l)))
        detached (in-b :cross [:detach owner a] [owner started])
        control (in-b :detach-local [scoped] [scoped detached])
        bodies (mapv (fn [[kind k]]
                       (let [w (where)
                             t (emit! instructions w :cross-body [kind k] [k bf])]
                         (emit! instructions w :read [t #{[:ok :lineage]}] [t bf])))
                     [[:write s] [:write (aligned a)] [:track s] [:await c]])
        kept [(in-a :read [(aligned a) #{[:ok (aligned-values a)]}] bodies)
              (in-b :read [(aligned b) #{[:ok (aligned-values b)]}] bodies)]
        merged (in-a :merge [f] (into [sealed] (concat ops bodies kept)))]
    (in-a :read-merged [s merged #{[:ok x]} #{[:ok y]}] [s merged])
    (in-b :unobserve [stop] [stop detached])
    (in-b :deliver [gate x] [gate detached control])))

(defn- families-prefix!
  "Before the fragments of `generate-families`: each root's first signal (the aligned pair, checked to share
   its row id), then a guaranteed-positive merge: A's fork G, made while nothing runs in A (quiescent),
   writes and is sealed; B's merge of G is refused (:lineage); A's merge of G must be accepted. Returns the
   aligned signals by root."
  [instructions]
  (let [add (partial emit! instructions :root)
        pa (add :signal [(aligned-values :root)] [])
        pb (emit! instructions :root-b :signal [(aligned-values :root-b)] [])
        _ (add :aligned [pa pb] [pa pb])
        q (add :signal [7] [])
        ;; a task done before the fork, its handle kept: a retired task the child's registry retains
        d (add :deferred [] [])
        k (add :task [d] [d])
        given (add :deliver [d 5] [k])
        done (add :read [k #{[:ok 5]}] [k given])
        g (add :fork [] [q done])
        retained (add :retained-task [g k] [g k])
        written (emit! instructions g :write [q 8] [q retained])
        sealed (emit! instructions g :seal [] [written])
        refused (emit! instructions :root-b :cross [:merge g g] [g sealed])
        merged (add :merge [g :required] [sealed refused])
        _ (add :read [q #{[:ok 8]}] [q merged])
        ;; a busy child: H inherits a parked task's run, so its merge is refused
        d2 (add :deferred [] [merged])
        k2 (add :task [d2] [d2])
        parked (add :fence [] [k2])
        h (add :fork [] [q parked])
        h-written (emit! instructions h :write [q 9] [q h])
        h-sealed (emit! instructions h :seal [] [h-written])
        busy (add :merge [h] [h-sealed])
        _ (add :read [q #{[:ok 8]}] [q busy])]
    (add :deliver [d2 6] [k2 busy])
    {:root pa :root-b pb}))

(defn- mixed-seed [seed index]
  (unchecked-add (long seed) (unchecked-multiply -7046029254386353131 (long index))))

(defn generate
  "Program `index` of `seed`, drawn from `pool` (default `fragments`)."
  ([seed index size] (generate seed index size fragments))
  ([seed index size pool]
   (let [rng (Random. (mixed-seed seed index))
         instructions (volatile! [])
         kinds (vec (repeatedly (inc (.nextInt rng size)) #(choose rng pool)))
         ;; [kind first-id end-id] per fragment, for execution coverage
         spans (mapv (fn [kind]
                       (let [start (count @instructions)]
                         (fragment! instructions rng size kind :root)
                         [kind start (count @instructions)]))
                     kinds)]
     {:fragments kinds :instructions @instructions :spans spans})))

(def family-roots [:root :root-b])

(defn generate-families
  "Program `index` of `seed` over two root families (`family-roots`) whose world and row ids collide: first
   `families-prefix!` (the aligned signal pair and a guaranteed-positive merge after a foreign refusal), then
   each family's fragments from `pool`, and with probability 1/2 a transfer fragment, then one or two
   cross-family fragments, interleaved at random. A family runs its fragments one after another, as
   `generate` does, unless `within?`: then every fragment is interleaved with every other (each keeps
   its own order)."
  [seed index size pool within?]
  (let [rng (Random. (mixed-seed (bit-xor seed 1640531527) index))
        instructions (volatile! [])
        aligned (families-prefix! instructions)
        prefix (count @instructions)
        lane (fn [kind root]
               (let [start (count @instructions)]
                 (if (= :cross kind)
                   (let [[a b] (if (.nextBoolean rng) family-roots (reverse family-roots))]
                     (cross-fragment! instructions rng a b aligned))
                   (fragment! instructions rng size kind root))
                 [kind start (count @instructions) root]))
        spans (into []
                    (concat
                     (for [root family-roots
                           kind (cond-> (vec (repeatedly (inc (.nextInt rng size)) #(choose rng pool)))
                                  (.nextBoolean rng) (conj :transfer))]
                       (lane kind root))
                     (repeatedly (inc (.nextInt rng 2)) #(lane :cross :cross))))
        ;; random merge of the fragments' instruction sequences: needs only name earlier ids of
        ;; the same fragment, so each fragment's order suffices. A fragment that reads a publication takes
        ;; its world's latest one (driver `:publication`), so the publishing fragments of one family do not
        ;; overlap: each starts once the one before it is done
        by-id @instructions
        lanes (mapv (fn [[_ start end root]]
                      {:ids (range start end) :root root
                       :pub? (some #(= :publication (:op (by-id %))) (range start end))})
                    spans)
        ;; without `within?`, one lane per family (its fragments in order) and one per cross fragment
        lanes (if within?
                lanes
                (into [] (map (fn [ls] (reduce (fn [a l] (-> a (update :ids concat (:ids l)) (update :pub? #(or % (:pub? l)))))
                                               (assoc (first ls) :ids [] :pub? false) ls)))
                      (partition-by :root lanes)))
        order (loop [lanes lanes out (subvec by-id 0 prefix)]
                (let [ready (filterv (fn [i]
                                       (let [{:keys [ids root pub?]} (lanes i)]
                                         (and (seq ids)
                                              (not (and pub? (some (fn [j] (let [l (lanes j)]
                                                                             (and (:pub? l) (= root (:root l)) (seq (:ids l)))))
                                                                   (range i)))))))
                                     (range (count lanes)))]
                  (if (empty? ready)
                    out
                    (let [i (ready (.nextInt rng (count ready)))
                          [id & more] (:ids (lanes i))
                          ;; a `(fork)` effect and the instruction that takes its child world run back to back:
                          ;; a host fork between them would copy the task before its fork commits, and that
                          ;; copy would make a world no instruction names
                          n (if (= :fork-effect (:op (by-id id))) 2 1)]
                      (recur (update-in lanes [i :ids] #(drop n %))
                             (into out (map by-id) (cons id (take (dec n) more))))))))]
    {:fragments (mapv first spans) :instructions order :spans spans :roots family-roots}))

(defn schedules [seed index size]
  (let [rng (Random. (mixed-seed (bit-xor seed 3266489917) index))]
    (mapv (fn [opts]
            (assoc opts :choices (vec (repeatedly (* 16 size) #(.nextInt rng 65536)))))
          [{:inline? true :budget 64}
           {:inline? false :budget (inc (.nextInt rng 3))}
           {:inline? false :budget 64 :slice-ms 1 :ticks-per-read (choose rng [250000 500000 1000000])}])))

(defn- z66b-sample []
  ;; Same host sequence as gen/samples-z66b.clj, with controlled turns in place
  ;; of its blocking JVM calls.
  (let [instructions (volatile! [])
        add (partial emit! instructions :root)
        target (add :fork [] [])
        native (emit! instructions target :fork [] [target])
        held (emit! instructions target :cleanup-task [native nil] [native])
        parent (add :close-task [target nil] [held])
        copy (add :fork [] [parent])
        joined (add :watch-join [parent] [copy])
        cancel (add :cancel [parent] [joined])
        read-copy (emit! instructions copy :read [parent #{[:error :forked]}] [cancel])
        complete (add :finish-cleanup [held nil] [read-copy])]
    (add :join-count [joined 1] [complete])
    {:fragments [:sample-z66b] :instructions @instructions}))

(defn -main
  "Print portable program/schedule pairs for the Node recorder."
  [arg]
  (let [{:keys [seed offset size samples? pool] n :count :as opts}
        (merge {:seed 20261129 :offset 0 :size 4 :count 32} (edn/read-string arg))
        pool (or (:fragments opts)
                 (case pool nil fragments :cycle cycle-fragments :savepoint savepoint-fragments :router router-fragments))]
    (prn (vec (if samples?
                (for [program (cons (z66b-sample)
                                    (for [kind [:cycle :world-close :close-reservation :vanished-key :reshaped-reads
                                                :interrupted :redispatch-chain :stale-adoption :stale-result :rerun]
                                          :let [instructions (volatile! [])]]
                                      (do (fragment! instructions (Random. seed) size kind :root)
                                          {:fragments [kind] :instructions @instructions})))
                      schedule (schedules seed offset size)]
                  {:program program :schedule schedule})
                (for [i (range offset (+ offset n)) schedule (schedules seed i size)]
                  {:program (generate seed i size pool) :schedule schedule}))))))

(defn without-instructions
  "Remove the requested commands and the commands that depend on their effects."
  [program ids]
  (assoc program :instructions
         (second
          (reduce (fn [[removed kept] {:keys [id needs] :as instruction}]
                    (if (or (removed id) (some removed needs))
                      [(conj removed id) kept]
                      [removed (conj kept instruction)]))
                  [ids []] (:instructions program)))))
