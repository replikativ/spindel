(ns spindel.oracle.generated.program
  "Seeded EDN programs. Instruction ids also name the results they produce."
  (:require [clojure.edn :as edn])
  (:import [java.util Random]))

(defn- choose [^Random rng xs] (nth xs (.nextInt rng (count xs))))
(def fragments
  [:reactive :all :any :scope :cancel :keyed :fork :savepoint :refusal :cleanup :cycle
   :world-close :close-reservation :rerun :vanished-key :reshaped-reads :interrupted
   :redispatch-chain :stale-adoption :stale-result])

;; Fragments of the retention-cycle gap (.internal/cycles/design.md). The
;; default pool (CI's smoke runs) leaves them out: on the engine as built the
;; unreachable cycles diverge from the model, which demotes them (spec
;; §3.2-3.3), while the engine's reference counts keep them. The others are
;; cycles a root still reaches by a path the counts do not see; they pass
;; today and guard a cycle mechanism against demoting live rows. Request them
;; with the gate's `:fragments` option, e.g. '{:fragments [:creator-cycle]}'.
;;   :creator-cycle       a creation that depends on its creator: direct,
;;                        through a sibling, or nested; adopted or released
;;                        by a re-run (unreachable once let go)
;;   :creator-task-cycle  one or two tasks awaiting their creator, optionally
;;                        inside finally regions (unreachable once let go)
;;   :scope-cycle         a task of C's task awaits C; held by an open explicit
;;                        scope or a host-awaited sibling task (live), or by
;;                        nothing (unreachable)
;;   :dup-member          a task awaits (await-all [K K]) of its creator K;
;;                        live while K's creator holds K, unreachable after
;;   :savepoint-cycle     held by a pending publication (root 6), and in an
;;                        instance by its pending activation (root 5) (live)
(def gap-fragments [:creator-cycle :creator-task-cycle :scope-cycle :dup-member :savepoint-cycle])

(defn- emit! [instructions world op args needs]
  (let [id (count @instructions)]
    (vswap! instructions conj {:id id :world world :op op :args args
                               :needs (into (if (number? world) #{world} #{}) needs)})
    id))

(defn- fragment! [instructions ^Random rng size kind]
  (let [n (inc (.nextInt rng (min 4 size)))
        x (.nextInt rng 30)
        y (+ x 1 (.nextInt rng 30))
        add (partial emit! instructions :root)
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
            chain (reductions (fn [p _] (emit! instructions p :fork [] [s])) :root (range n))
            [parent child] (take-last 2 chain)
            changes (emit! instructions child :write [s y] [s])
            check (emit! instructions parent :read [s #{[:ok x]}] [s changes])
            cs (emit! instructions child :read [s #{[:ok y]}] [s changes])]
        (if (.nextBoolean rng)
          (let [seal (emit! instructions child :seal [] [cs])
                merge-result (emit! instructions parent :merge [child] [seal check])]
            (emit! instructions parent :read [s #{[:ok y]}] [s merge-result]))
          (emit! instructions child :release-world [] [cs])))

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

      ;; C tracks s and creates a computation that depends on C: directly
      ;; (K awaits C), through a sibling (K awaits D, D awaits C, both created
      ;; by C) or through a nested creation (C creates D, D creates K and awaits
      ;; it, K awaits C). With `stop`, C creates it only while s holds x, so the
      ;; write's re-run releases it from C's adoption basis; otherwise the re-run
      ;; adopts it. Both are observed, then let go in either order; C is read
      ;; again, and after a second write (a re-run of the demoted C).
      :creator-cycle
      (let [s (add :signal [x] [])
            shape (choose rng [:direct :sibling :nested])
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

      ;; C creates task K and awaits it; K spawns T, which awaits C, and parks at
      ;; a savepoint. C is let go while the publication is pending, which keeps
      ;; the cycle live (root 6). Optionally an instance is made and written
      ;; while unborn (its pending activation keeps the cycle, root 5), then
      ;; released unborn. C is observed again: its run must still be the parked
      ;; one, so resuming the publication completes C. (Resumed or activated
      ;; while nothing else holds the cycle, the run would be garbage, §3.3.)
      :savepoint-cycle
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
        (add :unobserve [again] [again done])))))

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
                         (fragment! instructions rng size kind)
                         [kind start (count @instructions)]))
                     kinds)]
     {:fragments kinds :instructions @instructions :spans spans})))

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
  (let [{:keys [seed offset size samples?] n :count}
        (merge {:seed 20261129 :offset 0 :size 4 :count 32} (edn/read-string arg))]
    (prn (vec (if samples?
                (for [program (cons (z66b-sample)
                                    (for [kind [:cycle :world-close :close-reservation :vanished-key :reshaped-reads
                                                :interrupted :redispatch-chain :stale-adoption :stale-result :rerun]
                                          :let [instructions (volatile! [])]]
                                      (do (fragment! instructions (Random. seed) size kind)
                                          {:fragments [kind] :instructions @instructions})))
                      schedule (schedules seed offset size)]
                  {:program program :schedule schedule})
                (for [i (range offset (+ offset n)) schedule (schedules seed i size)]
                  {:program (generate seed i size) :schedule schedule}))))))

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
