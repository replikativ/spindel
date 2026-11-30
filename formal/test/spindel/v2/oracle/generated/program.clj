(ns spindel.v2.oracle.generated.program
  "Seeded EDN programs. Instruction ids also name the results they produce."
  (:import [java.util Random]))

(defn- choose [^Random rng xs] (nth xs (.nextInt rng (count xs))))
(def fragments [:reactive :all :any :scope :cancel :keyed :fork :savepoint :refusal :cleanup :cycle :world-close :cut-chain])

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

      :cut-chain
      (let [gate (add :deferred [] [])
            ready (add :signal [x] [])
            tick (add :signal [0] [])
            owners (mapv (fn [_] (add :task-owner [gate] [gate])) (range (inc n)))
            stops (mapv #(add :observe [%] [%]) owners)
            reader (add :chain-reader [owners ready tick] (concat owners stops [ready tick]))
            observe (add :observe [reader] [reader])
            first-read (read! reader [0 0] observe)
            released (mapv #(add :unobserve [%] [% first-read]) stops)
            changed (add :write [tick y] (cons tick released))
            last-read (read! reader [(count owners) y] changed)]
        (add :unobserve [observe] [observe last-read]))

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
            cancel (add :cancel [joining] [joining watch])
            observed (add :observer-value [watch [:error :cancelled]] [watch cancel])
            finish (add :finish-cleanup [held x] [held observed])]
        (emit! instructions copy :read [joining #{[:error :forked]}] [joining copy finish]))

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
        (add :read [c #{[:error :cycle]}] [c])))))

(defn- mixed-seed [seed index]
  (unchecked-add (long seed) (unchecked-multiply -7046029254386353131 (long index))))

(defn generate [seed index size]
  (let [rng (Random. (mixed-seed seed index))
        instructions (volatile! [])
        kinds (vec (repeatedly (inc (.nextInt rng size)) #(choose rng fragments)))]
    (doseq [kind kinds] (fragment! instructions rng size kind))
    {:fragments kinds :instructions @instructions}))

(defn schedules [seed index size]
  (let [rng (Random. (mixed-seed (bit-xor seed 3266489917) index))]
    (mapv (fn [opts]
            (assoc opts :choices (vec (repeatedly (* 16 size) #(.nextInt rng 65536)))))
          [{:inline? true :budget 64}
           {:inline? false :budget (inc (.nextInt rng 3))}
           {:inline? false :budget 64 :slice-ms 1 :ticks-per-read (choose rng [250000 500000 1000000])}])))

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
