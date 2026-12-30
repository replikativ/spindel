(ns org.replikativ.spindel.stores.query-model
  "Pure V1–V6 oracle for a report depending on several entries. Each input
   [version answer] gives the observable result of reading that checkpoint.
   Tickets identify outstanding physical reads independently of the world
   that issued them. No assumptions about engine edges or restart strategy.")

(def empty-world {:entries {} :next-id 0 :answers []})

(defn commit
  "An entire successful installation. Omit failures and unchanged refreshes."
  [w inputs]
  (reduce-kv (fn [w sid [version answer]]
               (let [id (inc (:next-id w))]
                 (-> w (assoc :next-id id)
                     (assoc-in [:entries sid] {:id id :version version :answer answer}))))
             w inputs))

(defn fork
  "The cut copies the entries. Inherited pending reads need fresh tickets."
  ([w] (fork w #{}))
  ([w exclude]
   (assert (every? #(contains? (:entries w) %) exclude))
   (-> w (update :entries #(apply dissoc % exclude)) (assoc :pending {} :answers []))))

(defn read-entry [w ticket sid]
  (let [entry (get-in w [:entries sid])]
    (assert entry)
    (assoc-in w [:pending ticket sid] entry)))

(defn complete
  "Only a complete, still-current read can be observed. Return values can be
   equal for two distinct accepted attempts."
  ([w ticket] (complete w ticket :id))
  ([w ticket key-fn]
   (let [reads (get-in w [:pending ticket])]
     (cond-> (update w :pending dissoc ticket)
       (and (seq reads)
            (every? (fn [[sid entry]] (= (key-fn entry) (key-fn (get-in w [:entries sid])))) reads))
       (update :answers conj (update-vals reads :answer))))))

(defn report [w ticket sids]
  (complete (reduce #(read-entry %1 ticket %2) w sids) ticket))
