(ns ^:no-doc org.replikativ.spindel.impl.lifetime
  "Detached weak lifetime metadata. No operation enters a world or calls user code."
  (:require [org.replikativ.spindel.impl.host :as hs]))

;; Weak registries and watch capsule memberships share this lock. Ownership
;; paths and cleanup joins use the family lock. Neither takes a world gate.
(defonce ^:private monitor #?(:clj (Object.) :cljs (js-obj)))
(defn ^:no-doc locked [f] #?(:clj (locking monitor (f)) :cljs (f)))
(defonce ^:private next-id (atom 0))
(defn- fresh-id [] (swap! next-id inc))

(defrecord ^:no-doc Family [worlds generation joins ownership-lock rank])
#?(:clj (doseq [v [#'->Family #'map->Family]] (alter-meta! v assoc :no-doc true)))
;; Families in creation order: with a world's ID, the total order in which a
;; thread acquires the gates of a two-world operation (spec H2).
(defonce ^:private family-seq (atom 0))
;; `callbacks`: a volatile, private storage with no validator or watch,
;; replaced only under the monitor (the engine's `install!`, `clear-index!`).
(defrecord ^:no-doc Capsule [callbacks owners])
#?(:clj (doseq [v [#'->Capsule #'map->Capsule]] (alter-meta! v assoc :no-doc true)))
(defrecord ^:no-doc Owner [id capsules weak-capsules])
#?(:clj (doseq [v [#'->Owner #'map->Owner]] (alter-meta! v assoc :no-doc true)))

(defn ^:no-doc family []
  (->Family (hs/vmap) (atom 0) (atom {}) #?(:clj (Object.) :cljs nil) (swap! family-seq inc)))

(defn ^:no-doc with-ownership
  "Order changes to ownership paths and cleanup joins within a family."
  [family f]
  #?(:clj (locking (:ownership-lock family) (f)) :cljs (f)))
(defn ^:no-doc index [] (hs/vmap))
(defn ^:no-doc generation [family] @(:generation family))

(defn- remove-exact! [m k entry]
  (when (identical? entry (hs/mget m k)) (hs/mdel! m k)))

(defn- forget-owner! [id weak-capsules]
  (locked #(do (doseq [[_ wc] (hs/mentries weak-capsules)]
                 (when-let [c (hs/deref-weak wc)] (hs/mdel! (:owners c) id)))
               (hs/mclear! weak-capsules))))

(defn ^:no-doc owner []
  (let [id (fresh-id) weak-capsules (hs/vmap)
        o (->Owner id (hs/vmap) weak-capsules)]
    ;; The cleaning action sees only WEAK capsule memberships, never the
    ;; owner's strong capsule map (which can lead back through a callback).
    (hs/on-collect! o #(forget-owner! id weak-capsules))
    o))

(defn- capsule [idx id]
  (let [c (->Capsule (volatile! {}) (hs/vmap))
        wc (hs/weak c)]
    (hs/on-collect! c #(locked (fn [] (remove-exact! idx id wc))))
    [c wc]))

(defn ^:no-doc source-token!
  "Share the canonical source capsule (watch callbacks only: it carries no
   allowance). Attach it to the Handle cell BEFORE publishing its weak
   entry. No row resolution or world gate is needed."
  [idx id ^objects cell]
  (locked #(if-let [c (some-> (hs/mget idx id) hs/deref-weak)]
             (do (aset cell 1 c) c)
             (let [[c wc] (capsule idx id)]
               (aset cell 1 c)
               (hs/mput! idx id wc)
               c))))

(defn ^:no-doc owned-token!
  "An atom, or a Handle accessing a foreign slice, strongly owns this
   world's canonical capsule. Membership in the capsule is weak."
  [idx world-id id o]
  (locked #(let [[c wc] (if-let [c (some-> (hs/mget idx id) hs/deref-weak)]
                          [c (hs/mget idx id)] (capsule idx id))]
             (hs/mput! (:capsules o) world-id c)
             (hs/mput! (:weak-capsules o) world-id wc)
             (hs/mput! (:owners c) (:id o) (hs/weak o))
             (hs/mput! idx id wc)
             c)))

(defn ^:no-doc callbacks [idx id]
  ;; Keep capsule live while snapshotting. No callbacks execute under monitor.
  (locked #(if-let [c (some-> (hs/mget idx id) hs/deref-weak)] @(:callbacks c) {})))

(defn ^:no-doc clear-index!
  "World death/terminal release: detach its capsules from EVERY surviving
   object owner by identity and clear their callbacks, including home tokens."
  [idx world-id]
  (locked #(do
             (doseq [[_ wc] (hs/mentries idx)]
               (when-let [c (hs/deref-weak wc)]
                 (vreset! (:callbacks c) {})
                 (doseq [[_ wo] (hs/mentries (:owners c))]
                   (when-let [o (hs/deref-weak wo)]
                     (when (identical? c (hs/mget (:capsules o) world-id))
                       (hs/mdel! (:capsules o) world-id)
                       (hs/mdel! (:weak-capsules o) world-id))))
                 (hs/mclear! (:owners c))))
             (hs/mclear! idx))))

(defn ^:no-doc unregister-world! [family id]
  (locked #(hs/mdel! (:worlds family) id)))

(defn ^:no-doc add-join!
  "Under the lifetime lock, index one local waiter by target. The reverse
   lookup lets T25 and collection remove it without searching other worlds."
  [joins world rid target weak-world]
  (swap! joins #(-> % (assoc-in [:waiters target [world rid]] weak-world)
                    (assoc-in [:targets world rid] target))))

(defn- remove-member [index group member]
  (if-let [remaining (not-empty (dissoc (get index group) member))]
    (assoc index group remaining)
    (dissoc index group)))

(defn ^:no-doc remove-join! [joins world rid]
  (when-let [target (get-in @joins [:targets world rid])]
    (swap! joins #(-> % (update :waiters remove-member target [world rid])
                      (update :targets remove-member world rid)))))

(defn- collection-action
  "The world's collection action, built in its own function: a JS closure
   shares its enclosing function's context, so one made in
   `register-world!` (where the world is a local) would keep it alive."
  [family idx id ww collected!]
  (fn []
    (clear-index! idx id)
    (locked #(remove-exact! (:worlds family) id ww))
    (with-ownership family
      #(let [joins (:joins family)]
         (doseq [rid (keys (get-in @joins [:targets id]))]
           (remove-join! joins id rid))))
    (when collected! (collected!))))

(defn ^:no-doc register-world!
  "O(1) insertion, after independent world metadata fields are initialized.
   The collection action is installed first, then the insertion publishes
   `w` (family maintenance can find it from then on), then the copied sweep
   generation is compared AFTER publishing registry membership. A throw
   before the insertion propagates: `w` is not published. With `failed!`,
   a throw after it (the sweep request) is a failure of the published world,
   passed to `(failed! t)`, and registration returns; `failed!` must not
   throw (a throw of it is dropped)."
  ([family w id idx copied-generation request!]
   (register-world! family w id idx copied-generation request! nil nil))
  ([family w id idx copied-generation request! collected!]
   (register-world! family w id idx copied-generation request! collected! nil))
  ([family w id idx copied-generation request! collected! failed!]
   (let [ww (hs/weak w) worlds (:worlds family)]
     ;; Exactly one world collection action. Detached index/world registry
     ;; hold only ids and weak refs, and this action does not reference w.
     ;; `collected!` (C1: the world's owner acknowledgement) must not either.
     ;; Installed before the insertion: a published world always has it (its
     ;; collection removes its entry and acknowledges its owner); before the
     ;; insertion its run removes nothing.
     (hs/on-collect! w (collection-action family idx id ww collected!))
     (locked #(hs/mput! worlds id ww))
     (try (when (< copied-generation (generation family)) (request! w))
          (catch #?(:clj Throwable :cljs :default) t
            (if failed!
              (try (failed! t) (catch #?(:clj Throwable :cljs :default) _ nil))
              (throw t))))
     nil)))

(defn ^:no-doc atom-collected!
  "Increment before snapshot, release the metadata lock before dereferencing
   worlds or scheduling maintenance. No append-only dead-id history."
  [family request!]
  (let [worlds (locked #(do (swap! (:generation family) inc)
                            (hs/mvals (:worlds family))))]
    (doseq [ww worlds] (when-let [w (hs/deref-weak ww)] (request! w)))))

(defn ^:no-doc clean-atom-on-collection! [a family request!]
  (let [wf (hs/weak family)]
    (hs/on-collect! a #(when-let [f (hs/deref-weak wf)] (atom-collected! f request!)))))

(defn ^:no-doc census [family idx o]
  (locked #(cond-> {:worlds (hs/msize (:worlds family)) :watch-index (hs/msize idx)}
             o (assoc :owner-capsules (hs/msize (:capsules o))
                      :owner-memberships (hs/msize (:weak-capsules o))))))
