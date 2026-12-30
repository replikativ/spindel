(ns org.replikativ.spindel.stores.fake-store
  "A store in memory that knows what is protected. A version is a number, its content
   a set. `collect!` removes what no branch has in its history. `at` is called at
   each point where something else can happen, and can throw."
  (:require [org.replikativ.spindel.stores.store :as store]))

(defn- history [{:keys [parents]} version] (into #{} (take-while some? (iterate parents version))))
(defn- reachable [{:keys [branches] :as s}] (into #{} (mapcat #(history s %)) (vals branches)))

(defn- new-version [s branch content]
  (let [v (:next s) parent (get-in s [:branches branch])]
    (-> s (update :next inc) (assoc-in [:branches branch] v)
        (cond-> parent (assoc-in [:parents v] parent)) (assoc-in [:content v] content))))

(defrecord FakeStore [id state at]
  store/Store
  (-identity [_] [:fake id])
  (-head [_] (at :head) (get-in @state [:branches "main"]))
  (-view [_ version f]
    (at :view)
    (let [content (or (get-in @state [:content version]) (throw (store/gone version)))
          value (f content)]
      (at :viewed)
      value))
  (-attempt! [this root base f]
    (store/-branch! this root base)
    (store/-write! this root f))
  (-remove! [_ branches]
    (doseq [b branches] (at :remove) (swap! state update :branches dissoc b))
    (at :removed))
  (-branches [_] (keys (:branches @state)))

  store/Retainable
  (-retain! [this branch version]
    (store/-branch! this branch version)
    nil)

  store/ConditionalPublication
  (-can-publish? [_] true)
  (-includes? [_ head version] (contains? (history @state head) version))
  (-publish! [_ expected prepared]
    (at :publish)
    (let [[old _] (swap-vals! state
                              (fn [s]
                                (if (= expected (get-in s [:branches "main"]))
                                  (assoc-in s [:branches "main"] prepared)
                                  s)))]
      (at :published)
      (if (= expected (get-in old [:branches "main"])) prepared ::store/stale-head)))

  store/PrivateBranches
  (-branch! [_ branch version]
    (at :branch)
    (when-not (get-in @state [:content version]) (throw (store/gone version)))
    (when (get-in @state [:branches branch]) (throw (ex-info "The branch exists" {:type ::exists})))
    (swap! state assoc-in [:branches branch] version)
    (at :branched))
  (-write! [_ branch f]
    (at :write)
    (let [handle (atom (get-in @state [:content (get-in @state [:branches branch])]))
          value (f handle)]
      (at :writing)
      (when-not (get-in @state [:branches branch]) (throw (ex-info "The branch was removed under a write" {:type ::removed})))
      (let [version (get-in (swap! state new-version branch @handle) [:branches branch])]
        (at :written)
        [version value]))))

(defn fake-store
  ([id] (fake-store id (fn [_])))
  ([id at] (->FakeStore id (atom (-> {:next (inc (* 1000000 (hash id))) :branches {} :parents {} :content {}} (new-version "main" #{}))) at)))

(defn app-write! "The application writes the canonical branch itself." [s x]
  (swap! (:state s) (fn [st] (new-version st "main" (conj (get-in st [:content (get-in st [:branches "main"])]) x)))))
(defn content [s version] (get-in @(:state s) [:content version]))
(defn protected? [s version] (contains? (reachable @(:state s)) version))
(defn private-branches [s] (disj (set (store/-branches s)) "main"))
(defn collect! [s] (swap! (:state s) (fn [st] (update st :content select-keys (reachable st)))))
