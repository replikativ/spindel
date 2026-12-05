(ns examples.multiverse-browser
  (:require [multiverse.maze :as maze]
            [org.replikativ.spindel.core :as s]))

(defn- element [id] (.getElementById js/document id))
(defn- text! [id value] (set! (.-textContent (element id)) value))
(defn- disable! [id value] (set! (.-disabled (element id)) (boolean value)))
(defn- frame! [f] (js/requestAnimationFrame (fn [_] (f))))

(def cell-size 36)
(def batch-size 1024)

(defn- draw-route! [ctx route color width]
  (set! (.-strokeStyle ctx) color)
  (set! (.-lineWidth ctx) width)
  (set! (.-lineCap ctx) "round")
  (set! (.-lineJoin ctx) "round")
  (.beginPath ctx)
  (doseq [[i [x y]] (map-indexed vector route)]
    (let [px (* cell-size (+ x 0.5))
          py (* cell-size (+ y 0.5))]
      (if (zero? i) (.moveTo ctx px py) (.lineTo ctx px py))))
  (.stroke ctx))

(defn- draw! [{:keys [rules winner routes]}]
  (let [canvas (element "maze")
        ctx (.getContext canvas "2d")]
    (doseq [y (range (count maze/board))
            x (range (count (first maze/board)))
            :let [cell [x y]
                  c (maze/tile cell)
                  px (* cell-size x)
                  py (* cell-size y)]]
      (set! (.-fillStyle ctx) (if (= c \#) "#182a36" "#091720"))
      (.fillRect ctx px py (dec cell-size) (dec cell-size))
      (when-let [label (cond (= cell maze/start) "S"
                             (= cell maze/exit) "EXIT"
                             (maze/gate-tiles c) (str c (nth rules (maze/gate-index c))))]
        (set! (.-fillStyle ctx) (if (maze/gate-tiles c) "#dcb484" "#eefaf8"))
        (set! (.-font ctx) "bold 11px monospace")
        (.fillText ctx label (+ px 6) (+ py 13))))
    (doseq [route routes]
      (draw-route! ctx route "rgba(161, 167, 252, 0.22)" 3))
    (when winner
      (draw-route! ctx (:route winner) "#66f3c4" 4))))

(defn- render! [{:keys [rules winner tested live phase seed base-route snapshot-ok? verdict] :as state}]
  (draw! state)
  (text! "seed" (str "Seed " seed))
  (text! "tested" (str tested " / " batch-size))
  (text! "live" live)
  (text! "best" (if winner (str (:turns winner) " turns") "—"))
  (text! "baseline" (str (:turns base-route) " turns"))
  (text! "gate" (str "Gate B opens at phase " (nth rules 1) " of 5"))
  (text! "status" (or verdict
                      (case phase
                        :forking "Taking snapshots…"
                        :running (if snapshot-ok? "The futures kept their original gate schedule." "Exploring candidate gate schedules…")
                        :ready "One candidate is still open for adoption."
                        :idle "Start a batch, then change Gate B while it runs.")))
  (disable! "run" (#{:forking :running} phase))
  (disable! "edit" (= :forking phase))
  (disable! "adopt" (not (and (= :ready phase) winner))))

(defn- close-child! [state world]
  (s/on-complete world #(swap! state update :live dec))
  (s/discard! world))

(defn- show-drain! [state]
  (let [live (:live @state)]
    (text! "live" live)
    (when (and (= :ready (:phase @state)) (> live 1))
      (frame! #(show-drain! state)))))

(defn- evaluate-frame! [state]
  (let [{:keys [children cursor seed winner routes]} @state
        deadline (+ (.now js/performance) 7)
        [end best paths]
        (loop [i cursor best winner paths routes]
          (if (or (= i batch-size) (and (> i cursor) (>= (.now js/performance) deadline)))
            [i best paths]
            (let [child (nth children i)
                  result (assoc (maze/evaluate! child (maze/schedule seed (inc i))) :child child)]
              (if (or (nil? best) (< (:turns result) (:turns best)))
                (do (when best (close-child! state (get-in best [:child :world])))
                    (recur (inc i) result (vec (take-last 14 (conj paths (:route result))))))
                (do (close-child! state (:world child))
                    (recur (inc i) best
                           (if (zero? (mod i 37))
                             (vec (take-last 14 (conj paths (:route result))))
                             paths)))))))
        more? (< end batch-size)]
    (swap! state assoc :winner best :routes paths :cursor end :tested end
           :phase (if more? :running :ready))
    (when-not more? (swap! state dissoc :children))
    (render! @state)
    (frame! (if more? #(evaluate-frame! state) #(show-drain! state)))))

(defn- fork-frame! [state]
  (let [{:keys [parent signals children]} @state
        n (min 128 (- batch-size (count children)))
        forks (mapv (fn [_] (maze/fork-candidate parent signals)) (range n))
        more? (< (+ (count children) n) batch-size)]
    (swap! state #(-> %
                      (update :children into forks)
                      (update :live + n)
                      (assoc :phase (if more? :forking :running))))
    (render! @state)
    (frame! (if more? #(fork-frame! state) #(evaluate-frame! state)))))

(defn- start-batch! [state]
  (when-let [world (get-in @state [:winner :child :world])]
    (close-child! state world))
  (swap! state #(assoc % :cursor 0 :tested 0 :children [] :routes [] :winner nil
                       :snapshot-basis (:rules %) :snapshot-ok? false :verdict nil :phase :forking))
  (fork-frame! state))

(defn- edit! [state]
  (let [{:keys [signals rules snapshot-basis children cursor phase]} @state
        revised (update rules 1 #(mod (inc %) maze/period))]
    (s/write! (nth signals 1) (nth revised 1))
    (swap! state assoc :rules revised :base-route (maze/shortest-route revised)
           :snapshot-ok? (and (= :running phase)
                              (= snapshot-basis (maze/read-phases (:signals (nth children cursor)))))
           :verdict nil)
    (render! @state)))

(defn- adopt! [state]
  (let [{:keys [parent signals winner]} @state
        world (get-in winner [:child :world])
        accepted? (maze/publish! parent (:child winner))
        rules (maze/read-phases signals)]
    (s/on-complete world #(do (swap! state update :live dec) (render! @state)))
    (when-not accepted? (s/discard! world))
    (swap! state assoc :winner (dissoc winner :child) :phase :idle :rules rules
           :base-route (maze/shortest-route rules)
           :verdict (if accepted?
                      "Adopted the winning gate schedule."
                      "Merge refused: the parent and winner edited the same gate."))
    (render! @state)))

(defn init []
  (let [raw (.get (js/URLSearchParams. (.-search js/location)) "seed")
        seed (if (and raw (re-matches #"[0-9]{1,9}" raw)) (js/Number raw) 42)
        parent (s/world)
        rules (maze/schedule seed 0)
        state (atom {:seed seed :parent parent :signals (maze/model parent rules) :rules rules
                     :base-route (maze/shortest-route rules) :tested 0 :live 0 :phase :idle})]
    (.addEventListener (element "run") "click" #(start-batch! state))
    (.addEventListener (element "edit") "click" #(edit! state))
    (.addEventListener (element "adopt") "click" #(adopt! state))
    (.addEventListener js/window "pagehide" #(when-not (.-persisted %) (s/release-world! parent)))
    (render! @state)))
