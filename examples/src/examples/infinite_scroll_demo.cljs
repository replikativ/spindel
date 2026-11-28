(ns examples.infinite-scroll-demo
  (:require [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.dom.browser :as browser]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.v2.dom.render :as render]
            [org.replikativ.spindel.v2.incremental :as ic]
            [org.replikativ.spindel.incremental.interval :as iv]
            [examples.shared.logging-discharge :as logging]))

(def ^:const ITEM_HEIGHT 60)
(def ^:const VISIBLE_ITEMS 10)
(def ^:const OVERSCAN 2)
(def ^:const INITIAL_ITEMS 10000)

;; =============================================================================
;; State
;; =============================================================================

(def colors
  ["#e91e63" "#9c27b0" "#673ab7" "#3f51b5" "#2196f3"
   "#00bcd4" "#009688" "#4caf50" "#8bc34a" "#ff9800"])

(def first-names
  ["Alice" "Bob" "Charlie" "Diana" "Eve" "Frank" "Grace"
   "Henry" "Iris" "Jack" "Kate" "Liam" "Mia" "Noah"])

(def last-names
  ["Smith" "Johnson" "Williams" "Brown" "Jones" "Garcia"
   "Miller" "Davis" "Rodriguez" "Martinez" "Anderson"])

(defn generate-item [id]
  (let [first-name (nth first-names (mod id (count first-names)))
        last-name (nth last-names (mod (quot id (count first-names)) (count last-names)))]
    {:id id
     :name (str first-name " " last-name)
     :email (str (.toLowerCase first-name) "." (.toLowerCase last-name) id "@example.com")
     :color (nth colors (mod id (count colors)))
     :created-at (+ 1700000000000 (* id 1000))}))

(defn generate-items [n]
  (vec (map generate-item (range n))))

;; =============================================================================
;; Item Rendering
;; =============================================================================

(defn render-list-item [item]
  (let [initials (str (first (:name item)) (first (second (.split (:name item) " "))))]
    ;; Items are positioned by the parent container's translateY
    ;; Don't add individual transforms - items flow naturally in document order
    (el/div {:data-id (str (:id item))
             :class "list-item"}
            (el/span {:class "item-index"} (str "#" (:id item)))
            (el/div {:class "item-avatar"
                     :style (str "background: " (:color item))}
                    initials)
            (el/div {:class "item-content"}
                    (el/div {:class "item-name"} (:name item))
                    (el/div {:class "item-email"} (:email item)))
            (el/div {:class "item-meta"}
                    (str "ID: " (:id item))))))

;; =============================================================================
;; Window Calculation
;; =============================================================================

(defn compute-window [scroll-top total-items]
  (let [start-idx (max 0 (- (min (quot scroll-top ITEM_HEIGHT) (max 0 (- total-items VISIBLE_ITEMS))) OVERSCAN))
        end-idx (min total-items (+ start-idx VISIBLE_ITEMS (* 2 OVERSCAN)))]
    {:start start-idx :end end-idx}))

;; =============================================================================
;; App Spin
;; =============================================================================

(defn make-app-spin [items scroll-top update-panels!]
  (spin
   (let [items-iv (track items)
         position (track scroll-top)
         total (count (iv/get-new items-iv))
         window (compute-window (iv/get-new position) total)
         old-window (when-let [old-pos (iv/get-old position)]
                      (when-let [old-items (iv/get-old items-iv)]
                        (compute-window old-pos (count old-items))))
         visible (ic/islice (iv/interval old-window window) items-iv)]
     (el/div {:class "scroll-spacer"
              :style (str "height:" (* total ITEM_HEIGHT) "px")
              :on-commit (fn [_] (update-panels! total window))}
             (el/div {:class "visible-items"
                      :style (str "transform:translateY(" (* (:start window) ITEM_HEIGHT) "px)")}
                     (ifor-each :id visible render-list-item))))))

(defonce ^:private cleanup (atom nil))

(defn ^:export ^:dev/before-load stop! []
  (when-let [f @cleanup]
    (reset! cleanup nil)
    (f)))

(defn ^:export ^:dev/after-load init []
  (when-not @cleanup
    (let [world (v2/world)
          items (v2/signal world (generate-items INITIAL_ITEMS))
          position (v2/signal world 0)
          by-id #(.getElementById js/document %)
          container (by-id "scroll-container")
          log (atom [])
          op-count (atom 0)
          discharge (logging/->LoggingDischarge (browser/make-dom-discharge js/document) log)
          update-panels! (fn [total {:keys [start end]}]
                           (let [ops @log]
                             (reset! log [])
                             (set! (.-textContent (by-id "total-items")) total)
                             (set! (.-textContent (by-id "visible-count")) (- end start))
                             (set! (.-textContent (by-id "dom-ops")) (swap! op-count + (count ops)))
                             (set! (.-textContent (by-id "render-stats")) (str "Window: [" start ", " end ")"))
                             (when (seq ops)
                               (.replaceChildren (by-id "op-log"))
                               (doseq [op (reverse (take-last 100 ops))]
                                 (let [row (.createElement js/document "div")]
                                   (set! (.-className row) "log-entry")
                                   (set! (.-textContent row) (pr-str op))
                                   (.appendChild (by-id "op-log") row))))))
          scroll! #(reset! position (.-scrollTop container))
          jump! (fn [y] (set! (.-scrollTop container) y) (scroll!))
          click! (fn [e]
                   (let [y (.-scrollTop container)
                         limit (- (.-scrollHeight container) (.-clientHeight container))]
                     (case (.-id (.-target e))
                       "btn-scroll-down" (jump! (+ y (* 5 ITEM_HEIGHT)))
                       "btn-scroll-up" (jump! (- y (* 5 ITEM_HEIGHT)))
                       "btn-scroll-page" (jump! (+ y (* VISIBLE_ITEMS ITEM_HEIGHT)))
                       "btn-jump-start" (jump! 0)
                       "btn-jump-middle" (jump! (* ITEM_HEIGHT (quot (+ limit (* VISIBLE_ITEMS ITEM_HEIGHT)) (* 2 ITEM_HEIGHT))))
                       "btn-jump-end" (jump! limit)
                       "btn-jump-random" (jump! (rand-int (inc limit)))
                       "btn-add-items" (swap! items (fn [xs] (into xs (map generate-item (range (count xs) (+ 100 (count xs)))))))
                       "btn-remove-items" (swap! items #(into [] (take (max 0 (- (count %) 100)) %)))
                       "btn-reset" (do (jump! 0) (reset! items (generate-items INITIAL_ITEMS)))
                       nil)))
          ctl (binding [v2/*world* world]
                (render/render! container (make-app-spin items position update-panels!) discharge))]
      (.addEventListener container "scroll" scroll!)
      (.addEventListener js/document "click" click!)
      (reset! cleanup (fn []
                        (.removeEventListener js/document "click" click!)
                        (.removeEventListener container "scroll" scroll!)
                        ((:unmount! ctl))
                        (v2/release-world! world))))))
