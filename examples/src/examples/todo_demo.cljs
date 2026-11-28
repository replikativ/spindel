(ns examples.todo-demo
  "A keyed todo list on the v2 runtime, with a log of committed DOM operations."
  (:require [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.dom.browser :as browser]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.v2.dom.render :as render]
            [org.replikativ.spindel.v2.incremental :as ic]
            [org.replikativ.spindel.incremental.interval :as iv]
            [examples.shared.logging-discharge :as logging]))

(def priority-colors {:low "#e8f5e9" :medium "#fff3e0" :high "#ffebee"})
(def priority-order [:low :medium :high])
(def next-priority {:low :medium :medium :high :high :low})
(def active-pred (complement :done))

(defn render-todo-item [todo]
  (el/li {:class (str "todo-item"
                      (when (:done todo) " done"))
          :style (str "background: " (get priority-colors (:priority todo) "#fff"))}
    ;; Checkbox for toggle
         (el/input {:type "checkbox"
                    :class "todo-toggle"
                    :checked (:done todo)
                    :data-id (str (:id todo))})
    ;; Todo text
         (el/span {:class (str "todo-text" (when (:done todo) " completed"))}
                  (:text todo))
    ;; Priority badge
         (el/span {:class (str "priority-badge " (name (:priority todo)))
                   :data-id (str (:id todo))}
                  (name (:priority todo)))
    ;; Delete button
         (el/button {:class "todo-delete"
                     :data-id (str (:id todo))}
                    "×")))

(defn make-app-spin [todos mode update-stats!]
  (spin
   (let [todos-iv (track todos)
         filter-mode (iv/get-new (track mode))
         visible-iv (case filter-mode
                      :active (ic/ifilter active-pred todos-iv)
                      :done (ic/ifilter :done todos-iv)
                      todos-iv)
         items (iv/get-new todos-iv)
         total (count items)
         done-count (count (filter :done items))
         active-count (- total done-count)]
      ;; Render vdom
     (el/div {:class "todo-app" :on-commit (fn [_] (update-stats! total filter-mode))}
        ;; Header
             (el/header {:class "app-header"}
                        (el/h2 "Spindel TODO MVC")
                        (el/p {:class "subtitle"} "Incremental rendering with keyed rows"))

        ;; Stats bar
             (el/div {:class "stats-bar"}
                     (el/span {:class "stat"} (str "Total: " total))
                     (el/span {:class "stat"} (str "Active: " active-count))
                     (el/span {:class "stat"} (str "Done: " done-count)))

        ;; Filter buttons
             (el/div {:class "filter-bar"}
                     (el/button {:class (str "filter-btn" (when (= filter-mode :all) " active"))
                                 :data-filter "all"}
                                "All")
                     (el/button {:class (str "filter-btn" (when (= filter-mode :active) " active"))
                                 :data-filter "active"}
                                "Active")
                     (el/button {:class (str "filter-btn" (when (= filter-mode :done) " active"))
                                 :data-filter "done"}
                                "Done"))

        ;; Todo list - using ifor-each for O(delta) rendering
             (el/ul {:class "todo-list"}
                    (ifor-each :id visible-iv render-todo-item))

        ;; Footer with clear completed
             (when (pos? done-count)
               (el/footer {:class "app-footer"}
                          (el/button {:class "clear-completed"
                                      :id "clear-completed-btn"}
                                     (str "Clear completed (" done-count ")"))))))))

(defn format-op [{:keys [op] :as entry}]
  (case op
    :create (str "CREATE <" (name (:tag entry)) ">")
    :create-text (str "TEXT \"" (:text entry) "\"")
    :set-attr (str "ATTR " (name (:attr entry)) "=" (:value entry))
    :remove-attr (str "DEL-ATTR " (name (:attr entry)))
    :append "APPEND"
    :insert (str "INSERT @" (:index entry))
    :remove (str "REMOVE @" (:index entry))
    :replace (str "REPLACE @" (:index entry))
    :set-text (str "SET-TEXT \"" (:text entry) "\"")
    (str op)))

(defn- refresh-log! [panel ops]
  (let [rows (js/document.createDocumentFragment)]
    (doseq [op (reverse (take-last 100 ops))]
      (let [entry (js/document.createElement "div")]
        (set! (.-className entry) "log-entry")
        (set! (.-textContent entry) (format-op op))
        (.appendChild rows entry)))
    (.replaceChildren panel rows)
    (when (empty? ops) (set! (.-textContent panel) "No operations yet"))))

(defn- change-item [items id f]
  (mapv #(if (= id (:id %)) (f %) %) items))

(defn- remove-item [items id]
  (filterv #(not= id (:id %)) items))

(defn- handle-click! [todos mode counter log e]
  (let [button (.closest (.-target e) "button, input.todo-toggle, .priority-badge")]
    (when button
      (let [classes (.-classList button)
            id (js/parseInt (.getAttribute button "data-id") 10)
            add (fn [priority prefix]
                  (let [n (swap! counter inc)]
                    {:id n :text (str prefix n) :done false :priority priority}))]
        (reset! log [])
        (case (.-id button)
          "btn-add" (swap! todos conj (add :medium "Task "))
          "btn-add-high" (swap! todos conj (add :high "URGENT: Task "))
          "btn-add-low" (swap! todos conj (add :low "Low priority: Task "))
          "btn-add-10" (let [new-items (mapv (fn [priority] (add priority (str (name priority) " task ")))
                                             (take 10 (cycle priority-order)))]
                         (swap! todos into new-items))
          "btn-toggle-first" (swap! todos #(if (seq %) (update-in % [0 :done] not) %))
          "btn-remove-first" (swap! todos #(if (seq %) (into [] (next %)) %))
          "btn-remove-last" (swap! todos #(if (seq %) (pop %) %))
          "btn-remove-middle" (swap! todos #(if (seq %) (remove-item % (:id (nth % (quot (count %) 2)))) %))
          "btn-clear-all" (do (reset! counter 0) (reset! todos []))
          (cond (.contains classes "todo-toggle") (swap! todos change-item id #(update % :done not))
                (.contains classes "todo-delete") (swap! todos remove-item id)
                (.contains classes "priority-badge") (swap! todos change-item id #(update % :priority next-priority))
                (.contains classes "filter-btn") (reset! mode (keyword (.getAttribute button "data-filter")))
                (.contains classes "clear-completed") (swap! todos #(filterv active-pred %))))))))

(defonce ^:private cleanup (atom nil))

(defn ^:dev/before-load stop! []
  (when-let [f @cleanup]
    (reset! cleanup nil)
    (f)))

(defn ^:export ^:dev/after-load init []
  (when-not @cleanup
    (let [world (v2/world)
          todos (v2/signal world [])
          mode (v2/signal world :all)
          counter (atom 0)
          log (atom [])
          pending? (atom false)
          panel (js/document.getElementById "op-log")
          stats (js/document.getElementById "render-stats")
          stats-label (js/document.createTextNode "")
          ops-label (js/document.createTextNode " | Ops: 0")
          container (js/document.getElementById "list-container")
          controls (.closest container ".panel")
          handler #(handle-click! todos mode counter log %)
          update-stats! (fn [total filter-mode]
                          (set! (.-textContent stats-label)
                                (str "Items: " total " | Filter: " (name filter-mode))))
          discharge (logging/->LoggingDischarge (browser/make-dom-discharge js/document) log)]
      (.replaceChildren stats stats-label ops-label)
      (add-watch log ::panel
                 (fn [_ _ _ _]
                   (when (compare-and-set! pending? false true)
                     (js/queueMicrotask
                      (fn []
                        (when (compare-and-set! pending? true false)
                          (set! (.-textContent ops-label) (str " | Ops: " (count @log)))
                          (refresh-log! panel @log)))))))
      (let [ctl (binding [v2/*world* world]
                  (render/render! container (make-app-spin todos mode update-stats!) discharge))]
        (.addEventListener controls "click" handler)
        (reset! cleanup (fn []
                          (.removeEventListener controls "click" handler)
                          (remove-watch log ::panel)
                          (reset! pending? false)
                          ((:unmount! ctl))
                          (v2/release-world! world)))))))
