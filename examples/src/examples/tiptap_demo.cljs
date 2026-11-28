(ns examples.tiptap-demo
  "Simple TipTap demo using spindel's foreign-node primitive.

   This demonstrates integrating TipTap directly with spindel (no React wrapper).
   The foreign-node creates a container whose children TipTap manages."
  (:require [org.replikativ.spindel.v2.core :as v2 :refer [spin track]]
            [org.replikativ.spindel.v2.dom.elements :as el]
            [org.replikativ.spindel.v2.dom.render :as render]
            [org.replikativ.spindel.v2.dom.browser :as browser]
            [org.replikativ.spindel.v2.dom.foreign :refer [foreign-node]]
            [org.replikativ.spindel.incremental.interval :as iv]
            ["@tiptap/core" :refer [Editor]]
            ["@tiptap/starter-kit" :default StarterKit]))

(def initial-html "<p>Hello, this is a <strong>TipTap</strong> editor!</p>")

(defn make-app-spin [content-signal editor]
  (spin
    ;; Track the content signal for reactive updates
   (let [content (iv/get-new (track content-signal))
          ;; Truncate for display if too long
         display-html (if (> (count content) 500)
                        (str (subs content 0 500) "...")
                        content)]

     (el/div {:class "tiptap-demo"}
        ;; Header
             (el/header {:class "demo-header"}
                        (el/h1 "TipTap + Spindel Demo")
                        (el/p {:class "subtitle"}
                              "Using foreign-node to integrate TipTap with spindel's VDOM"))

        ;; Editor container using foreign-node
             (el/div {:class "editor-section"}
                     (el/h2 "Editor")
                     (foreign-node
                      {:class "tiptap-editor"
                       :on-mount (fn [el]
                                   (reset! editor
                                           (Editor. #js {:element el :extensions #js [(.configure StarterKit #js {})]
                                                         :content initial-html
                                                         :onUpdate (fn [^js props]
                                                                     (reset! content-signal (.getHTML (.-editor props))))})))
                       :on-unmount (fn [_]
                                     (.destroy ^js @editor))}))

        ;; Live preview of content - now reactively updated via signal
             (el/div {:class "preview-section"}
                     (el/h2 "Content (HTML)")
                     (el/pre {:class "content-preview"}
                             (el/code display-html)))

        ;; Instructions
             (el/div {:class "stats-section"}
                     (el/h3 "How it works")
                     (el/p "The TipTap editor is mounted inside a 'foreign-node' - a spindel container whose children are managed by TipTap (ProseMirror), not by spindel's VDOM.")
                     (el/p "Try typing, formatting with Ctrl+B/I, or creating lists!"))))))

;; =============================================================================
(defonce ^:private cleanup (atom nil))

(defn ^:export ^:dev/before-load stop! []
  (when-let [f @cleanup]
    (reset! cleanup nil)
    (f)))

(defn ^:export ^:dev/after-load init []
  (when-not @cleanup
    (let [world (v2/world)
          content (v2/signal world initial-html)
          ctl (binding [v2/*world* world]
                (render/render! (.getElementById js/document "app")
                                (make-app-spin content (atom nil))
                                (browser/make-dom-discharge js/document)))]
      (reset! cleanup (fn [] ((:unmount! ctl)) (v2/release-world! world))))))
