(ns org.replikativ.spindel.tests.dom.ssr-test
  "Static SSR (`dom.ssr`) of the vnodes the engine-v2 elements build, and
   of a vnode realized by a world."
  (:refer-clojure :exclude [await])
  (:require #?(:clj [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [org.replikativ.spindel.dom.ssr :as ssr]
            [org.replikativ.spindel.impl.dom.fragment :as frag]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]))

;; =============================================================================
;; Basic Element Rendering
;; =============================================================================

(deftest test-empty-element
  (is (= "<div></div>" (ssr/render-to-string (el/div)))))

(deftest test-element-with-attrs
  (is (= "<div class=\"x\" id=\"main\"></div>"
         (ssr/render-to-string (el/div {:class "x" :id "main"})))))

(deftest test-text-children
  (is (= "<p>hello</p>" (ssr/render-to-string (el/p "hello")))))

(deftest test-multiple-text-children
  (is (= "<p>ab</p>" (ssr/render-to-string (el/p "a" "b")))))

(deftest test-nested-elements
  (is (= "<div><span>hi</span></div>"
         (ssr/render-to-string (el/div (el/span "hi"))))))

(deftest test-deeply-nested
  (is (= "<div><section><p><strong>deep</strong></p></section></div>"
         (ssr/render-to-string
          (el/div (el/section (el/p (el/strong "deep"))))))))

;; =============================================================================
;; Void Elements
;; =============================================================================

(deftest test-void-br
  (is (= "<br />" (ssr/render-to-string (el/br)))))

(deftest test-void-img
  (is (= "<img src=\"x.png\" />"
         (ssr/render-to-string (el/img {:src "x.png"})))))

(deftest test-void-input
  (is (= "<input type=\"text\" />"
         (ssr/render-to-string (el/input {:type "text"})))))

(deftest test-void-hr
  (is (= "<hr />" (ssr/render-to-string (el/hr)))))

(deftest test-void-ignores-children
  (is (= "<br />" (ssr/render-to-string (el/br "ignored")))))

;; =============================================================================
;; HTML Escaping
;; =============================================================================

(deftest test-escape-text-content
  (is (= "<p>&lt;script&gt;alert(&#x27;xss&#x27;)&lt;/script&gt;</p>"
         (ssr/render-to-string (el/p "<script>alert('xss')</script>")))))

(deftest test-escape-dynamic-text-content
  (let [s "a < b & \"c\""]
    (is (= "<p>a &lt; b &amp; &quot;c&quot;</p>"
           (ssr/render-to-string (el/p s))))))

(deftest test-escape-attr-value
  (is (= "<div class=\"a&amp;b&quot;c\"></div>"
         (ssr/render-to-string (el/div {:class "a&b\"c"})))))

;; =============================================================================
;; Boolean, omitted & special attributes
;; =============================================================================

(deftest test-boolean-true-attr
  (is (= "<input disabled />"
         (ssr/render-to-string (el/input {:disabled true})))))

(deftest test-boolean-false-attr
  (is (= "<input />"
         (ssr/render-to-string (el/input {:disabled false})))))

(deftest test-nil-attr-skipped
  (is (= "<div></div>"
         (ssr/render-to-string (el/div {:class nil}))))
  (is (= "<input />"
         (ssr/render-to-string (el/input {:disabled nil :checked nil :value nil})))))

(deftest test-event-handler-skipped
  (is (= "<button>Go</button>"
         (ssr/render-to-string (el/button {:on-click (fn [_])} "Go")))))

(deftest test-key-and-commit-hooks-omitted
  (testing "the key and the commit hooks are lifted out of the attrs"
    (let [v (el/li {:key "k" :ref (fn [_]) :on-commit (fn [_]) :on-commit-deferred (fn [_])
                    :class "c" :on-input (fn [_])}
                   "x")]
      (is (= "k" (:key v)))
      (is (= "<li class=\"c\">x</li>" (ssr/render-to-string v))))))

;; =============================================================================
;; Fragments
;; =============================================================================

(deftest test-fragment
  (is (= "<span>a</span><span>b</span>"
         (ssr/render-to-string (el/fragment (el/span "a") (el/span "b"))))))

(deftest test-keyed-fragment
  (is (= "<li>1</li><li>2</li>"
         (ssr/render-to-string
          (frag/keyed-fragment [(el/li "1") (el/li "2")])))))

(deftest test-fragment-inside-element
  (is (= "<ul><li>h</li><li>1</li><li>2</li><li>t</li></ul>"
         (ssr/render-to-string
          (el/ul (el/li "h")
                 (frag/keyed-fragment [(el/li "1") (el/li "2")])
                 (el/li "t"))))))

;; =============================================================================
;; Nil Handling
;; =============================================================================

(deftest test-nil-renders-empty
  (is (= "" (ssr/render-to-string nil))))

(deftest test-nil-children-skipped
  (let [hidden nil]
    (is (= "<ul><li>a</li><li>b</li></ul>"
           (ssr/render-to-string (el/ul (el/li "a") hidden (el/li "b")))))))

;; =============================================================================
;; render-to-string-fragment
;; =============================================================================

(deftest test-render-to-string-fragment
  (is (= "<h1>Title</h1><p>Body</p>"
         (ssr/render-to-string-fragment
          [(el/h1 "Title") (el/p "Body")]))))

;; =============================================================================
;; Document Structure (SSR use case)
;; =============================================================================

(deftest test-full-page
  (is (= (str "<html><head><title>Test</title><meta charset=\"utf-8\" /></head>"
              "<body><div>Hello</div></body></html>")
         (ssr/render-to-string
          (el/html
           (el/head (el/title "Test") (el/meta-tag {:charset "utf-8"}))
           (el/body (el/div "Hello")))))))

;; =============================================================================
;; Edge Cases
;; =============================================================================

(deftest test-number-attr-value
  (is (= "<div tabindex=\"0\"></div>"
         (ssr/render-to-string (el/div {:tabindex 0})))))

(deftest test-text-node-directly
  (is (= "hello" (ssr/render-to-string (el/text "hello")))))

(deftest test-empty-fragment
  (is (= "" (ssr/render-to-string (el/fragment)))))

;; =============================================================================
;; A realized vnode
;; =============================================================================

(deftest test-realized-vnode
  (testing "the value of a computation with a keyed list renders like a static tree"
    (fx/each-world
     (fn [env]
       (let [rows (core/signal [{:id 1 :text "a<b"} {:id 2 :text "c"}])
             root (spin (el/ul {:class "rows"}
                               (ifor-each :id (track rows)
                                          (fn [r] (el/li {:key (:id r) :on-click (fn [_])} (:text r))))))]
         (is (= "<ul class=\"rows\"><li>a&lt;b</li><li>c</li></ul>"
                (ssr/render-to-string (fx/read! env root))))
         (fx/write! env rows [{:id 2 :text "c"}])
         (is (= "<ul class=\"rows\"><li>c</li></ul>"
                (ssr/render-to-string (fx/read! env root)))))))))
