(ns org.replikativ.spindel.tests.dom.browser-cljs-test
  "The DOM renderer on a real DOM (jsdom): the browser discharge, refs on attached
   elements, the deferred hook after a macrotask, two writes in one batched
   handler (CB1), and controlled-input restore, CB5a-CB5i of phase-d
   addendum §3.8.12. Events are dispatched synchronously, as a browser
   does, so \"before the handler returns\" means before dispatchEvent
   returns."
  (:require [cljs.test :refer-macros [deftest is testing async]]
            [org.replikativ.spindel.core :as core :refer [spin track]]
            [org.replikativ.spindel.incremental.interval :as iv]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :refer [ifor-each]]
            [org.replikativ.spindel.dom.foreign :refer [foreign-node]]
            [org.replikativ.spindel.dom.render :as render :refer [batch]]
            [org.replikativ.spindel.dom.browser :as browser]
            [org.replikativ.spindel.dom.discharge :as disch]
            [org.replikativ.spindel.impl.dom.fragment :as frag]
            [org.replikativ.spindel.tests.dom.render-fixture :as fx]
            ["jsdom" :refer [JSDOM]]))

(defn- page []
  (let [dom (JSDOM. "<!DOCTYPE html><html><body><div id=\"app\"></div></body></html>")
        doc (.-document (.-window dom))]
    {:win (.-window dom) :doc doc :container (.getElementById doc "app")
     :d (browser/make-dom-discharge doc)}))

(defn- fire! [{:keys [win]} el type]
  (let [E (.-Event win)]
    (.dispatchEvent el (E. type #js {:bubbles true}))))

(defn- type! [p el text]
  (set! (.-value el) text)
  (fire! p el "input"))

(defn- html [p] (.-innerHTML (:container p)))

(defn- with-world
  "Calls `(f w p done)` with a fresh world made with `opts` bound (no time
   slice unless given: a turn ends only at its budget) and a fresh page; the
   test ends at `(done)`."
  [opts f]
  (async done*
         (let [done (fx/guard-done done*)
               w (core/world (merge {:slice-ms nil} opts))
               p (page)]
           (binding [core/*world* w]
             (f w p (fn [] (core/release-world! w) (js/setTimeout done 0)))))))

(defn- later [ms f] (js/setTimeout f ms))

(defn- digits? [s] (boolean (re-matches #"\d*" (str s))))

(defn- mount-input
  "A controlled text input of `t` that rejects non-digits; `extra` runs in
   the handler. Returns {:state :ctl :input :t :u}."
  [p extra]
  (let [t (core/signal "12")
        u (core/signal 0)
        h (fn [e]
            (let [s (.. e -target -value)]
              (when (digits? s) (reset! t s))
              (extra u)))
        root (spin (let [v (iv/get-new (track t)) x (iv/get-new (track u))]
                     (el/div (el/input {:value v :on-input h}) (el/span (str x)))))
        {:keys [state] :as ctl} (render/render! (:container p) root (:d p))]
    {:state state :ctl ctl :t t :u u :input (.querySelector (:container p) "input")}))

;; ---------------------------------------------------------------------------
;; The browser discharge

(deftest static-root-render-and-unmount
  (with-world {}
    (fn [_ p done]
      (let [{:keys [state] :as ctl} (render/render! (:container p) (spin (el/div {:id "r"} (el/p "hello"))) (:d p))]
        (is (= "<div id=\"r\"><p>hello</p></div>" (html p)))
        ((:unmount! ctl))
        (is (= "" (html p)))
        (is (render/clean? state))
        (done)))))

(deftest refs-see-attached-elements-and-the-deferred-hook-runs-later
  (with-world {}
    (fn [_ p done]
      (let [log (atom [])
            show (core/signal true)
            root (spin (el/div (when (iv/get-new (track show))
                                 (el/span {:ref (fn [el] (swap! log conj [:ref (.-isConnected el)])
                                                  #(swap! log conj [:ref-cleanup (.-isConnected el)]))
                                           :on-commit-deferred (fn [el] (swap! log conj [:deferred (.-isConnected el)]))}
                                          "s"))))
            {:keys [state] :as ctl} (render/render! (:container p) root (:d p))]
        (is (= [[:ref true]] @log) "the ref sees a connected element")
        (render/on-deferred state 1
                            (fn [_]
                              (is (= [[:ref true] [:deferred true]] @log) "the deferred hook ran in a later macrotask")
                              ;; the waiter runs under the gate: act from a macrotask of its own
                              (later 0 (fn []
                                         (reset! show false)
                                         (is (= [[:ref true] [:deferred true] [:ref-cleanup true]] @log)
                                             "the cleanup runs while the element is attached")
                                         ((:unmount! ctl))
                                         (done)))))))))

(deftest cb1-two-writes-in-a-batched-handler
  (with-world {}
    (fn [_ p done]
      (let [a (core/signal 0)
            b (core/signal 0)
            runs (atom 0)
            root (spin (let [x (iv/get-new (track a)) y (iv/get-new (track b))]
                         (swap! runs inc)
                         (el/div (el/button {:on-click (fn [_] (batch (reset! a 1) (reset! b 2)))} "go")
                                 (el/span (str x "," y)))))
            {:keys [state] :as ctl} (render/render! (:container p) root (:d p))]
        (reset! runs 0)
        (.click (.querySelector (:container p) "button"))
        (is (= 1 @runs) "one root run")
        (is (= 2 (render/revision state)) "one commit, before the handler returned")
        (is (= "1,2" (.-textContent (.querySelector (:container p) "span"))))
        ((:unmount! ctl))
        (done)))))

;; ---------------------------------------------------------------------------
;; CB5: controlled inputs

(deftest cb5a-a-rejected-keystroke-is-reverted
  (with-world {}
    (fn [_ p done]
      (let [{:keys [input ctl]} (mount-input p (fn [_]))]
        (type! p input "12a")
        (is (= "12" (.-value input)) "before the handler returns")
        ((:unmount! ctl))
        (done)))))

(deftest cb5b-rejected-with-an-unrelated-commit
  (with-world {}
    (fn [_ p done]
      (let [{:keys [input state ctl]} (mount-input p #(swap! % inc))]
        (type! p input "12a")
        (is (= 2 (render/revision state)) "the unrelated commit lands")
        (is (= "1" (.-textContent (.querySelector (:container p) "span"))))
        (is (= "12" (.-value input)) "and the value is restored")
        ((:unmount! ctl))
        (done)))))

(deftest cb5c-accepted-but-deferred
  (with-world {:budget 8}
    (fn [_ p done]
      (let [t (core/signal "12")
            mids (vec (for [i (range 40)] (spin (count (iv/get-new (track t))))))
            h (fn [e] (let [s (.. e -target -value)] (when (digits? s) (reset! t s))))
            root (spin (let [v (iv/get-new (track t))]
                         (loop [i 0 acc 0]
                           (if (< i (count mids))
                             (recur (inc i) (+ acc (core/await (nth mids i))))
                             (el/div (el/input {:value v :on-input h}) (str acc))))))
            {:keys [state] :as ctl} (render/render! (:container p) root (:d p))]
        (render/on-revision state 1
                            (fn [_]
                              (later 0 (fn []
                                         (let [input (.querySelector (:container p) "input")
                                               r (render/revision state)]
                                           (type! p input "123")
                                           (is (= r (render/revision state)) "the commit has not landed: the check is withdrawn")
                                           (is (= "123" (.-value input)) "the typed value stays")
                                           (render/on-revision state (inc r)
                                                               (fn [_]
                                                                 (is (= "123" (.-value input)) "the later commit sets the same value")
                                                                 (later 0 (fn [] ((:unmount! ctl)) (done))))))))))))))

(deftest cb5d-a-rejected-checkbox-toggle-is-reverted
  (with-world {}
    (fn [_ p done]
      (let [c (core/signal false)
            root (spin (el/div (el/input {:type "checkbox" :checked (iv/get-new (track c)) :on-change (fn [_] nil)})))
            ctl (render/render! (:container p) root (:d p))
            input (.querySelector (:container p) "input")]
        (set! (.-checked input) true)
        (fire! p input "change")
        (is (false? (.-checked input)))
        ((:unmount! ctl))
        (done)))))

(deftest cb5e-an-accepted-keystroke-is-not-touched
  (with-world {}
    (fn [_ p done]
      (let [{:keys [input state ctl]} (mount-input p (fn [_]))]
        (type! p input "123")
        (is (= 2 (render/revision state)) "one commit")
        (is (= "123" (.-value input)))
        ((:unmount! ctl))
        (done)))))

(deftest cb5f-a-non-inline-world-does-not-restore
  (with-world {:inline? false :budget 8}
    (fn [_ p done]
      (let [{:keys [state ctl] :as m} (mount-input p (fn [_]))]
        (render/on-revision state 1
                            (fn [_]
                              (let [input (.querySelector (:container p) "input")]
                                (later 0 (fn []
                                           (type! p input "12a")
                                           ;; the acknowledgement: a read queued behind the
                                           ;; handler's wait and withdrawal
                                           (core/value-async (:root @state)
                                                             (fn [_ _]
                                                               (is (= "12a" (.-value input)) "the P4 scope: no asynchronous restore")
                                                               ((:unmount! ctl))
                                                               (done))))))))))))

(deftest cb5g-a-queued-callback-after-the-withdrawal
  (with-world {:budget 2}
    (fn [w p done]
      (let [{:keys [state ctl]} (mount-input p (fn [_]))
            ack (core/signal 0)]
        (render/on-revision state 1
                            (fn [_]
                              (later 0 (fn []
                                         (let [input (.querySelector (:container p) "input")]
                                           ;; two items ahead of the handler's wait
                                           (dotimes [_ 2] (core/send-world! w (fn [])))
                                           (type! p input "12a")
                                           (is (= "12a" (.-value input)) "no restore before the wrapper returned")
                                           (set! (.-value input) "999")
                                           ;; the acknowledgement: a callback queued behind the late one
                                           (core/value-async ack
                                                             (fn [_ _]
                                                               (is (= "999" (.-value input)) "the late callback writes nothing")
                                                               ((:unmount! ctl))
                                                               (done))))))))))))

(deftest cb5h-the-callback-defers-to-a-flush-that-spills
  (async done*
         (let [done (fx/guard-done done*)
               hit (atom nil)
               try-budget
               (fn try-budget [budget]
                 (if (or @hit (> budget 12))
                   (do (is (some? @hit) "a budget at which the callback deferred and the flush came too late")
                       (done))
                   (let [w (core/world {:budget budget :slice-ms nil})
                         p (page)
                         {:keys [state ctl u input]} (binding [core/*world* w] (mount-input p (fn [_])))
                         deferred? (atom false)]
                     (render/on-revision state 1 (fn [_] (later 0 (fn []
                                                                    (core/send-world! w #(reset! u 1))
                                                                    (add-watch state ::pending (fn [_ _ _ n] (when (seq (:restore-pending n)) (reset! deferred? true))))
                                                                    (type! p input "12a")
                                                                    (remove-watch state ::pending)
                                                                    (let [this? (and @deferred? (= "12a" (.-value input)))]
                                                                      (when this? (reset! hit budget))
                                  ;; the acknowledgement: a read queued behind the flush
                                                                      (core/value-async (:root @state)
                                                                                        (fn [_ _]
                                                                                          (when this?
                                                                                            (is (= 2 (render/revision state)) "the flush commits")
                                                                                            (is (= "12a" (.-value input)) "but does not restore"))
                                                                                          ((:unmount! ctl))
                                                                                          (later 0 (fn []
                                                                                                     (core/release-world! w)
                                                                                                     (try-budget (inc budget))))))))))))))]
           (try-budget 3))))

(deftest cb5i-liveness
  (testing "the handler unmounts the mount"
    (with-world {}
      (fn [_ p done]
        (let [ctl (volatile! nil)
              {:keys [input state] :as m} (mount-input p (fn [_] ((:unmount! @ctl))))]
          (vreset! ctl (:ctl m))
          (type! p input "12a")
          (is (= :unmounted (render/phase state)))
          (is (= "" (html p)) "no restore, no throw")
          (done))))))

(deftest cb5i-the-handler-removes-the-target
  (with-world {}
    (fn [_ p done]
      (let [show (core/signal true)
            root (spin (let [sh (iv/get-new (track show))]
                         (el/div (when sh (el/input {:value "12" :on-input (fn [_] (reset! show false))})))))
            ctl (render/render! (:container p) root (:d p))
            input (.querySelector (:container p) "input")]
        (type! p input "12a")
        (is (= "<div></div>" (html p)))
        (is (= "12a" (.-value input)) "no restore on the removed element, no throw")
        ((:unmount! ctl))
        (done)))))

;; ---------------------------------------------------------------------------
;; Keyed fragment positions (sol's P4 review, finding 1)

(defn- keyed [fa ks items]
  (assoc (frag/keyed-fragment (vec items) nil) :addr fa :keys (vec ks)))

(defn- li [k] (el/li {:key k} (str k)))

(deftest an-empty-fragment-grows-at-its-slot
  (with-world {}
    (fn [_ p done]
      (let [ks (core/signal [])
            root (spin (let [xs (iv/get-new (track ks))]
                         (el/div (el/h1 "head") (keyed :frag-a xs (mapv li xs)) (el/footer "foot"))))
            ctl (render/render! (:container p) root (:d p))]
        (reset! ks ["a"])
        (is (= "<div><h1>head</h1><li>a</li><footer>foot</footer></div>" (html p)))
        ((:unmount! ctl))
        (done)))))

(deftest a-fragment-grows-while-a-later-sibling-goes
  (with-world {}
    (fn [_ p done]
      (let [step (core/signal 0)
            root (spin (let [s (iv/get-new (track step))
                             xs (if (zero? s) ["A"] ["A" "B"])]
                         (el/div (keyed :frag-b xs (mapv li xs)) (when (zero? s) (el/p "tail")))))
            ctl (render/render! (:container p) root (:d p))]
        (is (= "<div><li>A</li><p>tail</p></div>" (html p)))
        (reset! step 1)
        (is (= "<div><li>A</li><li>B</li></div>" (html p)))
        ((:unmount! ctl))
        (done)))))

;; ---------------------------------------------------------------------------
;; A select's value after its options (sol's P4 review, finding 6)

(deftest a-select-value-follows-its-new-option
  (with-world {}
    (fn [_ p done]
      (let [two? (core/signal false)
            root (spin (let [t (iv/get-new (track two?))]
                         (el/div (el/select {:value (if t "b" "a")}
                                            (el/option {:value "a"} "a")
                                            (when t (el/option {:value "b"} "b"))))))
            ctl (render/render! (:container p) root (:d p))
            select (.querySelector (:container p) "select")]
        (is (= "a" (.-value select)))
        (reset! two? true)
        (is (= "b" (.-value select)) "the value is set after the option exists")
        ((:unmount! ctl))
        (done)))))

(defn- fragments-root [order]
  (spin (let [ns (iv/get-new (track order))]
          (el/div (mapv (fn [n] (keyed (keyword (str "frag-" n)) [n] [(el/li {:key n} n)])) ns)))))

(deftest fragments-swap-and-rotate-across-slots
  (with-world {}
    (fn [_ p done]
      (let [order (core/signal ["F" "G" "H"])
            ctl (render/render! (:container p) (fragments-root order) (:d p))]
        (reset! order ["G" "F" "H"])
        (is (= "<div><li>G</li><li>F</li><li>H</li></div>" (html p)) "a swap")
        (reset! order ["F" "H" "G"])
        (is (= "<div><li>F</li><li>H</li><li>G</li></div>" (html p)) "a rotation")
        ((:unmount! ctl))
        (done)))))

(deftest refs-follow-the-connected-subtree-across-insert-flip-and-replacement
  (with-world {}
    (fn [_ p done]
      (let [events (atom [])
            ref-for (fn [label]
                      (fn [el]
                        (when el
                          (swap! events conj [label (.-isConnected el) (some? (.closest el ".shell"))]))
                        (fn [] nil)))
            section-ref (ref-for :section)
            leaf-ref (ref-for :leaf)
            shell-ref (ref-for :shell)
            ids (core/signal [])
            show (core/signal true)
            tag (core/signal :main)
            root (spin (el/element (iv/get-new (track tag)) {:class "shell" :ref shell-ref}
                                   (when (iv/get-new (track show))
                                     (el/section {:ref section-ref}
                                                 (el/span {:ref leaf-ref} "leaf")))
                                   (el/ul (ifor-each identity (track ids)
                                                     (fn [k] (el/li {:ref (ref-for k)} (str k)))))))
            ctl (render/render! (:container p) root (:d p))]
        (is (= [[:leaf true true] [:section true true] [:shell true true]] @events))
        (reset! events [])
        (reset! ids [1])
        (is (= [[1 true true]] @events))
        (let [item (.querySelector (:container p) "li")]
          (reset! events [])
          (reset! show false)
          (reset! show true)
          (is (= [[:leaf true true] [:section true true]] @events))
          (is (identical? item (.querySelector (:container p) "li")))
          (reset! events [])
          (reset! tag :aside)
          (is (= [[:leaf true true] [:section true true] [1 true true] [:shell true true]] @events))
          (is (false? (.-isConnected item))))
        ((:unmount! ctl))
        (is (= "" (html p)))
        (done)))))

(deftest superseded-panel-never-attaches-or-fires-its-ref
  (with-world {}
    (fn [_ p done]
      (let [panel (core/signal :a)
            gate (core/deferred)
            mounted (atom [])
            content (fn []
                      (el/component
                       (let [tab (iv/get-new (track panel))]
                         (when (= tab :pending) (core/await gate))
                         (el/article {:key tab :ref (fn [node]
                                                      (when node (swap! mounted conj [tab (.-isConnected node)]))
                                                      (fn [] nil))}
                                     (name tab)))))
            root (spin (el/main (el/nav "survivor") (core/await (content))))
            ctl (render/render! (:container p) root (:d p))
            query #(.querySelector (:container p) %)
            nav (query "nav")
            first-panel (query "article")]
        (reset! panel :pending)
        (is (identical? first-panel (query "article")))
        (reset! panel :b)
        (core/deliver! gate true)
        (is (= "<main><nav>survivor</nav><article>b</article></main>" (html p)))
        (is (false? (.-isConnected first-panel)))
        (reset! panel :a)
        (is (identical? nav (query "nav")))
        (is (= [[:a true] [:b true] [:a true]] @mounted))
        ((:unmount! ctl))
        (done)))))

(deftest removing-managed-attributes-clears-the-browser-state
  (with-world {}
    (fn [_ p done]
      (let [enabled (core/signal true)
            calls (atom 0)
            handler (fn [_] (swap! calls inc))
            root (spin (let [on (iv/get-new (track enabled))]
                         (el/input {:type "checkbox" :checked on :disabled (when on true)
                                    :title (when on "on") :on-change (when on handler)})))
            ctl (render/render! (:container p) root (:d p))
            input (.querySelector (:container p) "input")]
        (is (.-checked input))
        (is (.-disabled input))
        (fire! p input "change")
        (reset! enabled false)
        (is (false? (.-checked input)))
        (is (false? (.-disabled input)))
        (is (false? (.hasAttribute input "title")))
        (fire! p input "change")
        (is (= 1 @calls))
        (is (identical? input (.querySelector (:container p) "input")))
        ((:unmount! ctl))
        (done)))))

(deftest collapse-and-reopen-during-a-pending-list-build
  (with-world {}
    (fn [_ p done]
      (let [show (core/signal true)
            gate (core/deferred)
            rows (core/signal [1 2])
            root (spin (el/main (el/header "heading")
                                (when (iv/get-new (track show))
                                  (el/section
                                   (core/await gate)
                                   (el/ul (ifor-each identity (track rows)
                                                     (fn [n] (el/li (str n)))))))
                                (el/footer "footer")))
            ctl (render/render! (:container p) root (:d p))
            query #(.querySelector (:container p) %)]
        (reset! show false)
        (let [header (query "header")
              footer (query "footer")]
          (is (some? header))
          (reset! show true)
          (reset! show false)
          (reset! show true)
          (core/deliver! gate nil)
          (let [list-node (query "ul")
                first-row (query "li")]
            (is (= "<main><header>heading</header><section><ul><li>1</li><li>2</li></ul></section><footer>footer</footer></main>"
                   (html p)))
            (reset! rows [2 1])
            (is (identical? list-node (query "ul")))
            (is (identical? first-row (.-lastElementChild list-node)))
            (dotimes [_ 3]
              (reset! show false)
              (is (nil? (query "li")))
              (reset! show true)
              (is (= ["2" "1"] (mapv #(.-textContent %) (array-seq (.querySelectorAll (:container p) "li"))))))
            (is (identical? header (query "header")))
            (is (identical? footer (query "footer")))))
        ((:unmount! ctl))
        (done)))))

(deftest browser-discharge-batch-operations-preserve-siblings
  (let [{:keys [doc container d]} (page)
        nodes (mapv #(.createTextNode doc %) ["a" "b" "c" "d"])]
    (disch/insert-children! d container [(first nodes) (last nodes)] 0)
    (disch/insert-children! d container (subvec nodes 1 3) 1)
    (is (= "abcd" (.-textContent container)))
    (disch/remove-children-range! d container 1 2)
    (is (= "ad" (.-textContent container)))
    (is (identical? (last nodes) (.-lastChild container)))))

(deftest standard-markup-text-and-keyed-table
  (with-world {}
    (fn [_ p done]
      (let [ctl (render/render!
                 (:container p)
                 (spin
                  (el/div {:id "site"}
                          (el/header (el/h1 "Title") (el/nav (el/a {:href "/about"} "About")))
                          (el/main (el/p "Count " 42 " times")
                                   (el/input {:type "text" :class "control" :disabled true
                                              :placeholder "Enter text"})
                                   (el/input {:disabled false :title nil :class nil})
                                   (el/table (el/thead (el/tr (el/th "Name")))
                                             (el/tbody (el/tr {:key :a} (el/td "A"))
                                                       (el/tr {:key :b} (el/td "B")))))
                          (el/footer "Footer")))
                 (:d p))
            site (.-firstElementChild (:container p))
            q #(.querySelector site %)
            [enabled disabled] (array-seq (.querySelectorAll site "input"))]
        (is (= ["HEADER" "MAIN" "FOOTER"] (mapv #(.-tagName %) (array-seq (.-children site)))))
        (is (= "<h1>Title</h1><nav><a href=\"/about\">About</a></nav>" (browser/get-html (q "header"))))
        (is (= "<header><h1>Title</h1><nav><a href=\"/about\">About</a></nav></header>" (.-outerHTML (q "header"))))
        (is (= ["Count " "42" " times"] (mapv #(.-textContent %) (array-seq (.-childNodes (q "p"))))))
        (is (= ["text" "control" "Enter text"]
               (mapv #(.getAttribute enabled %) ["type" "class" "placeholder"])))
        (is (true? (.-disabled enabled)))
        (is (false? (.-disabled disabled)))
        (is (zero? (.-length (.-attributes disabled))))
        (is (= "Name" (.-textContent (q "thead th"))))
        (is (= ["A" "B"] (mapv #(.-textContent %) (array-seq (.querySelectorAll site "tbody tr")))))
        ((:unmount! ctl))
        (done)))))

(deftest clearing-discharged-properties-also-clears-initial-html
  (let [{:keys [doc d]} (page)]
    (doseq [remove! [(fn [node attr] (disch/set-attribute! d node attr nil))
                     (fn [node attr] (disch/remove-attribute! d node attr))]]
      (let [input (.createElement doc "input")
            div (.createElement doc "div")]
        (.setAttribute input "value" "server")
        (.setAttribute input "checked" "")
        (disch/set-attribute! d input :value "edited")
        (disch/set-attribute! d input :checked true)
        (disch/set-attribute! d div :innerHTML "<b>content</b>")
        (remove! input :value)
        (remove! input :checked)
        (remove! div :innerHTML)
        (is (= "" (.-value input) (.-innerHTML div)))
        (is (false? (.-checked input)))
        (is (not (.hasAttribute input "value")))
        (is (not (.hasAttribute input "checked"))))
      (doseq [attr [:on-click :onclick]]
        (let [node (.createElement doc "button")
              clicks (atom 0)]
          (.setAttribute node "onclick" "void 0")
          (disch/set-attribute! d node attr #(swap! clicks inc))
          (.click node)
          (remove! node attr)
          (.click node)
          (is (= 1 @clicks))
          (is (nil? (.-onclick node)))
          (is (not (.hasAttribute node "onclick"))))))))

(deftest root-and-list-parent-survive-ordinary-and-suspended-builds
  (with-world {}
    (fn [_ p done]
      (let [source (core/signal ["before" false nil])
            root (spin (let [[label open? gate] (iv/get-new (track source))]
                         (when gate (core/await gate))
                         (el/nav {:class label :title (when open? "open")}
                                 (el/ul (ifor-each identity ["a" "b" "c"]
                                                   (fn [id]
                                                     (el/li (str id)
                                                            (when (and open? (= id "b"))
                                                              (el/span {:class "section-items"} "open"))))))
                                 (when open? (el/footer "tail")))))
            ctl (render/render! (:container p) root (:d p))
            q #(.querySelector (:container p) %)
            nav (q "nav")
            list-node (q "ul")
            items #(array-seq (.querySelectorAll (:container p) "li"))
            rendered-items (vec (items))
            count-open #(.-length (.querySelectorAll (:container p) ".section-items"))
            verify (fn [class expected]
                     (is (identical? nav (q "nav")))
                     (is (identical? list-node (q "ul")))
                     (is (= rendered-items (vec (items))))
                     (is (= class (.-className nav)))
                     (is (= expected (count-open))))]
        (verify "before" 0)
        (reset! source ["expanded" true nil])
        (verify "expanded" 1)
        (is (= "tail" (.-textContent (q "footer"))))
        (reset! source ["collapsed" false nil])
        (verify "collapsed" 0)
        (is (not (.hasAttribute nav "title")))
        (is (nil? (q "footer")))
        (let [overtaken (core/deferred) final (core/deferred)]
          (reset! source ["obsolete" true overtaken])
          (reset! source ["collapsed" false nil])
          (reset! source ["after-await" true final])
          (core/deliver! overtaken nil)
          (verify "collapsed" 0)
          (core/deliver! final nil)
          (verify "after-await" 1))
        (is (empty? (fx/violations)))
        ((:unmount! ctl))
        (done)))))

(deftest nested-reactive-fragments-remain-unique-after-staggered-deliveries
  (with-world {}
    (fn [_ p done]
      (let [collapsed (core/signal #{})
            pages (zipmap ["a" "b" "c"] (repeatedly 3 #(core/signal ["one"])))
            section (spin (el/section
                           (when-not (contains? (iv/get-new (track collapsed)) :all)
                             (el/div {:class "section-items"}
                                     (ifor-each identity ["a" "b" "c"]
                                                (fn [id]
                                                  (let [flags (iv/get-new (track collapsed))
                                                        rows (iv/get-new (track (get pages id)))]
                                                    (el/article
                                                     (when-not (contains? flags id)
                                                       (el/ul {:class "sub-items"}
                                                              (ifor-each identity rows
                                                                         (fn [row] (el/li (str id "-" row))))))))))))))
            ctl (render/render! (:container p) (spin (el/nav (core/await section))) (:d p))
            q #(.querySelector (:container p) %)
            count-of #(.-length (.querySelectorAll (:container p) %))
            shell (q "nav")]
        (is (= 1 (count-of ".section-items")))
        (is (= 3 (count-of ".sub-items")))
        (dotimes [i 2]
          (reset! collapsed #{:all})
          (is (zero? (count-of ".section-items")))
          (is (zero? (count-of ".sub-items")))
          (reset! collapsed #{})
          (doseq [id ["a" "b" "c"]]
            (reset! (get pages id) ["one" (str i)])
            (is (= 1 (count-of ".section-items")))
            (is (= 3 (count-of ".sub-items"))))
          (is (= (mapv #(str % "-" i) ["a" "b" "c"])
                 (mapv #(.-textContent %) (array-seq (.querySelectorAll (:container p) "li:nth-child(2)"))))))
        (is (identical? shell (q "nav")))
        (is (empty? (fx/violations)))
        ((:unmount! ctl))
        (done)))))

(deftest saved-view-islands-can-share-a-key-with-independent-lifetimes
  (with-world {}
    (fn [_ {:keys [doc container]} done]
      (let [d (browser/make-dom-discharge doc)
            destroyed (atom [])
            island (fn [label]
                     (spin (foreign-node {:key :editor :data-label label
                                          :on-unmount (fn [_] (swap! destroyed conj label))})))
            left (.appendChild container (.createElement doc "section"))
            right (.appendChild container (.createElement doc "section"))
            a (render/render! left (island "a") d)
            b (render/render! right (island "b") (browser/make-dom-discharge doc))
            survivor (.-firstElementChild right)]
        ((:unmount! a))
        (let [replacement (render/render! left (island "replacement") d)]
          (is (= "replacement" (.. left -firstElementChild -dataset -label)))
          (is (identical? survivor (.-firstElementChild right)))
          (is (= ["a"] @destroyed))
          ((:unmount! replacement)))
        ((:unmount! b))
        (is (= ["a" "replacement" "b"] @destroyed))
        (done)))))

(deftest tab-changes-retire-only-the-departed-panel
  (with-world {}
    (fn [_ p done]
      (let [tab (core/signal :a)
            tick (core/signal 0)
            root (spin (el/main
                        (el/nav (str (iv/get-new (track tick))))
                        (el/article {:key (iv/get-new (track tab))}
                                    (el/p (name (iv/get-new (track tab)))))))
            {:keys [state] :as ctl} (render/render! (:container p) root (:d p))
            query #(.querySelector (:container p) %)
            nav (query "nav")]
        (doseq [[tab-id n] [[:b 1] [:a 2]]]
          (let [previous (query "article")]
            (reset! tab tab-id)
            (is (= (name tab-id) (.-textContent (query "article"))))
            (is (false? (.-isConnected previous)))
            (reset! tick n)
            (is (identical? nav (query "nav")))
            (is (= (str n) (.-textContent nav)))))
        (is (empty? (fx/violations)))
        ((:unmount! ctl))
        (is (render/clean? state))
        (done)))))

;; ---------------------------------------------------------------------------
;; Children without keys: a for by position, an ifor-each by its key fn

(defn- unkeyed-chip [t] (el/span {:class "c"} t))

(deftest unkeyed-for-and-ifor-each-follow-their-items
  (with-world {}
    (fn [_ p done]
      (let [texts (core/signal ["a"])
            root (spin (let [ts (iv/get-new (track texts))]
                         (el/div
                          (el/p {:class "inline"} (for [t ts] (el/span {:class "c"} t)))
                          (el/p {:class "helper"} (for [t ts] (unkeyed-chip t)) (el/b (str (count ts))))
                          (el/p {:class "nokey"} (ifor-each identity ts (fn [t] (el/span {:class "c"} t)))))))
            ctl (render/render! (:container p) root (:d p))
            texts-of (fn [cls] (mapv #(.-textContent %)
                                     (array-seq (.querySelectorAll (:container p) (str "p." cls " span.c")))))]
        (doseq [ts [["b" "a"] ["q"] ["x" "y"] [] ["w" "x"] []]]
          (let [first-span (.querySelector (:container p) "p.inline span.c")]
            (reset! texts ts)
            (doseq [cls ["inline" "helper" "nokey"]]
              (is (= ts (texts-of cls)) (str cls " after " ts)))
            (when (and first-span (seq ts))
              (is (identical? first-span (.querySelector (:container p) "p.inline span.c"))
                  "a for's first item is patched in place"))))
        (is (empty? (fx/violations)))
        ((:unmount! ctl))
        (done)))))
