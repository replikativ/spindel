(ns org.replikativ.spindel.dom.differential-fuzz-v1
  (:refer-clojure :exclude [await])
  (:require [org.replikativ.spindel.dom.differential-fuzz :refer [attrs-of async? text-of]]
            [org.replikativ.spindel.dom.addressing :as addr]
            [org.replikativ.spindel.dom.elements :as el]
            [org.replikativ.spindel.dom.foreach :as foreach]
            [org.replikativ.spindel.effects.await :refer [await]]
            [org.replikativ.spindel.effects.track :refer [track]]
            [org.replikativ.spindel.spin.core]
            [org.replikativ.spindel.spin.cps :refer [spin]])
  #?(:cljs (:require-macros [org.replikativ.spindel.spin.cps :refer [spin]]
                            [org.replikativ.spindel.dom.addressing]
                            [org.replikativ.spindel.dom.differential-fuzz-v1 :refer [await-if]])))

#?(:clj
   (defmacro await-if
     "Inside a spin body: await `x` if it evaluated to a spin, else use it."
     [x]
     `(let [x# ~x]
        (if (instance? org.replikativ.spindel.spin.core.Spin x#)
          (await x#)
          x#))))

(defn- spin? [x] (instance? org.replikativ.spindel.spin.core.Spin x))

(defn- loc [id] {:file "differential-fuzz" :line id :column 0})

(declare render)

(defn- eff-addr [my-addr attrs]
  (if-let [k (:key attrs)] (addr/keyed-child-address my-addr k) my-addr))

(defn- el-sync
  "What an `el/<tag>` macro expands to, as a function of a synthetic call
   site. Children are evaluated under the element's address, one slot each."
  [loc tag attrs thunks]
  (let [my-addr (addr/current-element-address loc)]
    (addr/with-parent-addr-fn
      (eff-addr my-addr attrs)
      (fn []
        (el/build-element tag my-addr attrs
                          (vec (map-indexed (fn [i t] (addr/with-slot-fn i t)) thunks)))))))

(defn- el-async
  "The same element when a child may be a spin: built inside a spin, each
   slot awaiting its child — the await-inside-element-build shape. One branch
   per arity because the await must be lexical (Rule 2)."
  [loc tag attrs thunks]
  (spin
   (let [my-addr (addr/current-element-address loc)]
     (addr/with-parent-addr (eff-addr my-addr attrs)
       (case (count thunks)
         0 (el/build-element tag my-addr attrs [])
         1 (let [c0 (addr/with-slot 0 (await-if ((nth thunks 0))))]
             (el/build-element tag my-addr attrs [c0]))
         2 (let [c0 (addr/with-slot 0 (await-if ((nth thunks 0))))
                 c1 (addr/with-slot 1 (await-if ((nth thunks 1))))]
             (el/build-element tag my-addr attrs [c0 c1]))
         3 (let [c0 (addr/with-slot 0 (await-if ((nth thunks 0))))
                 c1 (addr/with-slot 1 (await-if ((nth thunks 1))))
                 c2 (addr/with-slot 2 (await-if ((nth thunks 2))))]
             (el/build-element tag my-addr attrs [c0 c1 c2])))))))

(defn- spin-node
  "A nested spin: tracks at the TOP, then an optional await, then the body.
   One branch per shape so each `track`/`await` is lexical."
  [{:keys [tracks dfr body]} env]
  (let [sigs (:sigs env)
        [i0 i1] tracks
        d (when dfr (nth (:dfrs env) dfr))
        with-vals (fn [m] (update env :vals merge m))
        with-d (fn [e v] (assoc-in e [:dvals dfr] v))]
    (case [(count tracks) (some? dfr)]
      [0 false] (spin (await-if (render body env)))
      [0 true] (spin (let [dv (await d)]
                       (await-if (render body (with-d env dv)))))
      [1 false] (spin (let [{v0 :new} (track (nth sigs i0))]
                        (await-if (render body (with-vals {i0 v0})))))
      [1 true] (spin (let [{v0 :new} (track (nth sigs i0))
                           dv (await d)]
                       (await-if (render body (with-d (with-vals {i0 v0}) dv)))))
      [2 false] (spin (let [{v0 :new} (track (nth sigs i0))
                            {v1 :new} (track (nth sigs i1))]
                        (await-if (render body (with-vals {i0 v0 i1 v1})))))
      [2 true] (spin (let [{v0 :new} (track (nth sigs i0))
                           {v1 :new} (track (nth sigs i1))
                           dv (await d)]
                       (await-if (render body (with-d (with-vals {i0 v0 i1 v1}) dv))))))))

(defn render
  "Render a normalized program node under `env`
   (`{:sigs [SignalRef] :dfrs [Deferred] :vals {s v} :dvals {d v}
      :item item :kpath [k ...] :for-id id :ref ref-fn}`; `:ref`, optional,
   becomes every element's `:ref`). Returns a vnode, a text
   string, nil, a KeyedFragment, or a spin resolving to one of those."
  [node env]
  (case (:op node)
    :text (text-of node env)
    :el (let [attrs (attrs-of node env)
              thunks (mapv (fn [c] #(render c env)) (:children node))]
          (if (async? node)
            (el-async (loc (:id node)) (:tag node) attrs thunks)
            (el-sync (loc (:id node)) (:tag node) attrs thunks)))
    :if (if (get-in env [:vals (:sig node) :b])
          (render (:then node) env)
          (some-> (:else node) (render env)))
    :spin (spin-node node env)
    :for (let [xs (get-in env [:vals (:sig node) :xs])
               tpl (:item node)
               base (select-keys env [:sigs :dfrs :ref])
               kpath (:kpath env [])]
           (foreach/for-each* (loc (:id node)) :id
                              ;; ONLY the item (plus the static key path, a
                              ;; function of the key) reaches the template
                              (fn [item]
                                (render tpl (assoc base
                                                   :vals {} :dvals {}
                                                   :item item
                                                   :for-id (:id node)
                                                   :kpath (conj kpath (:id item)))))
                              xs))))
