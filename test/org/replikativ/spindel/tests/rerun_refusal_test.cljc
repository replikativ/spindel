(ns org.replikativ.spindel.tests.rerun-refusal-test
  "T27: `rerun!` is a host write to a computation's rerun source, refused as
   `write!` is: in a sealed world (C2) and in a released one (Z#56/Z#68), at
   the call (also from inside the world's gate), or in its item when the
   seal or release landed while it was queued, or when an unbound handle
   turns out not to be a computation. A refused rerun commits nothing."
  #?(:clj (:refer-clojure :exclude [await]))
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.core :as core :refer [spin #?(:clj await)]]
            #?(:clj [org.replikativ.spindel.testing.gate :refer [with-held-gate]])
            [org.replikativ.spindel.impl.rows :as rw]
            [org.replikativ.spindel.testing.verify :as verify]))

(defn- refusal [f]
  (try (f) :accepted
       (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) e
         (let [d (ex-data e)]
           (cond (= ::core/sealed (:type d)) :sealed
                 (= ::core/released (:type d)) :released
                 :else (throw e))))))

(defn- id-of [c] (rw/g (engine/row-of c) rw/ID))

(defn- reruns
  "The log's rerun items of the computation `id`: whether each was accepted."
  [w id]
  (keep #(when (= [:rerun id] (:item %)) (:accepted %)) (verify/log w)))

(defn- comp-in [w]
  (core/with-world w (spin 1)))

(deftest a-rerun-is-accepted-in-an-open-world
  (let [w (core/world {:verify? true})
        c (comp-in w)]
    (is (= :accepted (refusal #(core/rerun! c))))
    (is (= [true] (reruns w (id-of c))))
    (core/release-world! w)))

(deftest a-sealed-world-refuses-a-rerun
  (let [w (core/world {:verify? true})
        c (comp-in w)]
    (core/seal! w)
    (is (= :sealed (refusal #(core/rerun! c))))
    (is (empty? (reruns w (id-of c))) "refused at the call: no item")
    (core/unseal! w)
    (is (= :accepted (refusal #(core/rerun! c))) "unsealed: accepted again")
    (is (= [true] (reruns w (id-of c))))
    (core/release-world! w)))

(deftest a-released-world-refuses-a-rerun
  (let [w (core/world {:verify? true})
        c (comp-in w)
        id (id-of c)]
    (core/release-world! w)
    (is (core/released? w) "the release committed before the rerun")
    (is (= :released (refusal #(core/rerun! c))))
    (is (empty? (reruns w id)) "refused at the call: no item")))

#?(:clj
   (defn- wait-until [f] (loop [n 400] (or (f) (when (pos? n) (Thread/sleep 5) (recur (dec n)))))))

#?(:clj
   (defn- queued-rerun
     "A rerun of `c` admitted while `w`'s gate is held, then `shut` (:seal or
      :release) also while it is held, then processed: the caller's outcome."
     [w c shut]
     (let [queued #(count (seq (rw/g w rw/W-INGRESS)))
           [sealing rerun] (with-held-gate [w :turn]
                             (let [sealing (when (= shut :seal) (future (core/seal! w)))
                                   _ (when sealing (is (wait-until #(= 1 (queued)))))
                                   rerun (future (refusal #(core/rerun! c)))
                                   _ (is (wait-until #(= (if sealing 2 1) (queued))))]
                               (when (= shut :release) (core/release-world! w))
                               [sealing rerun]))]
       (some-> sealing (deref 2000 ::timeout))
       (deref rerun 2000 ::timeout))))

#?(:clj
   (deftest a-rerun-queued-before-a-seal-or-release-is-refused-in-its-item
     ;; admitted before the seal or release, processed after it: refused in
     ;; the item (a refused log entry), no state change, nothing committed.
     ;; Idle, a rerun would invalidate; live (observed, with an observed
     ;; creditor), it would step the epoch, set restart, mark the creditor
     ;; and schedule a run.
     (doseq [shut [:seal :release] live? [false true]]
       (let [w (core/world {:verify? true})
             c (comp-in w)
             d (core/with-world w (spin (inc (await c))))
             _ (when live? (core/observe! c (fn [_ _])) (core/observe! d (fn [_ _])))
             _ (is (= 2 (core/value d)))
             row (engine/row-of c)
             drow (engine/row-of d)
             id (id-of c)
             ;; validity aside: a release makes a live computation idle itself
             state #(vector (rw/gl row rw/C-EPOCH) (rw/g row rw/C-RESTART) (rw/g row rw/C-QUEUED)
                            (rw/gl drow rw/C-PENDING) (rw/gl drow rw/C-EPOCH))
             before (state)
             n (count (verify/log w))]
         (is (= :accepted (queued-rerun w c shut)) "admitted: the caller is not refused")
         (is (= [false] (reruns w id)) [shut live?])
         (is (= before (state)) [shut live? "no epoch step, restart, mark or schedule"])
         (is (not= :invalid (rw/g row rw/C-VALIDITY)) [shut live? "not invalidated"])
         (is (not-any? #(and (:accepted %) (#{:schedule :start :dispatch-comp} (first (:item %))))
                       (drop n (verify/log w)))
             [shut live? "no run scheduled"])
         (when (= shut :seal) (core/release-world! w))))))

#?(:clj
   (deftest a-rerun-inside-the-gate-after-release-is-refused-as-a-write
     ;; T21/Z#68: an item of the world, admitted before the release and run
     ;; after it, holds the gate; its write! and rerun! are both refused at
     ;; the call, before any item (likewise after a seal, C2)
     (doseq [shut [:release :seal]]
       (let [w (core/world {:verify? true})
             s (core/signal w 0)
             c (comp-in w)
             _ (is (= 1 (core/value c)))
             id (id-of c)
             res (promise)
             queued #(count (seq (rw/g w rw/W-INGRESS)))]
         (let [sealing (with-held-gate [w :turn]
                         (let [sealing (when (= shut :seal) (future (core/seal! w)))]
                           (when sealing (is (wait-until #(= 1 (queued)))))
                           (core/send-world! w #(deliver res [(refusal (fn [] (core/write! s 1))) (refusal (fn [] (core/rerun! c)))]))
                           (when (= shut :release) (core/release-world! w))
                           sealing))]
           (some-> sealing (deref 2000 ::timeout)))
         (is (= (if (= shut :seal) [:sealed :sealed] [:released :released]) (deref res 2000 ::timeout)) (name shut))
         (is (empty? (reruns w id)) "refused before any item")
         (when (= shut :seal) (core/release-world! w))))))

#?(:clj
   (deftest an-unbound-handle-that-is-not-a-computation-is-refused-in-the-item
     ;; as write!: a bound handle of the wrong kind throws at the call; an
     ;; unbound one (its creating item still queued) is checked in the item,
     ;; a refused log entry, nothing thrown inside the gate
     (let [w (core/world {:verify? true})
           queued #(count (seq (rw/g w rw/W-INGRESS)))]
       (let [[sig rerun] (with-held-gate [w :turn]
                           (let [sig @(future (core/signal w 3))
                                 _ (is (wait-until #(= 1 (queued))))
                                 rerun (future (try (core/rerun! sig) :returned
                                                    (catch clojure.lang.ExceptionInfo e (ex-data e))))]
                             (is (wait-until #(= 2 (queued))))
                             [sig rerun]))]
         (is (= :returned (deref rerun 2000 ::timeout)))
         (is (= [false] (reruns w (id-of sig))))
         (is (= :rerun (:reason (try (core/rerun! sig) nil (catch clojure.lang.ExceptionInfo e (ex-data e)))))
             "bound: refused at the call")
         (is (= [false] (reruns w (id-of sig))) "no item for the bound call"))
       (core/release-world! w))))
