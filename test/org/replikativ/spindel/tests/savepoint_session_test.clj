(ns org.replikativ.spindel.tests.savepoint-session-test
  "§8.2 S3 owners, S8 consume, S9 dispose, and effect-site addresses."
  (:refer-clojure :exclude [await])
  (:require [clojure.test :refer [deftest is testing]]
            [org.replikativ.spindel.core :as core :refer [task]]
            [org.replikativ.spindel.impl.engine :as engine]
            [org.replikativ.spindel.testing.verify :as verify]))

(def ^:dynamic *divergences* nil)

(defn- vworld []
  (core/world {:verify? true :hook (verify/checking-hook *divergences*)}))

(defmacro checked [& body]
  `(binding [*divergences* (atom [])]
     ~@body
     (is (empty? @*divergences*) (str "Rule R divergences: " (vec (take 3 @*divergences*))))))

(defn- outcome [w h]
  (try [:ok (core/value (core/in-world w h) 2000 ::timeout)] (catch Exception e [:err (ex-data e)])))

(defn- settle [] (Thread/sleep 50))

(deftest an-instance-outlives-its-publication-world-with-another-owner
  (checked
   (let [root (vworld)
         pubs (atom [])
         src (core/fork! root)]
     (core/install-handlers! src {:s (fn [p] (swap! pubs conj p))})
     (let [t (core/with-world src (task (inc (core/savepoint :s nil))))]
       (settle)
       (let [p (first @pubs)
             i (doto (core/instantiate p {:owner root}) (core/activate! 41))]
         (core/abandon! p)
         (core/release-world! src)
         (is (= [:ok 42] (outcome i t)) "the instance belongs to root, not to the released source")
         (core/release-world! i)))
     (core/release-world! root))))

(deftest consume-continues-only-in-the-instances
  (checked
   (let [root (vworld)
         pubs (atom [])
         cleaned (atom [])
         src (core/fork! root)]
     (core/install-handlers! src {:s (fn [p] (swap! pubs conj p))})
     (let [t (core/with-world src
               (task (try (* 10 (core/savepoint :s nil))
                          (finally (swap! cleaned conj :finally)))))]
       (settle)
       (let [p (first @pubs)
             [a b] (core/consume! p 2 {:owner root})]
         (core/activate! a 1)
         (core/activate! b 2)
         (is (= [:ok 10] (outcome a t)))
         (is (= [:ok 20] (outcome b t)))
         (is (= [:finally :finally] @cleaned) "once per instance")
         (core/resume! p 99)
         (core/abandon! p)
         (core/release-world! src)
         (settle)
         (is (= [:finally :finally] @cleaned) "never in the source world, even when it is released")
         (is (thrown? Exception (core/consume! p 1 {:owner root})) "a consumed savepoint is not pending")
         (core/release-world! a) (core/release-world! b)))
     (core/release-world! root))))

(deftest dispose-drops-the-anchor
  (checked
   (let [w (vworld)
         pubs (atom [])]
     (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
     (core/with-world w
       (let [t (task (inc (core/savepoint :s 1)))]
         (settle)
         (let [p (first @pubs)]
           (core/resume! p 1)
           (is (= 2 (core/value t 1000 ::timeout)))
           (testing "a resumed publication is still an anchor"
             (let [i (doto (core/instantiate p) (core/activate! 5))]
               (is (= [:ok 6] (outcome i t)))
               (core/release-world! i)))
           (core/dispose! p)
           (is (nil? (engine/publication-basis p)))
           (is (thrown? Exception (core/instantiate p {:owner w})))))
       (let [t (task (core/savepoint :s 2))]
         (settle)
         (core/dispose! (second @pubs))
         (is (= ::core/cancelled (:type (second (outcome w t)))) "a pending publication is abandoned first"))))))

(def seen (atom []))
(core/register-effect! `probe (fn [_ ctx] (swap! seen conj [(:frame ctx) (:key ctx)]) [:value nil]))
(defn probe [] (throw (ex-info "probe outside a body" {})))

(deftest effect-sites-carry-key-and-frame
  (reset! seen [])
  (let [w (core/world)]
    (core/with-world w
      (let [t (task (loop [i 0] (when (< i 2) (probe) (recur (inc i))))
                    (core/await (task (probe)))
                    :done)]
        (is (= :done (core/value t 1000 ::timeout)))
        (let [[[f0 k0] [f1 k1] [f2 _]] @seen]
          (is (= [] f0 f1) "a host-created task has an empty frame")
          (is (= 1 (- k1 k0)) "one site, consecutive ordinals")
          (is (= 1 (count f2)) "a nested task's frame holds its creation key"))))
    (core/release-world! w)))

(deftest an-instance-continues-the-ordinal-count
  (reset! seen [])
  (let [w (core/world) pubs (atom [])]
    (core/install-handlers! w {:s (fn [p] (swap! pubs conj p))})
    (core/with-world w
      (let [t (task (probe) (core/savepoint :s nil) (probe) :ok)]
        (settle)
        (let [p (first @pubs)
              i (doto (core/instantiate p) (core/activate! nil))]
          (is (= [:ok :ok] (outcome i t)))
          (core/resume! p nil)
          (is (= :ok (core/value t 1000 ::timeout)))
          (let [ks (mapv second @seen)]
            (is (= 3 (count ks)))
            (is (= (nth ks 1) (nth ks 2)) "the second probe has the same key in the instance and in place")
            (is (not= (nth ks 0) (nth ks 1))))
          (core/release-world! i))))
    (core/release-world! w)))
