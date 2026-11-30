(ns org.replikativ.spindel.v2.engine-followups-test
  (:require #?(:clj [clojure.test :refer [deftest is]]
               :cljs [cljs.test :refer-macros [deftest is]])
            [org.replikativ.spindel.v2.core :as v :refer [task]]
            [org.replikativ.spindel.v2.host :as hs]
            [org.replikativ.spindel.v2.lexical-cleanup-test :refer [with-turns]]
            [org.replikativ.spindel.v2.rows :as rw]))

(defn- handles [w id]
  (let [r (hs/mget (rw/g w rw/W-REG) id)]
    (some->> r (#'v/peek-row w) (#(rw/gl % rw/HANDLES)))))

(defn- published [w]
  (let [pub (atom nil)
        _ (v/install-handlers! w {:p #(reset! pub %)})
        target (binding [v/*world* w] (task (v/savepoint :p nil)))]
    [pub target]))

(defn check-receipt-cuts [run]
  (doseq [drop-in [:home :fork]]
    (with-turns
      (fn [flush!]
        (let [w (v/world {:verify? true :slice-ms 0})
              cleaners (atom [])
              old (with-redefs [hs/on-collect! (fn [_ f] (swap! cleaners conj f))]
                    (v/deferred w))
              row (v/row-of old)
              id (rw/g row rw/ID)
              href (rw/g row rw/HREF)
              deref-weak hs/deref-weak
              h (v/host-call! w #(with-redefs [hs/deref-weak (fn [ref] (when-not (identical? ref href) (deref-weak ref)))]
                                   (#'v/handle! w row)))
              source (if (= drop-in :home) w (v/fork! w))
              before (v/fork! source)
              drop-it #(v/release! h)]
          (try
            (is (= 2 (handles w id)))
            (if (= drop-in :home) (drop-it) (run source drop-it))
            (flush!)
            (is (= 1 (handles source id)))
            (let [after (v/fork! source)
                  [pub _] (published source)
                  _ (flush! pub some?)
                  instance (v/activate! (v/instantiate @pub) :start)]
              (run before drop-it)
              (run after drop-it)
              (run instance drop-it)
              (flush!)
              (is (= 1 (handles before id)))
              (is (= 1 (handles after id)))
              (is (= 1 (handles instance id)))
              ((first @cleaners))
              (flush!)
              (is (= (when (= drop-in :fork) 1) (handles w id)))
              (is (= 1 (handles after id)))
              (v/dispose! @pub)
              (v/discard! instance))
            (finally (v/release-world! w) (flush! w) (hs/fence! old) (hs/fence! h))))))))

(deftest receipt-cuts
  (check-receipt-cuts (fn [w f] (binding [v/*world* w] (task (f))))))

#?(:clj
   (defn check-pending-release [run]
     (doseq [[kind create] [[:source v/deferred]
                            [:comp (fn [w] (binding [v/*world* w] (v/spin :value)))]
                            [:task (fn [w] (binding [v/*world* w] (task :value)))]
                            [:link (fn [w] (binding [v/*world* w] (v/new-aseq (fn [_] nil) nil)))]]]
       (let [w (v/world {:verify? true :slice-ms 0})
             wrapper (promise)
             issue (fn []
                     (let [worker (Thread. ^Runnable #(deliver wrapper (create w)))]
                       (.setDaemon worker true)
                       (.start worker))
                     (let [h (deref wrapper 3000 ::timeout)]
                       (when (= ::timeout h) (throw (ex-info "creation submission timed out" {:kind kind})))
                       (is (nil? (v/row-of h)) (name kind))
                       (v/release! h)
                       (v/release! h)
                       :released))]
         (try
           (is (= :released (v/value (run w issue) 3000 ::timeout)) (name kind))
           (let [h (deref wrapper 3000 ::timeout)
                 id (v/host-call! w #(rw/g (v/row-of h) rw/ID))]
             (is (nil? (v/host-call! w #(handles w id))) (name kind)))
           (finally (v/release-world! w)))))))

#?(:clj
   (deftest pending-release
     (check-pending-release (fn [w f] (binding [v/*world* w] (task (f)))))))
