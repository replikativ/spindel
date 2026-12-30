(ns org.replikativ.spindel.stores.yggdrasil
  "JVM integration with native Yggdrasil checkpoints. Configure once on the
   host. Spindel performs operations on its workers outside the world gate."
  (:require [org.replikativ.spindel.stores :as stores]
            [org.replikativ.spindel.stores.store :as store]
            [yggdrasil.protocols :as p]))

(defn- translate [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e
         (let [{:keys [type version why] :as data} (ex-data e)]
           (case type
             ::p/version-gone (throw (store/gone version e))
             ::p/incomplete (throw (store/incomplete why (ex-message e) data e))
             (throw e))))))

(defn- reserve [f]
  (try (translate f)
       (catch clojure.lang.ExceptionInfo e
         (if (= ::p/root-exists (:type (ex-data e))) ::store/root-exists (throw e)))))

(defn world-store
  "Bind a Yggdrasil system for stores/register!. Keep the native system open
   and protect canonical history through completion of the last holder."
  ([system] (world-store system {}))
  ([system opts]
   (when-not (p/supports-isolated-writes? system)
     (throw (p/unsupported :isolated-writes "World stores require protected isolated writes" {})))
   (let [s (p/with-checkpoints system opts)]
     (reify store/Store
       (-identity [_] (p/checkpoint-key s))
       (-head [_] (p/checkpoint-id s))
       (-view [_ version f] (translate #(p/with-checkpoint s version f)))
       (-attempt! [_ root base f] (reserve #(p/write-at! s root base f)))
       (-remove! [_ roots] (p/release! s roots))
       (-branches [_] (p/root-names s))
       store/ConditionalPublication
       (-can-publish? [_] (p/supports-conditional-publication? s))
       (-includes? [_ head version] (translate #(p/includes-checkpoint? s head version)))
       (-publish! [_ expected prepared]
         (try (translate #(p/publish! s expected prepared))
              (catch clojure.lang.ExceptionInfo e
                (if (= ::p/stale-head (:type (ex-data e))) ::store/stale-head (throw e)))))
       store/Retainable
       (-retain! [_ root version] (reserve #(p/retain! s root version)))))))

(defn register!
  "Register a Yggdrasil system and return the inherited store ref. Options
   are the checkpoint options of world-store. Keep the system alive until
   the last holder has closed."
  ([world sid system] (register! world sid system {}))
  ([world sid system opts]
   (stores/register! world sid (world-store system opts))
   (stores/store-ref world sid)))
