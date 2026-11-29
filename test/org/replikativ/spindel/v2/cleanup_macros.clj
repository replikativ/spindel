(ns org.replikativ.spindel.v2.cleanup-macros)

(defmacro recovering [& body]
  `(try ~@body (catch ~(if (:ns &env) :default 'Throwable) error# :recovered)))

(defmacro closing [op]
  `(try :body (finally (org.replikativ.spindel.v2.core/await-finalization ~op))))
