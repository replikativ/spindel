(ns org.replikativ.spindel.tests.cleanup-macros)

(defmacro recovering [& body]
  `(try ~@body (catch ~(if (:ns &env) :default 'Throwable) error# :recovered)))

(defmacro closing [op]
  `(try :body (finally (org.replikativ.spindel.core/await-finalization ~op))))
