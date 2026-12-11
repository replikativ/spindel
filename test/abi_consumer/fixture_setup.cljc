(ns abi-consumer.fixture-setup
  "The setup `abi-consumer.fixture` needs beyond the public surface: a
   router for its link and the headless test discharge. Both namespaces are
   ^:no-doc; this namespace's direct references to them are checked exactly
   against `:direct` in abi_consumer/expansion_targets.edn, so the macro
   consumer itself references documented API and expansion targets only."
  (:require #?(:clj [org.replikativ.spindel.compiler :as compiler])
            [org.replikativ.spindel.dom.router :as router]
            [org.replikativ.spindel.testing.dom :as tdom]))

#?(:clj
   (defmacro prepare-echo []
     (compiler/register-effect-preparer!
      'abi-consumer.fixture/echo (constantly {:org.replikativ.spindel.compiler/statement-offer true}))
     nil))

(defn router
  "A router of two routes in world `w`."
  [w]
  (router/router [["/" :home] ["/about" :about]] {:world w}))

(defn mock
  "A headless test discharge."
  []
  (tdom/make-mock))
