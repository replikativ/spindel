(ns org.replikativ.spindel.tests.dom.differential-fuzz-cases)

(def regressions
  {:defect-1-fuzzer-minimal-case
   {:program {:op :spin :tracks [0] :dfr nil
              :body {:op :for :sig 0 :key? false
                     :item {:op :el :tag :div :attr nil
                            :children [{:op :spin :tracks [0] :dfr 0
                                        :body {:op :for :sig 0 :key? false
                                               :item {:op :text :kind :lit :ref 0}}}]}}}
    :init [{:b false :n 0 :xs [{:id 0 :v 0}]}
           {:b false :n 0 :xs []}
           {:b false :n 0 :xs []}]
    :ops [[:ins 0 1 0 0]]}
   :defect-1-fuzzer-case-stale-sibling-slot
   {:program {:op :spin :tracks [0] :dfr nil
              :body {:op :for :sig 0 :key? false
                     :item {:op :el :tag :div :attr nil
                            :children [{:op :el :tag :div :attr nil
                                        :children [{:op :spin :tracks [0] :dfr nil
                                                    :body {:op :el :tag :div :attr [:sig 0] :children []}}
                                                   {:op :spin :tracks [] :dfr 0
                                                    :body {:op :text :kind :lit :ref 0}}]}
                                       {:op :text :kind :lit :ref 0}]}}}
    :init [{:b false :n 0 :xs [{:id 0 :v 0} {:id 1 :v 0}]}
           {:b false :n 0 :xs []}
           {:b false :n 0 :xs []}]
    :ops [[:flip 0] [:move 0 0 3]]}
   :defect-2-fuzzer-minimal-case
   {:program {:op :spin :tracks [0] :dfr nil
              :body {:op :for :sig 0 :key? false
                     :item {:op :text :kind :lit :ref 0}}}
    :init [{:b false :n 0 :xs [{:id 0 :v 0}]}
           {:b false :n 0 :xs []}
           {:b false :n 0 :xs []}]
    :ops [[:ins 0 1 0 0]]
    :profile #{:unkeyed}}
   :defect-3-fuzzer-minimal-case
   {:program {:op :spin :tracks [0] :dfr nil
              :body {:op :el :tag :div :attr nil
                     :children [{:op :text :kind :lit :ref 0}
                                {:op :for :sig 0 :key? false
                                 :item {:op :text :kind :lit :ref 0}}]}}
    :init [{:b false :n 0 :xs []}
           {:b false :n 0 :xs []}
           {:b false :n 0 :xs []}]
    :ops [[:ins 0 0 0 0]]
    :profile #{:siblings}}})
