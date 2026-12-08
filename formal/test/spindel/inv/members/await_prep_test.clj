(ns spindel.inv.members.await-prep-test
  (:require [clojure.test :refer [deftest is testing]]
            [ansatz.core :as a]
            [ansatz.surface.elaborate :as elab]
            [spindel.state :as s]
            [spindel.proof.state]
            [spindel.edits :as edits]
            [spindel.proof.edits]
            [spindel.step :as step]
            [spindel.proof.step]
            [spindel.engine :as engine]
            [spindel.proof.engine]
            [spindel.inv.idle :as idle]
            [spindel.proof.inv.idle]
            [spindel.inv.base :as p3]
            [spindel.proof.inv.base]
            [spindel.inv.alive-runs :as ar]
            [spindel.proof.inv.alive-runs]
            [spindel.inv.i10 :as i10]
            [spindel.proof.inv.i10]
            [spindel.inv.comp-facts :as hm]
            [spindel.proof.inv.comp-facts]
            [spindel.inv.marks :as hmk]
            [spindel.proof.inv.marks]
            [spindel.inv.members.bundle :as hm3]
            [spindel.proof.inv.members.bundle]
            [spindel.inv.members.cascade :as hm6]
            [spindel.proof.inv.members.cascade]
            [spindel.inv.members.base :as base]
            [spindel.proof.inv.members.base]
            [spindel.proof.inv.members.react :as hm7]
            [spindel.proof.inv.members.await-prep]
            [spindel.inv.members.cascade-test :as certification]
            [spindel.inv.members.react-test :as fields])
  (:import [ansatz.kernel ConstantInfo]))

(def contracts
  '{current-members-demand-reactive
    (forall [xm :- (List Nat), w :- World, d :- Nat]
      (=> (= (i7-idle w) true) (= (act-runs-alive w) true) (= (current-members xm w) true)
          (= (current-members xm (demand-reactive w d)) true)))
    current-members-demand-fold
    (forall [xm :- (List Nat), ds :- (List Nat), w :- World]
      (=> (= (i7-idle w) true) (= (act-runs-alive w) true) (= (current-members xm w) true)
          (= (current-members xm (nat-fold demand-reactive w ds)) true)))
    current-members-await-pre
    (forall [xm :- (List Nat), w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (i10-current w) true) (= (comp-facts w) true) (= (i7-idle w) true) (= (act-runs-alive w) true) (= (current-members xm w) true)
          (List.Mem r (:runs w)) (= (run-alive r) true) (= (current-members xm (await-pre w r ds mode k mine)) true)))
    current-members-await-pre-chain-to-edge-kinds
    (forall [xm :- (List Nat), w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (= (current-members xm w) true) (List.Mem r (:runs w)) (= (run-alive r) true)
          (= (current-members xm (await-pre w r ds mode k mine)) true)))
    current-members-await-pre-token
    (forall [xm :- (List Nat), w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat), st :- Nat, fresh :- Nat]
      (=> (= (chain-to-edge-kinds w) true) (= (current-members xm w) true) (= (tok-run w st) (Option.some RunRow r))
          (= (await-ok w r ds mode fresh) true) (= (current-members xm (await-pre w r ds mode k mine)) true)))
    i7-idle-await-pre-chain-to-edge-kinds
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (i7-idle (await-pre w r ds mode k mine)) true)))
    act-runs-alive-await-pre-chain-to-edge-kinds
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (act-runs-alive (await-pre w r ds mode k mine)) true)))
    comp-facts-await-pre-chain-to-edge-kinds
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (comp-facts (await-pre w r ds mode k mine)) true)))
    alive-run-latest-await-pre-chain-to-edge-kinds
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (alive-run-latest (await-pre w r ds mode k mine)) true)))
    marks-waiting-await-pre-chain-to-edge-kinds
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (marks-waiting (List.nil Nat) (await-pre w r ds mode k mine)) true)))
    edge-kinds-await-pre-chain-to-edge-kinds
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (chain-to-edge-kinds w) true) (List.Mem r (:runs w)) (= (run-alive r) true) (= (edge-kinds (await-pre w r ds mode k mine)) true)))})

(def generated-contracts
  '{i7-idle-demand-reactive (forall [w :- World, d :- Nat] (=> (= (i7-idle w) true) (= (i7-idle (demand-reactive w d)) true)))
    act-runs-alive-demand-reactive (forall [w :- World, d :- Nat] (=> (= (act-runs-alive w) true) (= (act-runs-alive (demand-reactive w d)) true)))
    i7-idle-await-pre
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (i7-idle w) true) (= (i7-idle (await-pre w r ds mode k mine)) true)))
    act-runs-alive-await-pre
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (List.Mem r (:runs w)) (= (run-alive r) true) (= (act-runs-alive w) true) (= (act-runs-alive (await-pre w r ds mode k mine)) true)))
    comp-facts-await-pre
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (i7-idle w) true) (= (comp-facts w) true) (= (comp-facts (await-pre w r ds mode k mine)) true)))
    alive-run-latest-await-pre
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (alive-run-latest w) true) (= (alive-run-latest (await-pre w r ds mode k mine)) true)))
    marks-waiting-await-pre
    (forall [hxm :- (List Nat), w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (marks-waiting hxm w) true) (= (marks-waiting hxm (await-pre w r ds mode k mine)) true)))
    edge-kinds-await-pre
    (forall [w :- World, r :- RunRow, ds :- (List Nat), mode :- Nat, k :- Nat, mine :- (List Nat)]
      (=> (= (edge-kinds w) true) (= (edge-kinds (await-pre w r ds mode k mine)) true)))})

(def extraction-contracts
  '{chain-to-edge-kinds-i10-current (forall [w :- World] (=> (= (chain-to-edge-kinds w) true) (= (i10-current w) true)))
    chain-to-edge-kinds-comp-facts (forall [w :- World] (=> (= (chain-to-edge-kinds w) true) (= (comp-facts w) true)))
    chain-to-edge-kinds-marks-waiting (forall [w :- World] (=> (= (chain-to-edge-kinds w) true) (= (marks-waiting (List.nil Nat) w) true)))})

(def theorems (concat (keys contracts) (keys generated-contracts)
                     '[current-members-await-empty-act current-members-await-allocate chain-to-edge-kinds-i10-current chain-to-edge-kinds-comp-facts chain-to-edge-kinds-marks-waiting]))

(deftest exact-safe-closed-kernel-contracts
  (is (= 11 (count contracts)))
  (is (= 8 (count generated-contracts)))
  (doseq [name theorems]
    (when-let [^ConstantInfo declaration (certification/checked-declaration name)]
      (is (seq (fields/type-form (.-type declaration))) (str name " closed type"))
      (when-let [contract (get (merge contracts generated-contracts extraction-contracts) name)]
        (is (= (fields/type-form (elab/elaborate @a/ansatz-env contract))
               (fields/type-form (.-type declaration))) (str name " exact actual contract"))))))

(defn row [w table id] (fields/row w table id))

(defn accepted-step
  "Deterministic accepted world-step trace; every resulting chain-to-edge-kinds premise is checked."
  [w item]
  (let [out (engine/world-step w item)]
    (is (true? (:accepted out)) (str "accepted trace item " item))
    (is (true? (base/chain-to-edge-kinds (:world out))) (str "reachable chain-to-edge-kinds after " item))
    (:world out)))

(defn source [w kind value]
  (let [id (:next-id w)] [(accepted-step w [1 2 kind value id]) id]))

(defn computation [w]
  (let [c (:next-id w), w (accepted-step w [14 2 c [1] 1])
        observer (:next-id w), w (accepted-step w [4 c 1 observer])
        rid (:next-id w), w (accepted-step w [17 c rid])
        w (accepted-step w [21 rid])]
    {:w w :c c :rid rid :observer observer}))

(defn fixture
  "Reachable input with an unrelated parked current activation, a two-idle
   result-bearing validity chain, a fresh idle comp, and a selected live run."
  [kind]
  (let [[w leaf] (source s/empty-world s/sk-signal 30)
        [w deferred] (source w s/sk-deferred 0)
        [w consuming] (source w s/sk-mailbox 0)
        bottom (computation w), w (accepted-step (:w bottom) [3 (:rid bottom) leaf 1 (:next-id (:w bottom))])
        w (accepted-step w [20 (:rid bottom) s/res-ok 60 false])
        top (computation w), w (accepted-step (:w top) [18 (:rid top) [(:c bottom)] s/am-one 2 (:next-id (:w top)) []])
        w (accepted-step w [20 (:rid top) s/res-ok 50 false])
        w (accepted-step w [5 (:observer top)])
        w (accepted-step w [5 (:observer bottom)])
        parked (computation w), act (:next-id (:w parked))
        w (accepted-step (:w parked) [18 (:rid parked) [deferred] s/am-one 77 act []])
        fresh (:next-id w), w (accepted-step w [14 2 fresh [2] 3])
        selected (if (= kind :comp)
                   (computation w)
                   (let [c (:next-id w), w (accepted-step w [16 2 7 c [] false]), rid (inc c)]
                     {:w (accepted-step w [21 rid]) :c c :rid rid}))]
    {:w (:w selected) :rid (:rid selected) :owner (:c selected) :kind kind
     :leaf leaf :deferred deferred :consuming consuming :bottom (:c bottom) :top (:c top)
     :old-owner (:c parked) :old-run (:rid parked) :old-act act :old-edge (inc act) :fresh fresh}))

(defn check-h3-fields [w]
  (is (true? (edits/well-formed w)))
  (is (true? (fields/awake-fields? w)))
  (is (= (fields/awake-fields? w) (idle/i7-idle-rest w)))
  (is (true? (fields/activation-runs? w)))
  (is (= (boolean (fields/activation-runs? w)) (p3/act-runs-alive-rest w)))
  (is (true? (fields/member-fields? [] w)))
  (is (= (boolean (fields/member-fields? [] w)) (hm3/current-members-rest [] w)))
  (is (true? (hm3/current-members [] w)))
  (is (true? (idle/i7-idle w)))
  (is (true? (p3/act-runs-alive w))))

(defn check-supports [w]
  (doseq [[label predicate] [[:g7 idle/i7-idle] [:aha p3/act-runs-alive] [:gd hm/comp-facts]
                            [:ar ar/alive-run-latest] [:hmk #(hmk/marks-waiting [] %)] [:ekb hm6/edge-kinds]]]
    (is (true? (predicate w)) (str label " exported preparation support"))))

(defn check-input [fixture]
  (let [{:keys [w rid owner kind]} fixture, r (row w :runs rid)
        entity (row w (if (= kind :comp) :comps :tasks) owner)]
    (is (true? (base/chain-to-edge-kinds w)))
    (is (some #{r} (:runs w)))
    (is (fields/alive? r))
    (is (true? (engine/run-normal r)))
    (is (= rid (:run entity)))
    (when (= kind :comp)
      (is (= (:epoch r) (:epoch entity)))
      (is (< (:done-epoch entity) (:epoch entity))))
    (is (true? (i10/i10-current w)))
    (is (true? (hm/comp-facts w)))
    (check-h3-fields w)))

(defn check-old-obligation [fixture after]
  (let [{:keys [w old-act old-edge old-run old-owner deferred]} fixture
        act (row after :acts old-act), edge (row after :edges old-edge), comp (row after :comps old-owner)]
    (is (= (row w :acts old-act) act))
    (is (= (row w :edges old-edge) edge))
    (is (= (row w :runs old-run) (row after :runs old-run)))
    (is (= 1 (:remaining act)))
    (is (= s/res-none (:tag (first (:slots act)))))
    (is (= [(s/->Member old-edge 0)] (:members act)))
    (is (= [s/ph-armed old-owner deferred] ((juxt :phase :creditor :debtor) edge)))
    (is (= old-act (:id (first (filter #(some (fn [m] (= old-edge (:edge m))) (:members %)) (:acts after))))))
    (is (< (:done-epoch comp) (:epoch comp)))
    (is (= [s/sk-deferred true 0] ((juxt :kind :open :version) (row after :sources deferred))))
    (is (true? (fields/member-fields? [] after)))))

(defn stages [fixture ds mode k mine]
  (let [{:keys [w rid]} fixture, r (row w :runs rid)
        ticked (s/run-upd w rid step/run-tick)
        activation (s/->ActRow (:next-id w) rid mode nil (vec (repeat (count ds) (s/->RunResult s/res-none 0))) (count ds) k mine)
        inserted (s/act-ins ticked activation), bumped (s/bump inserted)]
    {:r r :activation activation :ticked ticked :inserted inserted :bumped bumped
     :after (engine/await-pre w r ds mode k mine)}))

(deftest reachable-comp-and-task-preparation-with-live-old-obligations
  (doseq [kind [:comp :task]]
    (let [{:keys [w rid top bottom fresh old-owner leaf] :as fixture} (fixture kind)
          ds [top top fresh old-owner leaf], mine [fresh top], k 901
          {:keys [r activation ticked inserted bumped after]} (stages fixture ds s/am-all k mine)
          aid (:next-id w), old-validity (into {} (map (fn [id] [id (:validity (row w :comps id))]) [top bottom]))]
      (check-input fixture)
      (is (= 2 (count (filter :idle (map #(row w :comps %) [top bottom])))))
      (is (every? seq (vals old-validity)))
      (is (true? (engine/valid-idle w (row w :comps top))))
      (is (true? (step/run-tok-ok w (:stamp r))))
      (is (true? (engine/await-ok w r ds s/am-all aid)))
      (is (= (inc (:effect-index r)) (:effect-index (row after :runs rid))))
      (is (= (dissoc r :effect-index) (dissoc (row after :runs rid) :effect-index)))
      (is (= activation (first (:acts after))))
      (is (empty? (:members (first (:acts after)))))
      (is (= [aid rid s/am-all nil (count ds) k mine]
             ((juxt :id :run :mode :members :remaining :cont :spawned) (first (:acts after)))))
      (is (= (count ds) (count (:slots (first (:acts after))))))
      (is (every? #(= s/res-none (:tag %)) (:slots (first (:acts after)))))
      (is (= (inc aid) (:next-id bumped)) "activation allocation is separate from reactive edges")
      (is (= (+ aid 3) (:next-id after)) "one activation plus two reconstructed dependency edges")
      (is (false? (edits/well-formed inserted)) "pre-bump insertion does not have full well-formed")
      (is (true? (hm3/current-members-rest [] inserted)))
      (doseq [boundary [ticked bumped after]]
        (check-h3-fields boundary) (check-supports boundary) (check-old-obligation fixture boundary))
      (let [prefix (engine/react-loop [0] bumped [top])
            chain (engine/react-loop [0 0 0 0] bumped [top])]
        (is (false? (:idle (row prefix :comps top))))
        (is (true? (:idle (row prefix :comps bottom))))
        (is (false? (:idle (row chain :comps bottom))))
        (doseq [boundary [prefix chain]]
          (check-h3-fields boundary) (check-supports boundary) (check-old-obligation fixture boundary)))
      (loop [boundary bumped, debtors (distinct ds)]
        (when-let [d (first debtors)]
          (let [next-world (engine/demand-reactive boundary d)]
            (check-h3-fields next-world) (check-supports next-world)
            (check-old-obligation fixture next-world)
            (recur next-world (rest debtors)))))
      (check-supports after)
      (doseq [id [top bottom]]
        (let [before (row w :comps id), now (row after :comps id)]
          (is (:idle before)) (is (false? (:idle now))) (is (empty? (:validity now)))
          (is (= (:result before) (:result now)))
          (doseq [validity (get old-validity id)]
            (let [edge (first (filter #(and (= id (:creditor %)) (= (:debtor validity) (:debtor %))) (:edges after)))]
              (is (some? edge))
              (is (= [s/ek-dep s/ph-armed true (:version validity) true (:version validity)]
                     ((juxt :kind :phase :has-seen :seen :has-base :base-version) edge)))))))
      (is (= 1 (:epoch (row after :comps fresh))))
      (is (zero? (:done-epoch (row after :comps fresh))))
      (is (false? (:idle (row after :comps fresh))))
      (is (= 0 (:pending (row after :comps top))))
      (is (= 0 (:pending (row after :comps bottom)))))))

(deftest demand-branches-and-unrestricted-local-arguments
  (let [{:keys [w top fresh old-owner leaf rid] :as fixture} (fixture :comp)
        changed (accepted-step w [2 leaf 31]), invalid (row changed :comps top)
        demanded (engine/demand-reactive changed top)]
    (check-input fixture)
    (is (true? (base/chain-to-edge-kinds changed)))
    (check-h3-fields changed)
    (is (:idle invalid))
    (is (not= s/res-none (:tag (:result invalid))))
    (is (false? (engine/valid-idle changed invalid)))
    (is (= (inc (:epoch invalid)) (:epoch (row demanded :comps top))))
    (is (= (:done-epoch invalid) (:done-epoch (row demanded :comps top))))
    (is (false? (:idle (row demanded :comps top))))
    (is (= (:edges changed) (:edges demanded)))
    (check-h3-fields demanded)
    (doseq [d [old-owner leaf 999999]]
      (is (= w (engine/demand-reactive w d))))
    (let [fresh-result (engine/demand-reactive w fresh)]
      (is (= (:epoch (row w :comps fresh)) (:epoch (row fresh-result :comps fresh))))
      (is (zero? (:done-epoch (row fresh-result :comps fresh))))
      (is (false? (:idle (row fresh-result :comps fresh))))
      (check-h3-fields fresh-result))
    (let [folded (edits/nat-fold engine/demand-reactive w [top top fresh old-owner leaf 999999])]
      (check-h3-fields folded)
      (check-old-obligation fixture folded))
    (doseq [[ds mode mine] [[[] 99 [top fresh]] [[top top] 99 [fresh top fresh]]]]
      (let [result (engine/await-pre w (row w :runs rid) ds mode 321 mine)]
        (check-h3-fields result) (check-supports result)
        (is (= mine (:spawned (first (:acts result)))))
        (is (= (count ds) (:remaining (first (:acts result)))))))))

(defn refused-raw [w item]
  (let [out (engine/transition w item)]
    (is (false? (:accepted out)) (str "transition refuses " item))
    (is (= w (:world out)) (str "transition refusal is identity " item))))

(deftest actual-guarded-await-acceptance-and-refusals
  (let [{:keys [w rid deferred consuming] :as fixture} (fixture :task)
        r (row w :runs rid), st (:stamp r), fresh (:next-id w)
        item [18 st [deferred] s/am-one 7 fresh []]
        accepted (engine/transition w item)]
    (check-input fixture)
    (is (true? (engine/await-ok w r [deferred] s/am-one fresh)))
    (is (true? (:accepted accepted)) "finite accepted T6 positive control, distinct from await-pre proof")
    (is (= s/act-parked (:act (row (:world accepted) :runs rid))))
    (is (seq (:members (row (:world accepted) :acts fresh))))
    (is (false? (step/run-tok-ok w 999999)))
    (is (false? (step/run-tok-ok (:world accepted) st)))
    (refused-raw w [18 999999 [deferred] s/am-one 7 fresh []])
    (refused-raw (:world accepted) [18 st [deferred] s/am-one 7 (:next-id (:world accepted)) []])
    (refused-raw w [18 st [deferred] 99 7 fresh []])
    (refused-raw w [18 st [] s/am-one 7 fresh []])
    (is (true? (engine/await-ok w r [consuming] s/am-one fresh)) "local await-ok omits outer D0 source-kind guard")
    (is (true? (engine/await-kind-refused w [consuming])))
    (refused-raw w [18 st [consuming] s/am-one 7 fresh []])
    (testing "a real cancellation cleanup slice is non-normal and cannot await"
      (let [w1 (accepted-step w [35 st])
            w2 (accepted-step w1 [18 st [deferred] s/am-one 8 (:next-id w1) []])
            w3 (accepted-step w2 [30 rid])
            w4 (accepted-step w3 [29 rid]), cleanup (row w4 :runs rid)]
        (is (= s/mode-unwinding (:mode cleanup)))
        (is (:slice cleanup))
        (is (true? (engine/in-cleanup w4 st)))
        (is (false? (engine/run-normal cleanup)))
        (refused-raw w4 [18 st [deferred] s/am-one 7 (:next-id w4) []])))))
