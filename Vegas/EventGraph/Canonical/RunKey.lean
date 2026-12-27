module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Scheduler.DecisionTwin
public import Vegas.EventGraph.Scheduler.NormalizedPolicy
public import Vegas.EventGraph.Canonical.Distribution

@[expose] public section

/-! # Order-free execution keys and the observations they determine -/

noncomputable section

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- The order-free key of a configuration: its cut, store and completion records. -/
abbrev RunKey :=
  graph.order.Cut × (Store graph.layout × (graph.EventId → Option graph.Completion))

/-- The order-free key of a configuration with the decisions of its disqualified
players erased. -/
def erasedKey (config : graph.Config) := runKey config.erase

/-- Completing one event maps configurations with one key to configurations
with one key. -/
theorem runKey_complete_congr {left right : graph.Config} (same : runKey left = runKey right)
    (event : graph.EventId) (leftReady : left.cut.Ready event)
    (rightReady : right.cut.Ready event) (action : graph.Action event)
    (value : (graph.outputLayout event).Value) :
    runKey (left.complete event leftReady action value) =
      runKey (right.complete event rightReady action value) := by
  have cut : left.cut = right.cut := congrArg Prod.fst same
  have store : left.store = right.store := congrArg (fun key => key.2.1) same
  have records : completionOf left = completionOf right := congrArg (fun key => key.2.2) same
  have disqualified := disqualified_eq_of_completionOf_eq records
  have decision : left.actualDecision event action = right.actualDecision event action := by
    simp only [Config.actualDecision, disqualified]
  simp only [runKey, storeRecall]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext member
    simp only [Config.complete_cut, EventOrder.Cut.mem_complete, cut]
  · simp only [store_complete, store]
  · simp only [completionOf_complete, records, decision]

/-- The erased key is read from the key. -/
theorem erasedKey_congr {left right : graph.Config} (same : runKey left = runKey right) :
    erasedKey left = erasedKey right := by
  have records : completionOf left = completionOf right := congrArg (fun key => key.2.2) same
  have disqualified := disqualified_eq_of_completionOf_eq records
  have store : left.store = right.store := congrArg (fun key => key.2.1) same
  have cut : left.cut = right.cut := congrArg Prod.fst same
  simp only [erasedKey, runKey, storeRecall]
  refine Prod.ext cut (Prod.ext store ?_)
  funext event
  change completionOf left.erase event = completionOf right.erase event
  rw [completionOf_erase, completionOf_erase, records, disqualified]

/-- A player's normalized observation of any configuration with a given key. -/
def keyView (who : Player) (key : RunKey graph) : Option (graph.PlayerObservation who) :=
  open scoped Classical in
  if found : ∃ config : graph.Config, runKey config = key then
    some (graph.normalizeObservation who (graph.playerObserve who found.choose))
  else none

theorem keyView_runKey (who : Player) (config : graph.Config) :
    keyView who (runKey config) =
      some (graph.normalizeObservation who (graph.playerObserve who config)) := by
  have found : ∃ other : graph.Config, runKey other = runKey config := ⟨config, rfl⟩
  unfold keyView
  rw [dite_eq_left found]
  exact congrArg some (normalizeObservation_playerObserve_congr who
    (congrArg Prod.snd found.choose_spec))

/-- Configurations whose keys look alike to a player store alike every field
visible to that player. -/
theorem store_visible_of_keyView (who : Player)
    {left right : graph.Config}
    (views : keyView who (runKey left) = keyView who (runKey right)) {field : graph.Field}
    (visible : graph.fieldVisibleTo who field) : left.store field = right.store field := by
  rw [keyView_runKey, keyView_runKey] at views
  have stores := congrArg (fun observation : graph.PlayerObservation who => observation.store)
    (Option.some.inj views)
  rw [normalizeObservation_playerObserve, normalizeObservation_playerObserve] at stores
  simp only at stores
  have atField := congrFun stores field
  rwa [playerStore_of_visible (visible := visible),
    playerStore_of_visible (visible := visible)] at atField

/-- Forgetting only the additional program-order prerequisites preserves the
normalized semantic view of a source information prefix. -/
theorem keyView_fromSequentialConfig (graph : Vegas.EventGraph Player L) (who : Player)
    (config : graph.sequentialize.Config) :
    keyView who (runKey (graph.fromSequentialConfig config)) = keyView who (runKey config) := by
  rw [keyView_runKey, keyView_runKey]
  congr 1
  apply EventPlayerObservation.ext
  · rfl
  · funext field
    cases field <;> rfl
  · rfl
  · rfl

end Vegas.EventGraph
