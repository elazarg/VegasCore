module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Relaxation.BarrierInformation
public import Vegas.EventGraph.Information.CompletionObservation
public import Vegas.EventGraph.Canonical.PrefixRestriction
public import Vegas.EventGraph.Scheduler.Basic

@[expose] public section

/-! # What a player sees of the completion of an event

A player remembers its own actions and sees the results that are visible to it. If the event
belongs to the player or to chance, this determines the whole step: the player can compute the
next configuration from the previous one and from what it has seen
(`Vegas.EventGraph.completeSeen_of_step`).
-/

noncomputable section

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- The action that a player remembers having taken at an event. -/
def recalledAction {who : Player} (event : graph.EventId)
    (observation : graph.PlayerObservation who) : Option (graph.Action event) :=
  (observation.ownActions.find? (fun record => record.event = event)).bind fun record =>
    if equal : record.event = event then
      record.decision.map (cast (congrArg graph.Action equal))
    else none

/-- A player remembers its action at every event of its own that is complete. If it was already
disqualified, it did not act. -/
theorem recalledAction_of_mem (config : graph.Config) {event : graph.EventId} {who : Player}
    (owned : graph.actor? event = some who) (decision : Option (graph.Action event))
    (value : (graph.outputLayout event).Value)
    (present : completion graph event decision value ∈ config.history) :
    recalledAction event (graph.playerObserve who config) = decision := by
  let record := completion graph event decision value
  have only (earlier : graph.Completion)
      (member : earlier ∈ graph.ownCompletions who config.history)
      (matching : earlier.event = event) : earlier = record :=
    List.inj_on_of_nodup_map config.history_nodup
      ((mem_ownCompletions who config.history earlier).1 member).1 present matching
  unfold recalledAction
  change ((graph.ownCompletions who config.history).find? _).bind _ = _
  cases found : (graph.ownCompletions who config.history).find?
      (fun earlier => earlier.event = event) with
  | none =>
      cases decision with
      | none => rfl
      | some action =>
          have recalled : record ∈ graph.ownCompletions who config.history :=
            (mem_ownCompletions who config.history record).2 ⟨present, owned, rfl⟩
          exact (List.find?_eq_none.mp found record recalled (by
            simp only [record, completion, decide_true])).elim
  | some earlier =>
      have same := only earlier (List.mem_of_find?_eq_some found) (by
        simpa only [decide_eq_true_eq] using List.find?_some found)
      rw [same, Option.bind_some, dite_eq_left (show record.event = event from rfl)]
      exact Option.map_id_apply

/-- Nobody remembers an action at an event of another player or of chance. -/
theorem recalledAction_of_not_actor (config : graph.Config) {event : graph.EventId} {who : Player}
    (other : graph.actor? event ≠ some who) :
    recalledAction event (graph.playerObserve who config) = none := by
  unfold recalledAction
  change ((graph.ownCompletions who config.history).find? _).bind _ = _
  rw [List.find?_eq_none.mpr, Option.bind_none]
  intro record member matching
  have same : record.event = event := by simpa only [decide_eq_true_eq] using matching
  exact other (same ▸ ((mem_ownCompletions who config.history record).1 member).2.1)

/-- What a player sees of the completion of an event: its own action and the visible result. -/
def seenCompletion {who : Player} (event : graph.EventId)
    (observation : graph.PlayerObservation who) :
    Option (graph.Action event) × Option (graph.outputLayout event).Value :=
  (recalledAction event observation, observation.store (.inr event))

/-- Later steps do not change what a player has seen of an event. -/
theorem seenCompletion_of_path (who : Player) {before next after : graph.Config}
    (event : graph.EventId) (ready : before.cut.Ready event) (action : graph.Action event)
    (moved : next ∈ (before.step event ready action).support)
    (path : Relation.ReflTransGen Config.Step next after) :
    seenCompletion event (graph.playerObserve who after) =
      seenCompletion event (graph.playerObserve who next) := by
  obtain ⟨value, output, history⟩ := before.step_completion event ready action next moved
  obtain ⟨extra, retained⟩ := Config.Step.path_history_prefix path
  have inNext : completion graph event (before.actualDecision event action) value ∈
      next.history := by
    rw [history]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have inAfter : completion graph event (before.actualDecision event action) value ∈
      after.history := by
    rw [← retained]
    exact List.mem_append_left _ inNext
  apply Prod.ext
  · change recalledAction event _ = recalledAction event _
    by_cases owned : graph.actor? event = some who
    · rw [recalledAction_of_mem after owned _ value inAfter,
        recalledAction_of_mem next owned _ value inNext]
    · rw [recalledAction_of_not_actor after owned, recalledAction_of_not_actor next owned]
  · change graph.playerStore who after.store (.inr event) =
      graph.playerStore who next.store (.inr event)
    by_cases visible : graph.fieldVisibleTo who (.inr event)
    · rw [graph.playerStore_of_visible who _ _ visible, graph.playerStore_of_visible who _ _
        visible, show next.store (.inr event) = some value from output]
      exact Config.Step.path_store_of_some path _ _ output
    · rw [graph.playerStore_of_hidden who _ _ visible, graph.playerStore_of_hidden who _ _ visible]

/-- Complete an event from what a player has seen of it. If the player remembers no action, any
action gives the same step, and `fallback` is used. -/
def completeSeen (event : graph.EventId) (fallback : graph.Action event) (config : graph.Config)
    (seen : Option (graph.Action event) × Option (graph.outputLayout event).Value) :
    graph.Config :=
  if ready : config.cut.Ready event then
    seen.2.elim config fun value => config.complete event ready (seen.1.getD fallback) value
  else config

section Seen

variable {who : Player} {event : graph.EventId}
  (sees : ∀ owner, graph.actor? event = some owner → owner = who)

omit [DecidableEq Player] in
include sees in
/-- The result of the player's own event, or of a random draw, is visible to the player. -/
private theorem visible_of_sees : graph.fieldVisibleTo who (.inr event) := by
  change (graph.outputLayout event).VisibleTo who
  cases owned : graph.actor? event with
  | some owner =>
      obtain rfl := sees owner owned
      exact EventCode.output_visible_of_actor (graph.nodes event) owner owned
  | none =>
      have shown := EventCode.output_public_of_actor_none (graph.nodes event) owned
      cases kind : graph.outputLayout event <;>
        simp_all [EventField.IsPublic, EventField.VisibleTo]

include sees in
/-- The remembered action gives the step that was taken. -/
theorem step_recalledAction (config : graph.Config) (ready : config.cut.Ready event)
    (fallback action : graph.Action event) {next : graph.Config}
    (moved : next ∈ (config.step event ready action).support) :
    config.step event ready
        ((recalledAction event (graph.playerObserve who next)).getD fallback) =
      config.step event ready action := by
  cases owned : graph.actor? event with
  | none =>
      exact congrArg (config.step event ready)
        ((graph.nodes event).action_eq_of_actor_none owned _ action)
  | some owner =>
      obtain rfl := sees owner owned
      by_cases inactive : owner ∈ config.disqualified
      · exact config.step_eq_of_disqualified event ready owner owned inactive _ _
      · obtain ⟨value, _, history⟩ := config.step_completion event ready action next moved
        rw [config.actualDecision_of_active event owner owned inactive action] at history
        rw [recalledAction_of_mem next owned (some action) value (by
          rw [history]
          exact List.mem_append_right _ (List.mem_singleton_self _)), Option.getD_some]

include sees in
/-- **The player sees the whole step.** -/
theorem completeSeen_of_step (config : graph.Config) (ready : config.cut.Ready event)
    (fallback action : graph.Action event) {next : graph.Config}
    (moved : next ∈ (config.step event ready action).support) :
    completeSeen event fallback config (seenCompletion event (graph.playerObserve who next)) =
      next := by
  have again := moved
  rw [← step_recalledAction sees config ready fallback action moved, Config.step,
    PMF.support_map] at again
  obtain ⟨value, _, same⟩ := again
  have output : (graph.playerObserve who next).store (.inr event) = some value := by
    refine (graph.playerStore_of_visible who _ _ (visible_of_sees sees)).trans ?_
    rw [← same]
    exact Config.complete_output_same ..
  simp only [completeSeen, dite_eq_left ready, seenCompletion, output, Option.elim_some]
  exact same

end Seen

end Vegas.EventGraph
