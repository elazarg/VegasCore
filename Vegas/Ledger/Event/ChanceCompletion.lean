module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.ChanceContinuation
public import Vegas.Ledger.Contract.Drain

@[expose] public section

/-! # Graph configuration at the first completion of a solitary chance event -/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
    {graph : Vegas.EventGraph Player L}

/-- The first completed sampling boundary has precisely the graph-step configuration
distribution followed by deterministic automatic completion. -/
theorem chance_completed_config_distribution
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (serial : graph.ActorSerial)
    (builder : (reactiveApplication deadlines leaks).Builder)
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (event : graph.EventId) (ownerless : graph.actor? event = none)
    (solitary : graph.Solitary event) (count : Nat)
    (before : (reactiveApplication deadlines leaks).Execution)
    (ready : before.application.config.cut.Ready event)
    (completed : ∀ final ∈ ((reactiveApplication deadlines leaks).runUntil builder players
      (fun final => event ∈ final.application.config.cut.completed) count before).support,
      event ∈ final.application.config.cut.completed) :
    ((reactiveApplication deadlines leaks).runUntil builder players
      (fun final => event ∈ final.application.config.cut.completed) count before).map
        (fun final => final.application.config) =
      (before.application.config.step event ready
        (EventCode.actionOfActorNone (graph.nodes event) ownerless)).map State.drainConfig := by
  let action := EventCode.actionOfActorNone (graph.nodes event) ownerless
  let recover := fun output : Option (graph.outputLayout event).Value =>
    output.elim before.application.config (fun value =>
      State.drainConfig (before.application.config.complete event ready action value))
  have raw := chance_completed_output_distribution deadlines leaks serial builder players event
    ownerless
    solitary count before ready completed
  have projected := congrArg (PMF.map recover) raw
  simp only [PMF.map_comp] at projected
  refine Eq.trans (map_congr_on_support _ ?_) (projected.trans (map_congr_on_support _ ?_))
  · intro after reached
    have clear (other : graph.EventId) (eligible : before.application.AutomaticReady other) :
        False := by
      obtain rfl := solitary _ eligible.1 ready
      obtain ⟨owner, acting, _⟩ := eligible.owned
      rw [ownerless] at acting
      contradiction
    obtain ⟨choice, onLedger, primary, drained⟩ := runUntil_completed_primary_drain deadlines leaks
      builder players event count before after ready (fun _ other => solitary _ other ready)
      clear reached (completed after reached)
    obtain rfl := (graph.nodes event).action_eq_of_actor_none ownerless action choice
    rw [Config.step, PMF.support_map] at primary
    obtain ⟨value, _, applied⟩ := primary
    have stored : onLedger.config.store (.inr event) = some value := by
      rw [← applied]
      exact Config.complete_output_same ..
    have finalStored := Config.Step.path_store_of_some onLedger.drain_graph_steps _ _ stored
    change _ = recover (after.application.config.outputs event)
    rw [drained]
    change _ = recover (onLedger.drain.config.store (.inr event))
    rw [finalStored, onLedger.drain_config_eq, ← applied]
    rfl
  · intro next reached
    rw [Config.step, PMF.support_map] at reached
    obtain ⟨value, _, rfl⟩ := reached
    change recover ((before.application.config.complete event ready action value).outputs event) = _
    rw [Config.complete_output_same]
    rfl

end Vegas.Ledger
