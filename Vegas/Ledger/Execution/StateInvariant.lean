module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Invariant.History
public import Vegas.Ledger.Execution.Application
public import Vegas.Ledger.Contract.Store
public import Vegas.Ledger.Contract.AutomaticInvariant
public import Vegas.Ledger.Execution.GraphSteps

@[expose] public section

/-! # Reachability and stored values in reactive continuations -/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem reactiveStateInvariant (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : graph.Inputs) :
    (reactiveApplication deadlines leaks).Invariant (State.Invariant inputs) where
  submit state who material valid := by
    apply valid.copy
    · exact (submitStep_config _ who material.prepared.packet).trans
        (material.prepared.register_facts who state).1
    · exact congrArg PublicView.clock
        ((submitStep_publicView _ who material.prepared.packet).trans
          (material.prepared.register_facts who state).2)
    · exact congrArg PublicView.readySince
        ((submitStep_publicView _ who material.prepared.packet).trans
          (material.prepared.register_facts who state).2)
  handle state message next valid accepted := by
    obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_packet accepted
    rw [← nextEq]
    exact (handle_invariant deadlines state onLedger ⟨message.id, message.payload.packet⟩
      valid handled).drain
  environment state command next valid supported := by
    change next ∈ ((environmentStep deadlines state command).map State.drain).support at supported
    obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ supported
    exact (environmentStep_invariant deadlines state onLedger command valid moved).drain

theorem reactiveStoreInvariant (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (field : graph.Field)
    (value : (graph.layout field).Value) : (reactiveApplication deadlines leaks).Invariant
      (fun state => state.config.store field = some value) where
  submit state who material stored := by
    change (submitStep (material.prepared.register state who) who
      material.prepared.packet).config.store field = _
    rw [submitStep_config, (material.prepared.register_facts who state).1]
    exact stored
  handle state message next stored accepted := by
    obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_packet accepted
    rw [← nextEq]
    exact onLedger.drain_store_of_some field value
      (handle_store_of_some deadlines state onLedger ⟨message.id, message.payload.packet⟩ handled
        field value stored)
  environment state command next stored supported := by
    change next ∈ ((environmentStep deadlines state command).map State.drain).support at supported
    obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ supported
    exact onLedger.drain_store_of_some field value
      (environmentStep_store_of_some deadlines state onLedger command moved field value stored)

/-- Every successful application operation leaves automatic completion quiescent. -/
theorem reactiveQuiescentInvariant (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).Invariant
      (fun state => ∀ event, ¬ state.AutomaticReady event) where
  submit state who material clear := by
    have same : ((reactiveApplication deadlines leaks).submit state who material).config =
        state.config :=
      (submitStep_config _ who material.prepared.packet).trans
        (material.prepared.register_facts who state).1
    intro event eligible
    apply clear event
    simpa only [State.AutomaticReady, same] using eligible
  handle state message next _clear accepted := by
    obtain ⟨onLedger, _handled, nextEq⟩ := reactiveHandle_packet accepted
    rw [← nextEq]
    exact onLedger.drain_quiescent
  environment state command next _clear supported := by
    change next ∈ ((environmentStep deadlines state command).map State.drain).support at supported
    obtain ⟨onLedger, _moved, rfl⟩ := PMF.support_map .. ▸ supported
    exact onLedger.drain_quiescent

/-- Initialized ledger histories never leave an automatic completion pending. -/
theorem reactive_history_quiescent (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder) {state}
    (trace : ((reactiveApplication deadlines leaks).protocol
      (inputs.map State.initial) horizon builder).Trace state) :
    ReactiveApplication.stateInvariant (fun state : State graph =>
      ∀ event, ¬ state.AutomaticReady event) state := by
  apply (reactiveQuiescentInvariant deadlines leaks).history
    (inputs.map State.initial) horizon builder ?_ trace
  intro state supported
  obtain ⟨setup, _chosen, rfl⟩ := PMF.support_map .. ▸ supported
  intro event eligible
  obtain ⟨owner, _, inactive⟩ := eligible.owned
  exact Finset.notMem_empty owner inactive

/-- Every initialized ledger history satisfies the ledger invariant of some
supported setup: its configuration is reachable by the original graph rules,
exactly the ready strategic events carry an ready time, and no
timestamp lies in the future. This allows arbitrary player responses,
scheduling, and passive observations. -/
theorem reactive_history_invariant (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder) {state}
    (trace : ((reactiveApplication deadlines leaks).protocol
      (inputs.map State.initial) horizon builder).Trace state) :
    ReactiveApplication.stateInvariant (fun state : State graph =>
      ∃ setup ∈ inputs.support, state.Invariant setup) state := by
  let preserved : (reactiveApplication deadlines leaks).Invariant
      (fun state : State graph => ∃ setup ∈ inputs.support, state.Invariant setup) := {
    submit := by
      rintro state who material ⟨setup, supported, valid⟩
      exact ⟨setup, supported,
        (reactiveStateInvariant deadlines leaks setup).submit state who material valid⟩
    handle := by
      rintro state message next ⟨setup, supported, valid⟩ accepted
      exact ⟨setup, supported,
        (reactiveStateInvariant deadlines leaks setup).handle state message next valid accepted⟩
    environment := by
      rintro state command next ⟨setup, supported, valid⟩ reached
      exact ⟨setup, supported,
        (reactiveStateInvariant deadlines leaks setup).environment state command next valid
          reached⟩ }
  exact preserved.history (inputs.map State.initial) horizon builder (by
    intro state supported
    obtain ⟨setup, chosen, rfl⟩ := PMF.support_map .. ▸ supported
    exact ⟨setup, chosen, State.initial_invariant setup⟩) trace

end Vegas.Ledger
