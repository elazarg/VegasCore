module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveInvariant
public import Vegas.Ledger.Contract.HandleInvariant
public import Vegas.Ledger.Execution.Application

@[expose] public section

/-! # Immutable binding provenance in raw ledger histories

Successful bindings and accepted handles retain their exact candidate meanings
through arbitrary player responses, inclusion, expiry and automatic completion.
-/

noncomputable section

namespace Vegas.Ledger

open EventGraph GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Arbitrary responses, admissions and environment commands preserve binding
provenance in the single reactive application, including automatic completion. -/
theorem reactiveBindingInvariant (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :
    (reactiveApplication timeouts leaks).Invariant State.BindingInvariant where
  submit state who material valid := by
    apply submitStep_bindingInvariant _ _ who material.call.packet
    rw [material.call.register_eq]
    cases material.call.registrationCommand who with
    | none => exact valid
    | some command => exact privateStep_bindingInvariant state valid who command
  handle state message next valid accepted := by
    obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_call accepted
    rw [← nextEq]
    exact (handle_bindingInvariant timeouts state onLedger ⟨message.id, message.payload.call⟩
      valid handled).drain
  environment state command next valid reached := by
    change next ∈ ((environmentStep timeouts state command).map State.drain).support at reached
    obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ reached
    exact (environmentStep_bindingInvariant timeouts state onLedger command valid moved).drain

/-- Exact binding provenance holds at every initialized raw history, including
deviations and builder choices outside a reserved ledger. -/
theorem reactiveBindingInvariant_history (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (builder : (reactiveApplication timeouts leaks).Builder) {state}
    (trace : ((reactiveApplication timeouts leaks).protocol
      (inputs.map State.initial) horizon builder).Trace state) :
    ReactiveApplication.stateInvariant State.BindingInvariant state :=
  (reactiveBindingInvariant timeouts leaks).history (inputs.map State.initial) horizon builder
    (fun state member => by
      obtain ⟨input, _, rfl⟩ := PMF.support_map .. ▸ member
      exact State.initial_bindingInvariant input) trace

end Vegas.Ledger
