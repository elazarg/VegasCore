module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.RecordedNativeCall

@[expose] public section

/-! # Binding with a fresh private candidate after arbitrary traffic -/

noncomputable section
namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- A remembered binding on a then-fresh slot fixed its private opening,
even if this player had already exhausted other slots. -/
theorem recalled_binding_candidate (initial : PMF (app).State) (horizon : Nat)
    (scheduler : (app).Scheduler) (control : (app).Control)
    (trace : ((app).protocol initial horizon scheduler).Trace (some control))
    (owner : Player) (event : graph.EventId) (payload : L.Ty) (value : L.Val payload)
    (serial : Nat) (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs owner)
    (fresh : entry.beforeView.application.candidates (.prepared serial) = .fresh)
    (chosen : entry.action = reactiveBinding timeouts leaks owner event payload (.success value)
      serial) :
    control.execution.application.candidates.lookup (owner, .prepared serial) =
      .openable ⟨payload, value⟩ := by
  let response := reactiveBinding timeouts leaks owner event payload (.success value) serial
  apply (openingFactInvariant timeouts leaks ⟨(owner, .prepared serial), ⟨payload, value⟩⟩
    ).of_recalled_action owner (fun view x =>
      view.application.candidates (.prepared serial) = .fresh ∧ x = response) _
    initial horizon scheduler control trace entry recorded ⟨fresh, chosen⟩
  rintro e _ ⟨available, rfl⟩
  let material := (bindingSubmission owner event payload (.success value) serial).call
  have registered : (material.register e.application owner).candidates.lookup
      (owner, .prepared serial) = .openable ⟨payload, value⟩ := by
    change e.application.candidates.lookup (owner, .prepared serial) = .fresh at available
    simp only [material, Submission.register, ↓reduceIte,
      CommitmentCandidates.lookup_prepare_self, available]
  change (submitStep (material.register e.application owner) owner material.packet
    ).candidates.lookup (owner, .prepared serial) = _
  rw [submitStep_lookup_of_not_fresh _ _ _ _ (by rw [registered]; simp), registered]

/-- At any legal prefix, any available prepared serial can carry a timely
binding. No previous client strategy or canonical choice of slot is required. -/
theorem timely_binding_on_fresh_slot {inputs : PMF graph.Inputs} {horizon : Nat}
    {scheduler : (app).Scheduler} (c : (app).Control)
    (trace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace (some c))
    (owner : Player) (event : graph.EventId) (payload : L.Ty) (value : L.Val payload)
    (layout : graph.outputLayout event = .binding owner payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .bind owner payload) (serial : Nat)
    (fresh : c.execution.application.candidates.lookup (owner, .prepared serial) = .fresh)
    (active : owner ∉ c.execution.application.config.defaulted)
    (ready : c.execution.application.publicView.EventReady event)
    (bound : graph.EventId → Nat)
    (fits : c.execution.application.publicView.InclusionFitsDeadline timeouts bound event) :
    let response := reactiveBinding timeouts leaks owner event payload (.success value) serial
    let message := sentEnvelope timeouts leaks c.execution owner
      (bindingSubmission owner event payload (.success value) serial)
    TimelyCall owner event bound
      (respondEntry timeouts leaks c.execution owner response) message := by
  intro response message
  have valid := reactiveBindingInvariant_history timeouts leaks inputs horizon scheduler trace
  have vacant : c.execution.application.accepted (.inr event) = none := by
    cases installed : c.execution.application.accepted (.inr event) with
    | none => rfl
    | some candidate =>
      exact False.elim (((c.execution.application.publicView_eventReady event).mp ready).1
        (valid.toAssociationInvariant.accepted_complete event candidate installed))
  refine ⟨rfl, rfl, rfl, ready, fits, message.payload.evidence, ?_, Or.inl rfl⟩
  have token := reactiveApplication_packet_token timeouts leaks c.execution.application owner
    (c.execution.network.known owner)
    (bindingSubmission owner event payload (.success value) serial)
  change c.execution.application.publicView.BindingIncludable timeouts
    ⟨message.id, .commitment event (owner, .prepared serial)⟩ ∧ message.payload.token = some ⟨event⟩
  refine ⟨?_, token.trans (c.execution.application.publicView.tokenFor_of_eventReady
    _ event rfl ready)⟩
  simp only [PublicView.BindingIncludable, nodeView_eq_bind layout code]
  exact ⟨active, ready, fits.withinDeadline, by trivial, by trivial, vacant,
    fun field installed => valid.accepted_fixed field _ installed fresh⟩

end Vegas.EventGraphRuntime
