module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.AuthenticatedPacket
public import Vegas.Ledger.Response.DecisionFacts
public import Vegas.Ledger.Contract.CompletionObservation
public import Vegas.Ledger.Contract.PublicState
public import Vegas.EventGraph.Information.ObservationStep

@[expose] public section

/-! # Binding with a fresh private candidate after arbitrary traffic -/

noncomputable section

namespace Vegas.Ledger

section

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}

local notation "app" => reactiveApplication deadlines leaks

/-- A remembered binding on a then-fresh slot fixed its private opening,
even if this player had already exhausted other slots. -/
theorem recalled_binding_candidate (initial : PMF (app).State) (horizon : Nat)
    (builder : (app).Builder) (control : (app).Control)
    (trace : ((app).protocol initial horizon builder).Trace (some control))
    (owner : Player) (event : graph.EventId) (payload : L.Ty) (value : L.Val payload)
    (serial : Nat) (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs owner)
    (fresh : entry.beforeView.application.candidates (.prepared serial) = .fresh)
    (chosen : entry.action = reactiveBinding deadlines leaks owner event payload (.success value)
      serial) :
    control.execution.application.candidates.lookup (owner, .prepared serial) =
      .openable ⟨payload, value⟩ := by
  let response := reactiveBinding deadlines leaks owner event payload (.success value) serial
  apply (openingFactInvariant deadlines leaks ⟨(owner, .prepared serial), ⟨payload, value⟩⟩
    ).of_recalled_action owner (fun view x =>
      view.application.candidates (.prepared serial) = .fresh ∧ x = response) _
    initial horizon builder control trace entry recorded ⟨fresh, chosen⟩
  rintro e _ ⟨available, rfl⟩
  let material := (bindingSubmission owner event payload (.success value) serial).prepared
  have registered : (material.register e.application owner).candidates.lookup
      (owner, .prepared serial) = .openable ⟨payload, value⟩ := by
    change e.application.candidates.lookup (owner, .prepared serial) = .fresh at available
    simp only [material, PreparedPacket.register, ↓reduceIte,
      CommitmentCandidates.lookup_prepare_self, available]
  change (submitStep (material.register e.application owner) owner material.packet
    ).candidates.lookup (owner, .prepared serial) = _
  rw [submitStep_lookup_of_not_fresh _ _ _ _ (by rw [registered]; simp), registered]

/-- At any legal prefix, any available prepared serial can carry a timely
binding. No previous client strategy or canonical choice of slot is required. -/
theorem timely_binding_on_fresh_slot {inputs : PMF graph.Inputs} {horizon : Nat}
    {builder : (app).Builder} (c : (app).Control)
    (trace : ((app).protocol (inputs.map State.initial) horizon builder).Trace (some c))
    (owner : Player) (event : graph.EventId) (payload : L.Ty) (value : L.Val payload)
    (layout : graph.outputLayout event = .binding owner payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .bind owner payload) (serial : Nat)
    (fresh : c.execution.application.candidates.lookup (owner, .prepared serial) = .fresh)
    (active : owner ∉ c.execution.application.config.disqualified)
    (ready : c.execution.application.publicView.EventReady event)
    (bound : graph.EventId → Nat)
    (fits : c.execution.application.publicView.InclusionFitsDeadline deadlines bound event) :
    let response := reactiveBinding deadlines leaks owner event payload (.success value) serial
    let message := sentEnvelope deadlines leaks c.execution owner
      (bindingSubmission owner event payload (.success value) serial)
    TimelyPacket owner event bound
      (respondEntry deadlines leaks c.execution owner response) message := by
  intro response message
  have valid := reactiveBindingInvariant_history deadlines leaks inputs horizon builder trace
  have vacant : c.execution.application.accepted (.inr event) = none := by
    cases installed : c.execution.application.accepted (.inr event) with
    | none => rfl
    | some candidate =>
      exact False.elim (((c.execution.application.publicView_eventReady event).mp ready).1
        (valid.toAssociationInvariant.accepted_complete event candidate installed))
  refine ⟨rfl, rfl, rfl, ready, fits, message.payload.certificate, ?_, Or.inl rfl⟩
  have credential := reactiveApplication_packet_credential deadlines leaks c.execution.application
    owner (c.execution.network.known owner)
    (bindingSubmission owner event payload (.success value) serial)
  change c.execution.application.publicView.BindingIncludable deadlines
    ⟨message.id, .commitment event (owner, .prepared serial)⟩ ∧ message.payload.credential
      = some ⟨event⟩
  refine ⟨?_, credential.trans (c.execution.application.publicView.credentialFor_of_eventReady
    _ event rfl ready)⟩
  simp only [PublicView.BindingIncludable, nodeView_eq_bind layout code]
  exact ⟨active, ready, fits.withinDeadline, by trivial, by trivial, vacant,
    fun field installed => valid.accepted_fixed field _ installed fresh⟩

end

section

/-! ## Inclusion of arbitrary private commitment material

The submitted packet is opaque. Missing and mistyped opening material both
produce the typed failed binding, while retaining their distinct private raw
catalog entries. Acceptance and its receipt do not certify hidden usability.
-/

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

theorem submitted_bindingResult (execution : (reactiveApplication deadlines leaks).Execution)
    (who : Player) (event : graph.EventId) (payload : L.Ty) (serial : Nat)
    (opening : Option (Raw L))
    (fresh : execution.application.candidates.lookup (who, .prepared serial) = .fresh) :
    let response : (reactiveApplication deadlines leaks).Action :=
      ⟨some ⟨⟨.commitment event (who, .prepared serial), opening⟩, .none⟩⟩
    (execution.respond (reactiveApplication deadlines leaks) who
      response).application.bindingResult
      (who, .prepared serial) payload =
      (opening.bind fun raw => raw.as? payload).elim .failure PublicationResult.success := by
  cases opening with
  | none =>
      change (submitStep execution.application who
        (.commitment event (who, .prepared serial))).bindingResult _ _ = _
      rw [submitStep_bindingResult]
      simp only [State.bindingResult, fresh, Option.bind_none, Option.elim_none]
  | some raw =>
      change (submitStep (PreparedPacket.register
        ⟨.commitment event (who, .prepared serial), some raw⟩ execution.application who) who
          (.commitment event (who, .prepared serial))).bindingResult _ _ = _
      rw [submitStep_bindingResult]
      simp only [PreparedPacket.register, ↓reduceIte, State.bindingResult,
        CommitmentCandidates.lookup_prepare_self, fresh, Option.bind_some]

end

end Vegas.Ledger
