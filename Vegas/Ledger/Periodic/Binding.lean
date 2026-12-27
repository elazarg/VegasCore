module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.RecordedBinding
public import Vegas.Ledger.Periodic.CallSettlement
public import Vegas.Ledger.Periodic.CandidateSupply

@[expose] public section

/-! # Binding a chosen value from a periodic callback after arbitrary traffic -/

noncomputable section
namespace Vegas.EventGraphRuntime.PeriodicService

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "rt" => timeouts graph
local notation "app" => reactiveApplication rt leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks

/-- The owner's observable least fresh slot suffices to bind any typed value
at a timely solitary turn. Every completion retaining this response records its
actual handle and the chosen binding, regardless of the other players' packets. -/
theorem fresh_binding_secures_value (c : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some c))
    (owner : Player) (acting : c.actor = some owner)
    (event : graph.EventId) (payload : L.Ty) (value : L.Val payload)
    (solitary : graph.Solitary event)
    (layout : graph.outputLayout event = .binding owner payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .bind owner payload)
    (active : owner ∉ c.execution.application.config.disqualified)
    (ready : c.execution.application.publicView.EventReady event)
    (fits : c.execution.application.publicView.InclusionFitsDeadline rt (fun _ => 1) event) :
    ∃ serial ≤ c.execution.application.clock / 2,
      reactiveFreshSlot (c.execution.observe (app) owner).application = some serial ∧
      let action := reactiveBinding rt leaks owner event payload (.success value) serial
      let entry := respondEntry rt leaks c.execution owner action
      ∀ (later : (app).Control),
        ((app).protocol startLaw horizon schedule).Trace (some later) →
        entry ∈ later.execution.logs owner →
        event ∈ later.execution.application.config.cut.completed →
        later.execution.application.accepted (.inr event) = some (owner, .prepared serial) ∧
        (⟨.inr event, layout⟩ : FieldRef graph.layout (.binding owner payload)).get?
          later.execution.application.config.store = some (.success value) := by
  obtain ⟨serial, small, selected⟩ := fresh_slot_le_half_clock c trace owner acting
  have fresh := reactiveFreshSlot_spec _ serial selected
  have call := timely_binding_on_fresh_slot c trace owner event payload value layout code serial
    fresh active ready (fun _ => 1) fits
  refine ⟨serial, small, selected, ?_⟩
  intro action entry later legal remembered done
  let material := bindingSubmission owner event payload (.success value) serial
  let message := sentEnvelope rt leaks c.execution owner material
  have applied := accepted_call_of_completed later legal owner event solitary
    (nodeView_bind_actor layout code) entry remembered message call done
  have installed := applied.binding_handle _ event (owner, .prepared serial) rfl
  have known := recalled_binding_candidate startLaw horizon schedule later legal owner event
    payload value serial entry remembered fresh rfl
  have invariant := reactiveBindingInvariant_history rt leaks inputLaw horizon schedule legal
  exact ⟨installed, invariant.opening_stored ⟨.inr event, layout⟩ _ value installed known⟩

end Vegas.EventGraphRuntime.PeriodicService
