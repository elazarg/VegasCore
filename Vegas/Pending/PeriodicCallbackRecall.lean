module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicServicePending
public import Vegas.Pending.PeriodicServiceOpportunity
public import Interaction.ReactiveProvenance

@[expose] public section

/-! # Recalled transmissions at periodic callbacks -/

noncomputable section

namespace Vegas.EventGraphRuntime.PeriodicService

open Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "app" => reactiveApplication (timeouts graph) leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks

private def RecallBefore (control : (app).Control) : Prop :=
  ∀ owner, ∀ entry ∈ control.execution.logs owner,
    entry.beforeView.application.publicView.clock * width + ownerSlot (roster := roster) owner + 1 +
      (if control.actor.isSome then 1 else 0) ≤ control.execution.environmentRecall.length

private theorem recallBefore_history {state}
    (history : ((app).protocol startLaw horizon schedule).Trace state) :
    state.elim True (RecallBefore (roster := roster)) := by
  induction history with
  | start => trivial
  | @extend source target prior joint legal reached ih =>
    change target ∈ ((app).transition startLaw horizon schedule source joint).support at reached
    cases source with
    | none =>
      obtain ⟨state, _, rfl⟩ := PMF.support_map .. ▸ reached
      intro owner entry member
      cases member
    | some control =>
      rcases control with ⟨remaining, actor, execution⟩
      cases actor with
      | some called =>
        cases (PMF.mem_support_pure_iff ..).mp reached
        intro owner entry member
        rw [(app).respond_environmentRecall]
        rcases (app).respond_entry_origin _ called owner _ entry member with old | ⟨rfl, view⟩
        · have before := ih owner entry old
          change _ + 1 ≤ execution.environmentRecall.length at before
          change _ + 0 ≤ execution.environmentRecall.length
          omega
        · obtain ⟨cycle, _, clock, cursor⟩ := active_callback _ prior owner rfl
          rw [view]
          change execution.application.clock * width + _ + 1 + 0 ≤ _
          change execution.application.clock = cycle at clock
          exact clock ▸ cursor.ge
      | none =>
        cases remaining with
        | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
        | succ remaining =>
          obtain ⟨selected, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
          obtain ⟨next, observed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          intro owner entry member
          rw [(app).environmentStep_recall execution next selected observed] at member
          have before := ih owner entry member
          rw [(app).environmentStep_environmentRecall execution next selected observed,
            List.length_append, List.length_singleton]
          change _ + 0 ≤ execution.environmentRecall.length at before
          split <;> omega

/-- At the owner's callback all of their remembered responses come from earlier
cycles. Each player has just one callback slot in an offered cycle. -/
theorem recalled_clock_lt_at_callback (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (active : control.actor = some owner)
    (entry : (app).PlayerEntry) (member : entry ∈ control.execution.logs owner) :
    entry.beforeView.application.publicView.clock < control.execution.application.clock := by
  obtain ⟨cycle, _, clock, cursor⟩ := active_callback control trace owner active
  have before := recallBefore_history trace owner entry member
  rw [active, cursor] at before
  rw [clock]
  change _ * 71 + _ + 1 + 1 ≤ cycle * 71 + _ + 1 at before
  omega

/-- A periodic callback begins with no pending message from its owner, even when
previous calls were malformed or repeatedly targeted the same event. -/
theorem pending_sender_ne_at_callback (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (active : control.actor = some owner)
    (message : Message Player (app).Payload)
    (member : message ∈ control.execution.network.pending) :
    message.sender ≠ owner := by
  intro same
  obtain ⟨entry, logged, _, _, emitted, _⟩ :=
    ((app).history_provenance startLaw horizon schedule trace).pending message member
  rw [same] at logged
  obtain ⟨cycle, _, clock, cursor⟩ := active_callback control trace owner active
  have processed : cycle * width + packetBudget ≤ control.execution.environmentRecall.length := by
    rw [cursor]
    unfold ownerSlot
    split <;> omega
  have late := pending_entry_clock_ge control trace cycle processed owner entry logged
    message emitted member
  have early := recalled_clock_lt_at_callback control trace owner active entry logged
  omega

end Vegas.EventGraphRuntime.PeriodicService
