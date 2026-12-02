module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicServiceReceipts

@[expose] public section

/-! # Age of pending packets after periodic processing -/

noncomputable section

namespace Vegas.EventGraphRuntime.PeriodicService

open EventGraphRuntime Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "app" => (reactiveApplication (timeouts graph)) leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks

private theorem pending_not_receipted (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (message : Message Player (app).Payload) (pending : message ∈ control.execution.network.pending)
    (accepted : Bool) (receipt : (message.id, accepted) ∈ control.execution.receipts) : False := by
  have published : message.id ∈ control.execution.network.ledger.map Message.id := by
    rw [← (app).receipt_identifiers_history startLaw horizon schedule control trace]
    exact List.mem_map.mpr ⟨(message.id, accepted), receipt, rfl⟩
  have distinct := (app).idsDistinct_history schedule startLaw horizon trace
  change ((control.execution.network.pending ++ control.execution.network.ledger).map
    Message.id).Nodup at distinct
  rw [List.map_append] at distinct
  exact List.disjoint_of_nodup_append distinct (List.mem_map_of_mem pending) published

/-- A submission still in the queue has not reached the end of its next block. -/
theorem pending_before_block_end (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs owner)
    (message : Message Player (app).Payload) (emitted : entry.emitted = some message)
    (pending : message ∈ control.execution.network.pending) :
    control.execution.environmentRecall.length <
      (entry.beforeView.application.publicView.clock + 1) * width + packetBudget := by
  apply Nat.lt_of_not_ge
  intro processed
  obtain ⟨accepted, receipt⟩ := emission_receipt_at_block control trace owner entry recorded
    message emitted processed
  exact pending_not_receipted control trace message pending accepted receipt

/-- Once the cycle's processing block has elapsed, no packet emitted
before that cycle can still be pending. This also holds at active callbacks. -/
theorem pending_entry_clock_ge (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (cycle : Nat)
    (processed : cycle * width + packetBudget ≤ control.execution.environmentRecall.length)
    (owner : Player) (entry : (app).PlayerEntry) (recorded : entry ∈ control.execution.logs owner)
    (message : Message Player (app).Payload) (emitted : entry.emitted = some message)
    (pending : message ∈ control.execution.network.pending) :
    cycle ≤ entry.beforeView.application.publicView.clock := by
  apply Nat.le_of_not_gt
  intro old
  have cut : (entry.beforeView.application.publicView.clock + 1) * width +
      packetBudget ≤ control.execution.environmentRecall.length :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right width old) packetBudget).trans processed
  exact (Nat.not_le_of_lt (pending_before_block_end control trace owner entry recorded message
    emitted pending)) cut

end Vegas.EventGraphRuntime.PeriodicService
