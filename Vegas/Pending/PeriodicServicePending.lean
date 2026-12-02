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
  obtain ⟨accepted, receipt⟩ :=
    emission_receipt_at_block control trace owner entry recorded message emitted cut
  have published : message.id ∈ control.execution.network.ledger.map Message.id := by
    rw [← (app).receipt_identifiers_history startLaw horizon schedule control trace]
    exact List.mem_map.mpr ⟨(message.id, accepted), receipt, rfl⟩
  have distinct := (app).idsDistinct_history schedule startLaw horizon trace
  change ((control.execution.network.pending ++ control.execution.network.ledger).map
    Message.id).Nodup at distinct
  rw [List.map_append] at distinct
  exact List.disjoint_of_nodup_append distinct (List.mem_map_of_mem pending) published

end Vegas.EventGraphRuntime.PeriodicService
