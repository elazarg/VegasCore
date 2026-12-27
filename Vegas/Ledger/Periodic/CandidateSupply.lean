module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Periodic.ActivationRecall
public import Vegas.Ledger.Response.CandidateBudget

@[expose] public section

/-! # Fresh prepared candidates after arbitrary periodic traffic -/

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

/-- The previous responses of a player at a callback fit in the strictly
earlier odd cycles, even when every response was an arbitrary raw deviation. -/
theorem recall_length_le_half_clock (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (who : Player) (active : control.actor = some who) :
    (control.execution.logs who).length ≤ control.execution.application.clock / 2 := by
  classical
  let clocks := (control.execution.logs who).map
    (fun entry => entry.beforeView.application.publicView.clock)
  let slots := Finset.range (control.execution.application.clock / 2)
  have subset : clocks.toFinset ⊆ slots.image (fun n => 2 * n + 1) := by
    intro k member
    obtain ⟨entry, logged, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨origin, ⟨legal⟩, acting, viewed⟩ :=
      (app).recorded_response_prefix startLaw horizon schedule control trace who entry logged
    obtain ⟨cycle, odd, clock, _⟩ := active_callback origin legal who acting
    have eq : entry.beforeView.application.publicView.clock = cycle := viewed ▸ clock
    have before := recalled_clock_lt_at_callback control trace who active entry logged
    rw [eq] at before ⊢
    exact Finset.mem_image.mpr ⟨cycle / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have bound := (Finset.card_le_card subset).trans Finset.card_image_le
  rwa [List.toFinset_card_of_nodup (recalled_clocks_nodup control trace who),
    List.length_map, Finset.card_range] at bound

/-- A finite menu containing serials through half the current clock always
contains a fresh candidate at the owner's callback. -/
theorem fresh_slot_le_half_clock (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (who : Player) (active : control.actor = some who) :
    ∃ serial, serial ≤ control.execution.application.clock / 2 ∧ reactiveFreshSlot
      (control.execution.observe (app) who).application = some serial := by
  obtain ⟨serial, bound, fresh⟩ := reactiveFreshSlot_le_recall rt leaks control.execution who
    (candidateRecall_history rt leaks inputLaw horizon schedule trace)
  exact ⟨serial, bound.trans (recall_length_le_half_clock control trace who active), fresh⟩

end Vegas.EventGraphRuntime.PeriodicService
