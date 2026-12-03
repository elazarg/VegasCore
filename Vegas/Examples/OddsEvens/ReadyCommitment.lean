module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.FirstInclusion
public import Vegas.Pending.CertifiedBindingReadout
public import Vegas.Pending.ConfigDrain
public import Vegas.Pending.FirstTurnAction
public import Vegas.Pending.ForeignBindingTraffic

@[expose] public section

/-! # The periodic interval before Odd's ready commitment callback -/

noncomputable section

namespace Vegas.Examples.OddsEvensLedgerClient

open OddsEvens EventGraphRuntime EventGraph Interaction GameTheory.Math.Probability

local notation "schedule" => OddsEvensService.scheduler
local notation "leakRule" => OddsEvensService.leaks
local notation "horizon" => OddsEvensService.horizon
local notation "oddEvent" => eventId 1

private theorem phase_commands (execution : app.Execution) (cursor : Nat)
    (index : execution.environmentRecall.length = cursor)
    (pending : execution.network.pending = []) (lower : 143 ≤ cursor) (upper : cursor < 277) :
    (schedule execution.environmentRecall (execution.observeEnvironment app) =
      PMF.pure .wait ∧ cursor ≠ 212) ∨
      (∃ event, schedule execution.environmentRecall (execution.observeEnvironment app) =
        PMF.pure (.application (.expire event)) ∧ cursor < 212) ∨
      (schedule execution.environmentRecall (execution.observeEnvironment app) =
        PMF.pure (.application .advanceClock) ∧ cursor = 212) := by
  let view := execution.observeEnvironment app
  have offset : cursor - 142 + 142 = cursor := by omega
  have shifted := command_two_cycles_later view (cursor - 142)
  rw [offset] at shifted
  unfold OddsEvensService.scheduler PeriodicService.scheduler
  rw [index, shifted]
  obtain ⟨waiting, different⟩ | ⟨event, expiring, before⟩ | ⟨ticking, atTick⟩ :=
    quiet_calendar_commands view (cursor - 142) (wait_of_empty_queue execution pending) (by omega)
  · exact Or.inl ⟨congrArg PMF.pure waiting, by omega⟩
  · exact Or.inr (Or.inl ⟨event, congrArg PMF.pure expiring, by omega⟩)
  · exact Or.inr (Or.inr ⟨congrArg PMF.pure ticking, by omega⟩)

/-- Between queue processing and the next activation, every policy gives the
same execution. Only the scheduler log and the service clock change. -/
theorem before_ready_activation (bit : Bool) (origin : app.Execution) (start : Nat)
    (cursor : origin.environmentRecall.length = start) (lower : 143 ≤ start)
    (before : start ≤ 212) (config : origin.application.config = afterFirstCommitment bit)
    (clock : origin.application.clock = 2) (pending : origin.network.pending = [])
    (count : Nat) (bound : start + count ≤ 277) :
    ∃ e, (∀ players, app.runRounds schedule players count origin = PMF.pure e) ∧
      e.environmentRecall.length = start + count ∧
      e.application = {origin.application with clock := if 212 < start + count then 3 else 2} ∧
      e.network = origin.network ∧ e.logs = origin.logs := by
  induction count with
  | zero =>
    refine ⟨origin, fun _ => rfl, cursor, ?_, rfl, rfl⟩
    simp only [Nat.add_zero, ite_eq_right (show ¬ 212 < start by omega), ← clock]
    rfl
  | succ count ih =>
    obtain ⟨e, law, length, appEq, network, logs⟩ := ih (by omega)
    have state : e.application.config = afterFirstCommitment bit := appEq ▸ config
    have empty : e.network.pending = [] := network ▸ pending
    have ordered := phase_commands e _ length empty (by omega) (by omega)
    have alive : e.application.config.defaulted = ∅ := by
      rw [state]
      cases bit <;> decide
    have step (players : Player → app.Policy) :
        app.runRounds schedule players (count + 1) origin = app.round schedule players e := by
      rw [app.runRounds_add schedule players count 1 origin, law players, PMF.pure_bind]
      simp only [ReactiveApplication.runRounds, PMF.bind_pure]
    have stamp (cmd : app.Command) :
        (recordCommand e cmd).environmentRecall.length = start + (count + 1) := by
      rw [recordCommand_length, length]; omega
    have keep (nt : start + count ≠ 212) : e.application =
        {origin.application with clock := if 212 < start + (count + 1) then 3 else 2} := by
      rw [appEq]
      by_cases t : 212 < start + count
      · simp only [ite_eq_left t, ite_eq_left (show 212 < start + (count + 1) by omega)]
      · simp only [ite_eq_right t, ite_eq_right (show ¬ 212 < start + (count + 1) by omega)]
    rcases ordered with ⟨selected, nt⟩ | ⟨event, selected, lt⟩ | ⟨selected, tick⟩
    · refine ⟨recordCommand e .wait, ?_, stamp _, keep nt, network, logs⟩
      intro players
      rw [step, scheduled_wait_round _ _ selected]
    · have now : e.application.clock = 2 := by rw [appEq]; exact ite_eq_right (by omega)
      refine ⟨recordCommand e (.application (.expire event)), ?_, stamp _,
        keep (by omega), network, logs⟩
      intro players
      rw [step, scheduled_environment_round _ _ _ _ selected
        (early_expiry e.application alive (by omega) event)]
      rfl
    · have now : e.application.clock = 2 := by rw [appEq]; exact ite_eq_right (by omega)
      let next := {recordCommand e (.application .advanceClock) with
        application := {e.application with clock := e.application.clock + 1}}
      refine ⟨next, ?_, stamp _, ?_, network, logs⟩
      · intro players
        rw [step, scheduled_environment_round _ _ _ _ selected
          (reactiveApplication_tick_eq_pure timeouts leakRule e.application
            (no_automatic_ready e.application alive))]
      · change {e.application with clock := e.application.clock + 1} = _
        rw [now, appEq, ite_eq_left (show 212 < start + (count + 1) by omega)]

local notation "startLaw" => OddsEvensService.initial

end Vegas.Examples.OddsEvensLedgerClient
