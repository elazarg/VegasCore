module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMonitoring

@[expose] public section

/-! # Observing a pending packet without restricting later play

The watcher samples a pending packet with probability one half. Other players
sample all pending identifiers. Whatever the watcher and every later player do,
the observed packet stays in the watcher's report.
-/

noncomputable section

namespace InteractionTests.ReactiveMonitoring

open Interaction GameTheory.Math.Probability

abbrev app : ReactiveApplication (Fin 3) where
  State := Bool
  Payload := Nat
  Submission := Nat
  EnvironmentCommand := Unit
  LocalObservation := Bool
  PublicObservation := Bool
  packet := fun _ _ _ => id
  submit state _ _ := state
  handle ready _ := if ready then some ready else none
  environment _ _ := PMF.pure true
  observePlayer ready _ := ready
  observePublic := id
  observePending who view := if who = 2 then
    mix (1 / 2) (by norm_num) (by norm_num)
      (PMF.pure (view.pending.map Message.id).toFinset) (PMF.pure ∅)
    else PMF.pure (view.pending.map Message.id).toFinset

def sent : app.Execution :=
  (ReactiveApplication.Execution.initial app false).respond app 0 ⟨some 7⟩

def message : Message (Fin 3) Nat := ⟨(0, 0), 7⟩

private theorem sampling_half :
    ((app.observePending 2 (sent.observationContext _)).toOuterMeasure
      {selected | (0, 0) ∈ selected}).toReal =
      (1 / 2 : ℝ) := by
  change ((mix (1 / 2) (by norm_num) (by norm_num)
    (PMF.pure {(0, 0)}) (PMF.pure ∅)).toOuterMeasure _).toReal = _
  rw [← expect_indicator,
    expect_mix _ _ _ _ _ _ (payoffIntegrable_pure _ _) (payoffIntegrable_pure _ _),
    expect_pure, expect_pure]
  norm_num

/-- All future policies and commands leave at least one-half probability that
the packet is in the watcher's report. -/
theorem half_observation_after_arbitrary_continuation
    (players : Fin 3 → app.Policy) (scheduler : app.Scheduler) (count : Nat) :
    (1 / 2 : ℝ) ≤ (((app.observationRound players 2 sent).bind
      (app.runRounds scheduler players count)).toOuterMeasure
        {final | message ∈ final.network.leaked 2}).toReal := by
  rw [← sampling_half]
  exact app.sampling_observed_lower players 2 sent (0, 0) message rfl (by decide)
    rfl (by simp [sent, ReactiveApplication.Execution.respond,
      ReactiveApplication.Execution.initial, MessageNetwork.empty, MessageNetwork.submit])
    scheduler count

/-- The ordinary recipient still learns the pending foreign packet. -/
theorem ordinary_pending_observation :
    app.observePending 1 (sent.observationContext _) = PMF.pure {(0, 0)} ∧
      (sent.network.learn 1 {(0, 0)}).leaked 1 = [message] := ⟨rfl, rfl⟩

end InteractionTests.ReactiveMonitoring
