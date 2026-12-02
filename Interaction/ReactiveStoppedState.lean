module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLocalContinuation
public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound

@[expose] public section

/-! # State projection of play up to a stopping set

A stopping set that reads only the state gives the same projected continuation
law from any two histories with that state.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

omit [Finite Principal] in
/-- A bounded value determined by the history's state extends to a bounded
value on all protocol states. -/
theorem exists_bounded_state_value
    (value : (menu.protocol initial horizon scheduler).History → ℝ)
    {bound : ℝ} (nonnegative : 0 ≤ bound)
    (bounded : ∀ history, |value history| ≤ bound)
    (same : value.FactorsThrough History.state) :
    ∃ read : app.ProtocolState → ℝ, (∀ state, |read state| ≤ bound) ∧
      ∀ history, read history.state = value history := by
  classical
  refine ⟨Function.extend History.state value (fun _ => 0), ?_, same.extend_apply _⟩
  intro state
  rw [Function.extend_def]
  split
  · exact bounded _
  · simpa only [abs_zero] using nonnegative

/-- A stopping set that reads only the state gives the same physical successor
law from any two histories at that state. -/
theorem runBehavioralUntil_map_state_eq_of_state_eq
    (profile : ∀ who, (menu.information initial horizon scheduler).BehavioralPolicy who)
    (certificate : (menu.protocol initial horizon scheduler).WellFoundedHistories)
    (stopped : (menu.protocol initial horizon scheduler).History → Prop)
    (stoppedState : ∀ first second : (menu.protocol initial horizon scheduler).History,
      first.state = second.state → (stopped first ↔ stopped second)) :
    ∀ first second : (menu.protocol initial horizon scheduler).History,
      first.state = second.state →
      ((menu.information initial horizon scheduler).runBehavioralUntil certificate
        profile stopped first).map History.state =
      ((menu.information initial horizon scheduler).runBehavioralUntil certificate
        profile stopped second).map History.state := by
  let : Fintype Principal := Fintype.ofFinite Principal
  let model := menu.information initial horizon scheduler
  intro first
  induction first using certificate.induction with
  | _ history ih =>
    intro second same
    by_cases halt : stopped history
    · have halted := (stoppedState history second same).mp halt
      rw [model.runBehavioralUntil_of_stopped certificate profile halt,
        model.runBehavioralUntil_of_stopped certificate profile halted,
        PMF.pure_map, PMF.pure_map, same]
    by_cases ended : (menu.protocol initial horizon scheduler).terminal history.state
    · have endedSecond : (menu.protocol initial horizon scheduler).terminal second.state := by
        rwa [← same]
      rw [model.runBehavioralUntil_of_terminal certificate profile ended,
        model.runBehavioralUntil_of_terminal certificate profile endedSecond,
        PMF.pure_map, PMF.pure_map, same]
    have haltSecond := fun halted => halt ((stoppedState history second same).mpr halted)
    have endedSecond : ¬ (menu.protocol initial horizon scheduler).terminal second.state := by
      rwa [← same]
    have stateLaws :
        (model.runBehavioralFrom profile 1 history).map History.state =
          (model.runBehavioralFrom profile 1 second).map History.state := by
      rw [menu.run_map_controlSteps, menu.run_map_controlSteps, same]
    rw [model.runBehavioralUntil_of_running certificate profile halt ended,
      model.runBehavioralUntil_of_running certificate profile haltSecond endedSecond,
      PMF.map_bind, PMF.map_bind]
    apply bind_eq_of_map_eq _ _ _ _ stateLaws
    intro next supported other _ sameNext
    exact ih next (model.mem_support_runBehavioralFrom_one profile ended supported).1 other sameNext

end Interaction.ReactiveApplication.ResponseMenu
