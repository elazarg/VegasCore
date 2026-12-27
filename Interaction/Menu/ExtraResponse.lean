module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Decisions.RetainedDeviation
public import Interaction.Menu.Restriction

@[expose] public section

/-! # Leaving a smaller response menu

The game of a smaller menu is the game of a larger one with fewer responses
(`Interaction.ReactiveApplication.ResponseMenu.IncludedIn.actionRestriction`). It keeps its
transitions (`reflecting`), and a player leaves it exactly by a response that the smaller menu
does not have (`step_of_extra`).
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu.IncludedIn

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  {smaller larger : app.ResponseMenu} (included : smaller.IncludedIn larger)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

theorem reflecting [Finite Principal] :
    (included.actionRestriction initial horizon builder).Reflecting := by
  unfold actionRestriction
  exact InformationModel.menuRestriction_reflecting _ _ _ _

/-- A choice that the smaller menu does not have is a response of the larger one, and it takes
effect. -/
theorem step_of_extra [Finite Principal] (who : Principal)
    (original : (smaller.protocol initial horizon builder).History)
    (choices : ∀ player, (larger.information initial horizon builder).Choice player
      ((larger.information initial horizon builder).infoOf player
        ((included.actionRestriction initial horizon builder).history original).trace))
    (next : (larger.protocol initial horizon builder).History)
    (running : ¬ (smaller.protocol initial horizon builder).terminal original.state)
    (extra : choices who ∉ Set.range
      ((included.actionRestriction initial horizon builder).choiceAt who original))
    (reached : next ∈ ((larger.information initial horizon builder).localStep
      ((included.actionRestriction initial horizon builder).history original) choices).support) :
    ∃ remaining execution response,
      original.state = some ⟨remaining, some who, execution⟩ ∧
      response ∈ larger.actions who (execution.logs who) (execution.observe app who) ∧
      response ∉ smaller.actions who (execution.logs who) (execution.observe app who) ∧
      next.state = some ⟨remaining, none, execution.respond app who response⟩ := by
  classical
  unfold actionRestriction at extra
  obtain ⟨action, spelled, missing⟩ := InformationModel.menuRestriction_extraAt
    (larger.information initial horizon builder) (available := smaller.available)
    (included := included.available_subset)
    (progress := (smaller.protocol initial horizon builder).progress) _ _ _ who original
      (choices who) extra
  have legal := (choices who).2
  have seen : (larger.information initial horizon builder).infoOf who
      ((included.actionRestriction initial horizon builder).history original).trace =
        app.observe who original.state :=
    larger.info initial horizon builder who _
  change some action ∉ (smaller.information initial horizon builder).menu who
    ((larger.information initial horizon builder).infoOf who
      ((included.actionRestriction initial horizon builder).history original).trace) at missing
  rw [seen] at missing
  rw [spelled, seen] at legal
  cases current : original.state with
  | none =>
      rw [current] at legal
      cases legal
  | some control =>
      obtain ⟨remaining, actor, execution⟩ := control
      rw [current] at missing legal
      by_cases acting : actor = some who
      · subst acting
        have looks : app.observe who (some ⟨remaining, some who, execution⟩) =
            some (execution.logs who, execution.observe app who) := by
          simp [observe]
        rw [looks] at missing legal
        obtain ⟨response, available, same⟩ := legal
        obtain rfl : action = response := Option.some.inj same
        refine ⟨remaining, execution, action, rfl, available,
          fun permitted => missing ⟨action, permitted, rfl⟩, ?_⟩
        have going : ¬ (larger.protocol initial horizon builder).terminal
          ((included.actionRestriction initial horizon builder).history original).state := running
        simp only [InformationModel.localStep, dite_eq_right_of_eq_false (eq_false going),
          PMF.mem_support_bindOnSupport_iff, PMF.mem_support_pure_iff] at reached
        obtain ⟨final, realized, rfl⟩ := reached
        change final ∈ (app.transition initial horizon builder original.state
          fun player => (choices player).1).support at realized
        rw [current] at realized
        change final ∈ (PMF.pure (some (⟨remaining, none, execution.respond app who
          ((choices who).1.getD ⟨none⟩)⟩ : app.Control))).support at realized
        rw [spelled] at realized
        exact (PMF.mem_support_pure_iff _ _).mp realized
      · rw [show app.observe who (some ⟨remaining, actor, execution⟩) = none by
          simp [observe, acting]] at legal
        cases legal

end Interaction.ReactiveApplication.ResponseMenu.IncludedIn
