module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecovery

@[expose] public section

/-! # Continuing an execution reached by other players

An execution reached by some players can be continued by others. The anchored
profile (`Interaction.ReactiveApplication.anchoredPolicy`) replays, at every
input lying on a player's recall at the anchor execution, the response that
player recorded there
(`Interaction.ReactiveApplication.anchoredPolicy_of_recorded`), and follows the
continuing profile at every other input.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}

open Classical in
/-- **The anchored profile.** At an input whose recall is a strict prefix of
the player's recall at `anchor`, recorded next at that input's view, respond
with the recorded response; elsewhere follow `players`. -/
def anchoredPolicy (anchor : app.Execution) (players : Principal → app.Policy) :
    Principal → app.Policy := fun who past view =>
  match (anchor.logs who)[past.length]? with
  | some entry =>
      if past ++ [entry] <+: anchor.logs who ∧ entry.beforeView = view then
        PMF.pure entry.action
      else players who past view
  | none => players who past view

omit [DecidableEq Principal] in
/-- At an input on the anchor's recall, the anchored profile replays the
recorded response. -/
theorem anchoredPolicy_of_recorded (anchor : app.Execution) (players : Principal → app.Policy)
    (who : Principal) (past : List app.PlayerEntry) (entry : app.PlayerEntry)
    (recorded : past ++ [entry] <+: anchor.logs who) :
    anchoredPolicy anchor players who past entry.beforeView = PMF.pure entry.action := by
  classical
  have found : (anchor.logs who)[past.length]? = some entry := by
    obtain ⟨rest, same⟩ := recorded
    rw [← same]
    simp
  unfold anchoredPolicy
  rw [found]
  simp [recorded]

end Interaction.ReactiveApplication
