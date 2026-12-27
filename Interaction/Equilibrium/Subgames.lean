module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.BehavioralContinuation
public import GameTheoryExtensions.Analysis.UtilityComparison
public import Interaction.Equilibrium.MenuRationality

@[expose] public section

/-! # Subgames of a reactive application

What a subgame-perfect profile says about the runs of the application from the root of a subgame:
no policy that keeps to the menu does better there.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Principal : Type} [Finite Principal] [DecidableEq Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

/-- A subgame-perfect profile is optimal among the policies of the application from the root of
every subgame. -/
theorem finish_le_of_subgamePerfect [app.FiniteNature initial builder]
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (payoff : app.ProtocolState → Principal → ℝ)
    (perfect : (menu.information initial horizon builder).IsBehavioralSubgamePerfect
      (menu.bounded initial horizon builder) profile fun h who => payoff h.state who)
    (root : (menu.protocol initial horizon builder).History)
    (subgame : (menu.information initial horizon builder).IsSubgameRoot root)
    (who : Principal) (alternative : app.Policy)
    (admitted : menu.Admissible initial horizon builder who alternative) :
    let players := menu.decodeProfile initial horizon builder profile
    expect (app.finish initial horizon builder (Function.update players who alternative)
        root.state) (payoff · who) ≤
      expect (app.finish initial horizon builder players root.state) (payoff · who) := by
  classical
  intro players
  have admissible := menu.decodeProfile_admissible initial horizon builder profile
  have realizes (history : (menu.protocol initial horizon builder).History) (i : Principal) :
      menu.restrictPolicy initial horizon builder i (players i)
          ((menu.information initial horizon builder).infoOf i history.trace) =
        profile i ((menu.information initial horizon builder).infoOf i history.trace) :=
    congrFun (menu.restrict_decode_embedPolicy initial horizon builder i (profile i)) _
  have : Finite (menu.protocol initial horizon builder).History :=
    menu.finite_history initial horizon builder
  have : Finite (menu.information initial horizon builder).behavioralSignature.Outcome := this
  have best := (isεNash_iff_expect_le_of_finite _).mp
    ((isNash_iff_isεNash_zero _ _).mp (perfect root subgame)) who
    (menu.restrictPolicy initial horizon builder who alternative)
  rw [add_zero] at best
  rw [← menu.run_deviation_eq_finish initial horizon builder profile players admissible
      realizes who alternative admitted root,
    ← menu.run_realized_eq_finish initial horizon builder profile players admissible realizes
      root, expect_map, expect_map]
  exact best

end Interaction.ReactiveApplication.ResponseMenu
