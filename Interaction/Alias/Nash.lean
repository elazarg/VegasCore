module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.UtilityComparison
public import Interaction.Alias.Equilibrium

@[expose] public section

/-! # Nash equilibrium under private response aliases

A deviation that uses other names for the same responses has the results of one that uses the
normal names (`aliasDeviation_initial_stateDistribution`). So a Nash equilibrium of the game with
one name per response stays one when all names are available (`canonical_isεNash`).
-/

noncomputable section

namespace Interaction.ReactiveApplication.SubmissionNormalization

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Principal : Type} [Finite Principal] [DecidableEq Principal]
  {app : ReactiveApplication Principal}
  (normal : app.SubmissionNormalization) (raw : app.ResponseMenu)
  (stable : ∀ who past view,
    raw.actions who (normal.logs who past) view = raw.actions who past view)
  (closed : ∀ who past view response, response ∈ raw.actions who past view →
    normal.action who past view response ∈ raw.actions who past view)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

/-- A deviation that uses private names and its normalized form have the same normalized final
states. -/
theorem aliasDeviation_initial_stateDistribution
    (source : ∀ who,
      ((normal.menu raw).information initial horizon builder).BehavioralPolicy who)
    (who : Principal)
    (alternative : (raw.information initial horizon builder).BehavioralPolicy who) :
    ((raw.gameForm initial horizon builder).play (Profile.update
      (sig := (raw.information initial horizon builder).behavioralSignature)
      (fun player => normal.canonicalPolicy raw stable closed initial horizon builder player
        (source player)) who alternative)).map (fun final => normal.state final.state) =
      (((normal.menu raw).gameForm initial horizon builder).play (Profile.update
        (sig := ((normal.menu raw).information initial horizon builder).behavioralSignature)
        source who (normal.aliasDeviation raw initial horizon builder who [] alternative))).map
          History.state := by
  have started (menu : app.ResponseMenu)
      (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who) :
      ((menu.gameForm initial horizon builder).play profile).map History.state =
        initial.bind fun state => app.finish initial horizon builder
          (menu.decodeProfile initial horizon builder profile)
            (some ⟨horizon, none, Execution.initial app state⟩) := by
    refine (menu.run_eq_finish initial horizon builder profile (2 * horizon + 1)
      (menu.protocol initial horizon builder).initHistory le_rfl).trans ?_
    change (initial.bind fun state => (app.runRounds builder _ horizon
      (Execution.initial app state)).map app.finished) = _
    refine congrArg initial.bind (funext fun state => ?_)
    simp only [finish, resume, PMF.pure_bind]
  refine (PMF.map_comp (History.state (E := raw.protocol initial horizon builder)) _
    normal.state).symm.trans ?_
  rw [started, started, PMF.map_bind]
  refine congrArg initial.bind (funext fun state => ?_)
  exact normal.aliasDeviation_finish raw stable closed initial horizon builder source who
    alternative (Execution.initial app state) (app.initial_inputRecall state) horizon none

/-- **A Nash equilibrium stays one when private names for the same responses are added.** The payoff
does not depend on the names. -/
theorem canonical_isεNash [app.FiniteNature initial builder]
    (payoff : app.ProtocolState → Principal → ℝ)
    (invariant : ∀ state, payoff (normal.state state) = payoff state)
    {source : ∀ who,
      ((normal.menu raw).information initial horizon builder).BehavioralPolicy who} {ε : ℝ}
    (equilibrium : IsεNash ((normal.menu raw).gameForm initial horizon builder)
      (fun final => payoff final.state) ε source) :
    IsεNash (raw.gameForm initial horizon builder) (fun final => payoff final.state) ε
      (fun who => normal.canonicalPolicy raw stable closed initial horizon builder who
        (source who)) := by
  have : Finite (raw.gameForm initial horizon builder).sig.Outcome :=
    raw.finite_history initial horizon builder
  have : Finite ((normal.menu raw).gameForm initial horizon builder).sig.Outcome :=
    (normal.menu raw).finite_history initial horizon builder
  rw [isεNash_iff_expect_le_of_finite] at equilibrium ⊢
  intro who alternative
  have worth {onLedger profile} (same : ((raw.gameForm initial horizon builder).play
        onLedger).map (fun final => normal.state final.state) =
      (((normal.menu raw).gameForm initial horizon builder).play profile).map History.state) :
      expect ((raw.gameForm initial horizon builder).play onLedger)
          (fun final => payoff final.state who) =
        expect (((normal.menu raw).gameForm initial horizon builder).play profile)
          (fun final => payoff final.state who) := by
    have mapped := congrArg (fun law => expect law (payoff · who)) same
    simp only [expect_map, Function.comp_def, invariant] at mapped
    exact mapped
  rw [worth (normal.canonical_initial_stateDistribution raw stable closed initial horizon builder
      source (2 * horizon + 1)),
    worth (normal.aliasDeviation_initial_stateDistribution raw stable closed initial horizon
      builder source who alternative)]
  exact equilibrium who _

end Interaction.ReactiveApplication.SubmissionNormalization
