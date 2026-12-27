module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveFiniteAssessment
public import Interaction.ReactiveResponseEvaluation
public import Interaction.ReactiveRoundReachability
public import GameTheoryExtensions.Analysis.Protocol.ImplementationDistance

@[expose] public section

/-! # Equilibrium laws of decoded ledger clients -/

noncomputable section
namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal O : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)
  (payoff : app.ProtocolState → Principal → ℝ) (readout : app.ProtocolState → O)

/-- Equilibrium against the menu, evaluated by the builder on decoded clients. -/
def clientProblem :
    ImplementationProblem (menu.information initial horizon builder).BehavioralAssessment O where
  law a := (app.roundsFrom initial builder
    (menu.decodeProfile initial horizon builder a.strategy) horizon).map
      (fun e => readout (app.finished e))
  equilibrium a := a.IsSequentialEquilibrium
    (menu.decisionInformationAntichain initial horizon builder)
    (menu.bounded initial horizon builder).wellFoundedHistories (fun i h => payoff h.state i)

/-- The ledger readout agrees with observation of the menu's terminal history. -/
theorem clientProblem_eq :
    menu.clientProblem initial horizon builder payoff readout =
      (menu.information initial horizon builder).sequentialProblem
        (menu.bounded initial horizon builder).wellFoundedHistories
        (menu.decisionInformationAntichain initial horizon builder)
        (fun i h => payoff h.state i) (fun h => PMF.pure (readout h.state)) := by
  unfold clientProblem InformationModel.sequentialProblem
  congr 1
  funext a
  rw [InformationModel.runBehavioralTerminalFrom_initHistory _ _ _
    (menu.bounded initial horizon builder)]
  have h := menu.runFrom_stateDistribution initial horizon builder a.strategy
    (menu.protocol initial horizon builder).initHistory
  have states : (menu.run initial horizon builder a.strategy).map History.state =
      (app.roundsFrom initial builder
        (menu.decodeProfile initial horizon builder a.strategy) horizon).map app.finished := by
    refine h.trans ?_
    simp only [finish, roundsFrom, PMF.map_bind]
    rfl
  have projected := congrArg (PMF.map readout) states.symm
  rw [PMF.map_comp, PMF.map_comp] at projected
  exact projected

/-- A fixed finitely branching application has compact equilibrium laws,
even if observations and application states range over infinite types. -/
theorem clientProblem_compactLaws [app.FiniteNature initial builder] :
    (menu.clientProblem initial horizon builder payoff readout).CompactLaws
      (fun _ => True) := by
  rw [clientProblem_eq]
  exact InformationModel.sequentialProblem_compactLaws _ _ _ _ _ _ (by intros; trivial)

end Interaction.ReactiveApplication.ResponseMenu
