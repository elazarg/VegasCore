module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveFiniteAssessment
public import Interaction.ReactiveResponseEvaluation
public import Interaction.ReactiveRoundReachability
public import GameTheoryExtensions.Analysis.Protocol.ImplementationDistance

@[expose] public section

/-! # Equilibrium laws of decoded physical clients -/

noncomputable section
namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal O : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
  (payoff : app.ProtocolState → Principal → ℝ) (readout : app.ProtocolState → O)

/-- Equilibrium against the menu, evaluated by the physical scheduler on decoded clients. -/
def physicalProblem :
    ImplementationProblem (menu.information initial horizon scheduler).BehavioralAssessment O where
  law a := (app.roundsFrom initial scheduler
    (menu.decodeProfile initial horizon scheduler a.strategy) horizon).map
      (fun e => readout (app.finished e))
  equilibrium a := a.IsSequentialEquilibrium
    (menu.decisionInformationAntichain initial horizon scheduler)
    (menu.bounded initial horizon scheduler).wellFoundedHistories (fun i h => payoff h.state i)

/-- The physical readout agrees with observation of the menu's terminal history. -/
theorem physicalProblem_eq :
    menu.physicalProblem initial horizon scheduler payoff readout =
      (menu.information initial horizon scheduler).sequentialProblem
        (menu.bounded initial horizon scheduler).wellFoundedHistories
        (menu.decisionInformationAntichain initial horizon scheduler)
        (fun i h => payoff h.state i) (fun h => PMF.pure (readout h.state)) := by
  unfold physicalProblem InformationModel.sequentialProblem
  congr 1
  funext a
  rw [InformationModel.runBehavioralTerminalFrom_initHistory _ _ _
    (menu.bounded initial horizon scheduler)]
  have h := menu.runFrom_stateDistribution initial horizon scheduler a.strategy
    (menu.protocol initial horizon scheduler).initHistory
  have states : (menu.run initial horizon scheduler a.strategy).map History.state =
      (app.roundsFrom initial scheduler
        (menu.decodeProfile initial horizon scheduler a.strategy) horizon).map app.finished := by
    refine h.trans ?_
    simp only [finish, roundsFrom, PMF.map_bind]
    rfl
  have projected := congrArg (PMF.map readout) states.symm
  rw [PMF.map_comp, PMF.map_comp] at projected
  exact projected

/-- A fixed finite-branching service has compact physical equilibrium laws,
even if observations and application states range over infinite types. -/
theorem physicalProblem_compactLaws [app.FiniteNature initial scheduler] :
    (menu.physicalProblem initial horizon scheduler payoff readout).CompactLaws
      (fun _ => True) := by
  rw [physicalProblem_eq]
  exact InformationModel.sequentialProblem_compactLaws _ _ _ _ _ _ (by intros; trivial)

end Interaction.ReactiveApplication.ResponseMenu
