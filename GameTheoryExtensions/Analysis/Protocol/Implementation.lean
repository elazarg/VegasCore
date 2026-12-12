module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Implementation
public import GameTheoryExtensions.Analysis.Protocol.OutcomeImplementation
public import GameTheoryExtensions.Protocol.ContinuationHorizon

@[expose] public section

/-! # Equilibrium implementation with stochastic terminal observations -/

noncomputable section

namespace GameTheory

variable {Player O : Type*} [DecidableEq Player]

/-- The game's payoff can depend on history omitted from the reported outcome. -/
def GameForm.nashProblem (game : GameForm Player) (utility : game.sig.Outcome → Player → ℝ)
    (error : ℝ) (observe : game.sig.Outcome → PMF O) :
    ImplementationProblem (Profile game.sig) O where
  law a := (game.play a).bind observe
  equilibrium := IsεNash game utility error

/-- Deterministic readout with utility computed from the reported outcome. -/
theorem GameForm.implements_iff_nashImplementation (game : GameForm Player)
    (read : game.sig.Outcome → O) (utility : O → Player → ℝ) (error : ℝ) (intended : PMF O) :
    (game.nashProblem (utility ∘ read) error (PMF.pure ∘ read)).Implements intended
      (fun _ => True) ↔ Nonempty (game.NashImplementation read utility intended error) := by
  constructor
  · rintro ⟨a, -, law, eq⟩
    exact ⟨⟨a, law, eq⟩⟩
  · rintro ⟨a⟩
    exact ⟨a.profile, trivial, a.outcome_eq, a.equilibrium⟩

namespace Protocol.InformationModel

variable {E : ExecutionProtocol Player} [E.FiniteMovers] (M : InformationModel E)
  {fuel : ℕ} (bounded : E.BoundedHorizon fuel)

/-- A complete bounded run with a terminal observation kernel. Incentives
use the protocol's own payoff, including any expected settlement. -/
def sequentialProblem (anti : M.DecisionInformationAntichain)
    (payoff : Player → E.History → ℝ) (observe : E.History → PMF O) :
    ImplementationProblem M.BehavioralAssessment O where
  law a := (M.runBehavioral a.strategy fuel).bind observe
  equilibrium a := a.IsSequentialEquilibrium anti bounded.wellFoundedHistories payoff

/-- Existing terminal-readout witnesses and obstructions apply to the
bounded formulation with the deterministic observation kernel. -/
theorem implements_iff_sequentialImplementation (read : E.History → O)
    (memory : M.DecisionRecall) (utility : O → Player → ℝ) (intended : PMF O) :
    (M.sequentialProblem bounded memory.decisionInformationAntichain
      (fun i h => utility (read h) i) (PMF.pure ∘ read)).Implements intended (fun _ => True) ↔
    Nonempty (M.SequentialImplementation bounded.wellFoundedHistories read memory utility
      intended) := by
  have same (a : M.BehavioralAssessment) :
      M.initializedReadout bounded.wellFoundedHistories read a.strategy =
        (M.runBehavioral a.strategy fuel).bind (PMF.pure ∘ read) := by
    rw [initializedReadout, M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ bounded]
    rfl
  constructor
  · rintro ⟨a, -, law, eq⟩
    exact ⟨⟨a, (same a).trans law, eq⟩⟩
  · rintro ⟨a⟩
    exact ⟨a.assessment, trivial, (same _).symm.trans a.outcome_eq, a.equilibrium⟩

end Protocol.InformationModel
end GameTheory
