module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # One-sided comparison of continuations

Compare the deviator's continuation values across two executions. A proof
may close a pair immediately with a payoff bound, or couple later histories
with a well-founded progress argument and an expected slack budget.
Local couplings may advance the two executions by different amounts.
-/

noncomputable section

namespace GameTheory.Math.Probability

end GameTheory.Math.Probability

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability

variable {Player Other : Type*} {E : ExecutionProtocol Player} {T : ExecutionProtocol Other}
  [E.FiniteMovers] [T.FiniteMovers] (M : InformationModel E) (N : InformationModel T)

/-- Terminal expected payoff is the average of the continuation value at an
arbitrary stopping frontier. -/
theorem expect_terminal_eq_expect_until (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) (stopped : E.History → Prop)
    (start : E.History) (payoff : E.History → ℝ)
    (integrable : PayoffIntegrable (M.runBehavioralTerminalFrom certificate profile start) payoff) :
    expect (M.runBehavioralTerminalFrom certificate profile start) payoff =
      expect (M.runBehavioralUntil certificate profile stopped start) (fun history =>
        expect (M.runBehavioralTerminalFrom certificate profile history) payoff) := by
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil certificate profile stopped start]
    at integrable ⊢
  exact expect_bind_tower _ _ _ integrable

end GameTheory.Protocol.InformationModel
