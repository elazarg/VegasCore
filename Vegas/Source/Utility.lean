module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Semantics
public import GameTheory.Math.Probability.Expectation

@[expose] public section

/-! # Fixed source utility after public default

Exit utility is a rule of the game, rather than a hypothesis on an arbitrary
valuation. A defaulted owner receives its declared exit value under every
continuation; the ordinary utility reads typed cells and the public default history.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {Γ : SourceCtx Player L} {O : Finset VarId}

/-- Public default status fixes an owner's utility, irrespective of the
remaining typed values and public history. -/
def exclusionUtility {Parameter : Type} (program : SourceProgram Player L Γ O)
    (excludedPayoff : Player → ℝ)
    (utility : Parameter × PublicOutcome program → Player → ℝ) :
    Parameter × PublicOutcome program → Player → ℝ :=
  fun outcome who =>
    if who ∈ outcome.2.defaulted then excludedPayoff who else utility outcome who

/-- Public default replaces the ordinary utility by its declared exit value. -/
theorem exclusionUtility_of_defaulted {Parameter : Type}
    (program : SourceProgram Player L Γ O) (excludedPayoff : Player → ℝ)
    (utility : Parameter × PublicOutcome program → Player → ℝ)
    {outcome : Parameter × PublicOutcome program} {who : Player}
    (defaulted : who ∈ outcome.2.defaulted) :
    exclusionUtility program excludedPayoff utility outcome who = excludedPayoff who := by
  simp only [exclusionUtility, defaulted, ite_true]

/-- A player that has not defaulted retains the ordinary utility of the full public result. -/
theorem exclusionUtility_of_not_defaulted {Parameter : Type}
    (program : SourceProgram Player L Γ O) (excludedPayoff : Player → ℝ)
    (utility : Parameter × PublicOutcome program → Player → ℝ)
    {outcome : Parameter × PublicOutcome program} {who : Player}
    (active : who ∉ outcome.2.defaulted) :
    exclusionUtility program excludedPayoff utility outcome who = utility outcome who := by
  simp only [exclusionUtility, active, ite_false]

end Vegas.SourceProgram
