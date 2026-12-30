module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Semantics
public import GameTheory.Math.Probability.Expectation

@[expose] public section

/-! # Fixed source utility after disqualification

The disqualification utility is a rule of the game, rather than a hypothesis on an arbitrary
valuation. A disqualified owner receives its declared disqualification utility under every
continuation; the ordinary utility reads typed variables and the record of disqualifications.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {Γ : SourceCtx Player L} {O : Finset VarId}

/-- Disqualification status fixes an owner's utility, irrespective of the
remaining typed values and public history. -/
def disqualificationUtility {Parameter : Type} (program : SourceProgram Player L Γ O)
    (disqualifiedPayoff : Player → ℝ)
    (utility : Parameter × PublicOutcome program → Player → ℝ) :
    Parameter × PublicOutcome program → Player → ℝ :=
  fun outcome who =>
    if who ∈ outcome.2.disqualified then disqualifiedPayoff who else utility outcome who

/-- Disqualification replaces the ordinary utility by its declared disqualification utility. -/
theorem disqualificationUtility_of_disqualified {Parameter : Type}
    (program : SourceProgram Player L Γ O) (disqualifiedPayoff : Player → ℝ)
    (utility : Parameter × PublicOutcome program → Player → ℝ)
    {outcome : Parameter × PublicOutcome program} {who : Player}
    (disqualified : who ∈ outcome.2.disqualified) :
    disqualificationUtility program disqualifiedPayoff utility outcome who = disqualifiedPayoff who
      := by
  simp only [disqualificationUtility, disqualified, ite_true]

/-- A player that has not disqualified retains the ordinary utility of the full public result. -/
theorem disqualificationUtility_of_not_disqualified {Parameter : Type}
    (program : SourceProgram Player L Γ O) (disqualifiedPayoff : Player → ℝ)
    (utility : Parameter × PublicOutcome program → Player → ℝ)
    {outcome : Parameter × PublicOutcome program} {who : Player}
    (active : who ∉ outcome.2.disqualified) :
    disqualificationUtility program disqualifiedPayoff utility outcome who = utility outcome who :=
      by
  simp only [disqualificationUtility, active, ite_false]

end Vegas.SourceProgram
