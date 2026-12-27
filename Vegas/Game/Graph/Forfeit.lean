module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Charge
public import Vegas.Game.Graph.UnprofitableFailures

@[expose] public section

/-! # Forfeiture payoffs for compiled graphs

A forfeit is a charge for each failed reveal. When it covers the utility spread,
a player that fails a reveal receives at most its payoff in any completed play
without a failed reveal, so forfeited utility leaves failures unprofitable.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open Vegas.EventGraph GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

/-- The forfeited utility of a graph outcome, read in instruction order. -/
abbrev graphForfeitPayoff (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ) :
    (setup.dataflowGraph.withDependencies deps).gameSignature.Outcome → Player → ℝ :=
  setup.graphTerminalPayoff deps parameter (forfeitUtility setup.program forfeit utility)

/-- The forfeited utility of a configuration read in source rank; unfinished runs pay zero. -/
abbrev graphForfeitConfigPayoff (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ) :
    (setup.dataflowGraph.withDependencies deps).Config → Player → ℝ :=
  setup.graphConfigPayoff deps parameter (forfeitUtility setup.program forfeit utility)

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {forfeit : ℝ}
  (range : ∀ high low who, utility high who - utility low who ≤ forfeit)

include range in
/-- A forfeit covering the utility spread makes failed reveals unprofitable. -/
theorem failuresUnprofitable_of_forfeit :
    setup.FailuresUnprofitable parameter (forfeitUtility setup.program forfeit utility) := by
  intro failing completing _ who _ failed clean
  have spread := range (setup.parameterOutcome parameter failing)
    (setup.parameterOutcome parameter completing) who
  have self := range (setup.parameterOutcome parameter failing)
    (setup.parameterOutcome parameter failing) who
  have count : (1 : ℝ) ≤ (failedReveals setup.program who
      (publicOutcome setup.program failing) : ℝ) := by exact_mod_cast failed
  change utility _ who - forfeit * (failedReveals setup.program who
      (publicOutcome setup.program failing) : ℝ) ≤
    utility _ who - forfeit * (failedReveals setup.program who
      (publicOutcome setup.program completing) : ℝ)
  rw [clean who, Nat.cast_zero, mul_zero, sub_zero]
  nlinarith

include range in
/-- A finite utility spread bounds the forfeited utility. -/
theorem forfeitUtility_bounded (who : Player) :
    ∃ bound, ∀ outcome, |forfeitUtility setup.program forfeit utility outcome who| ≤ bound := by
  classical
  by_cases inhabited : Nonempty (Parameter × PublicOutcome setup.program)
  · obtain ⟨anchor⟩ := inhabited
    refine ⟨|utility anchor who| + |forfeit| + |forfeit| * (revealCells setup.program).length, ?_⟩
    intro outcome
    have count : (failedReveals setup.program who outcome.2 : ℝ) ≤
        (revealCells setup.program).length := by
      have naturalCount : failedReveals setup.program who outcome.2 ≤
          (revealCells setup.program).length := List.length_filter_le _ _
      exact_mod_cast naturalCount
    have ordinary : |utility outcome who| ≤ |utility anchor who| + |forfeit| := by
      apply abs_le.mpr
      have high := range outcome anchor who
      have low := range anchor outcome who
      have anchorHigh := le_abs_self (utility anchor who)
      have anchorLow := neg_abs_le (utility anchor who)
      have forfeitHigh := le_abs_self forfeit
      constructor <;> linarith
    calc
      _ ≤ |utility outcome who| + |forfeit * (failedReveals setup.program who outcome.2 : ℝ)| :=
        abs_sub _ _
      _ ≤ _ := by
        have positive : (0 : ℝ) ≤ (failedReveals setup.program who outcome.2 : ℝ) :=
          Nat.cast_nonneg _
        rw [abs_mul, abs_of_nonneg positive]
        exact add_le_add ordinary (mul_le_mul_of_nonneg_left count (abs_nonneg _))
  · exact ⟨0, fun outcome => (inhabited ⟨outcome⟩).elim⟩

end Vegas.SourceProgram.Setup
