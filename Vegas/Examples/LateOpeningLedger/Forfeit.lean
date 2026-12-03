module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.FailureSupport
public import GameTheory.Math.Probability.ExpectationComposition

@[expose] public section

/-! # Exposure to the forfeit when protected publication is missed -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

private theorem sender_payoff_bounds {reward forfeit : ℝ} (positive : 0 ≤ reward)
    (penalty : 0 ≤ forfeit) (deposit : Player → ℝ) (funded : 0 ≤ deposit alice)
    (state : app.ProtocolState) :
    -(2 * forfeit + deposit alice) ≤ payoff reward forfeit deposit state alice ∧
      payoff reward forfeit deposit state alice ≤ reward := by
  let charge := TerminalAudit.charge app.stateTraffic
    ((countAudit deadlines) leaks (fun x => PMF.pure x)) state alice
  have cost : 0 ≤ charge * deposit alice ∧ charge * deposit alice ≤ deposit alice :=
    ⟨mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded,
      (mul_le_mul_of_nonneg_right (TerminalAudit.charge_mem_Icc _ _ _ _).2 funded).trans_eq
        (one_mul _)⟩
  change _ ≤ (sourceReadout setup deadlines leaks state).elim 0 _ - charge * deposit alice ∧
    (sourceReadout setup deadlines leaks state).elim 0 _ - charge * deposit alice ≤ _
  cases sourceReadout setup deadlines leaks state with
  | none => simp only [Option.elim_none]; constructor <;> linarith [cost.1, cost.2]
  | some source =>
    let outcome := setup.parameterOutcome parameter source
    have limits := alice_gross_bounds positive outcome
    have count : failedReveals program alice outcome.2 ≤ 2 :=
      List.length_filter_le _ _
    have upper := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count : _ ≤ (2 : ℝ)) penalty
    have lower := mul_nonneg penalty (Nat.cast_nonneg (α := ℝ)
      (failedReveals program alice outcome.2))
    let amount := forfeit * (failedReveals program alice outcome.2 : ℝ)
    change _ ≤ grossUtility reward outcome alice - amount - charge * deposit alice ∧
      grossUtility reward outcome alice - amount - charge * deposit alice ≤ _
    dsimp only [amount]
    norm_num only [Nat.cast_ofNat] at upper
    constructor <;> linarith [cost.1, cost.2, limits.1, limits.2]

theorem sender_payoff_abs_bound {reward forfeit : ℝ} (positive : 0 ≤ reward)
    (penalty : 0 ≤ forfeit) (deposit : Player → ℝ) (funded : 0 ≤ deposit alice)
    (state : app.ProtocolState) :
    |payoff reward forfeit deposit state alice| ≤ reward + 2 * forfeit + deposit alice := by
  obtain ⟨lower, upper⟩ := sender_payoff_bounds positive penalty deposit funded state
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sender_failed_count (final : app.Execution)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (read : sourceReadout setup deadlines leaks (app.finished final) = some source)
    (publication : PublicationResult Bool)
    (stored : final.application.config.store (.inr aliceEvent) = some publication) :
    failedReveals program alice (publicOutcome program source) =
      if publication.isSuccess then 0 else 1 := by
  change serviceSourceReadout _ _ _ _ (some _) = _ at read
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at read
  obtain ⟨cells, decoded, rfl⟩ := Option.map_eq_some_iff.mp read
  have image := decodeState?_agrees (terminalRefs program) final.application.config.store _
    decoded alicePublication
  change final.application.config.store (.inr aliceEvent) = some (cells.get alicePublication)
    at image
  have result := Option.some.inj (image.symm.trans stored)
  unfold failedReveals
  change (List.filter _ [_, _]).length = _
  rw [List.filter_cons, List.filter_cons, List.filter_nil]
  change (if !(cells.get alicePublication).isSuccess then [_] else []).length = _
  rw [result]
  cases publication <;> rfl

theorem sender_failure_payoff {reward forfeit : ℝ} (positive : 0 ≤ reward)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice) (final : app.Execution)
    (complete : final.application.config.cut.Terminal)
    (stored : final.application.config.store (.inr aliceEvent) = some .failure) :
    payoff reward forfeit deposit (app.finished final) alice ≤ reward - forfeit := by
  unfold payoff TerminalAudit.utility
  apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  obtain ⟨source, read⟩ := serviceSourceReadout_exists_of_terminal setup
    setup.informationDependencies deadlines.duration leaks ⟨0, none, final⟩ complete
  change sourceReadout setup deadlines leaks (app.finished final) = some source at read
  change (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ ≤ _
  rw [read]
  let outcome := setup.parameterOutcome parameter source
  change grossUtility reward outcome alice - forfeit * (failedReveals program alice outcome.2) ≤ _
  have count : failedReveals program alice outcome.2 = 1 :=
    sender_failed_count final source read .failure stored
  rw [count, Nat.cast_one, mul_one]
  exact sub_le_sub_right (alice_gross_bounds positive outcome).2 _

end Vegas.Examples.LateOpeningLedger
