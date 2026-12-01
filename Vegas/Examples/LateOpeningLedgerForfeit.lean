module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerFailureSupport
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

private theorem sender_failure_payoff {reward forfeit : ℝ} (positive : 0 ≤ reward)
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

/-- At the discretionary lottery every admissible continuation pays the forfeit on a
branch of mass at least `1 - q`. Bob may react to everything he has observed. -/
theorem pending_lottery_payoff_le (q : Chance) (canDrop : q.1 < 1)
    {reward forfeit : ℝ} (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice)
    (players : Player → app.Policy)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    (e : app.Execution)
    (trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨18, none, e⟩))
    (cursor : e.environmentRecall.length = 8)
    (pending : aliceEvent ∉ e.application.config.cut.completed) :
    expect (app.runRounds (scheduler q) players 18 e)
      (fun final => payoff reward forfeit deposit (app.finished final) alice) ≤
      reward - (1 - q.1) * forfeit := by
  obtain ⟨offered, omitted, law, fails⟩ := pending_lottery_decomposition q _
    (menu.toRawTrace _ _ _ trace) cursor pending players
  change app.runRounds (scheduler q) players 18 e = _ at law
  let value := fun final => payoff reward forfeit deposit (app.finished final) alice
  have integrable (p : PMF app.Execution) : PayoffIntegrable p value :=
    payoffIntegrable_of_bounded _ _ fun final =>
      sender_payoff_abs_bound positive penalty deposit funded (app.finished final)
  have left := expect_le_const offered value (integrable offered) reward fun final _ =>
    (sender_payoff_bounds positive penalty deposit funded (app.finished final)).2
  have right := expect_le_const omitted value (integrable omitted) (reward - forfeit)
    fun final reached => by
      have support : final ∈ (app.runRounds (scheduler q) players 18 e).support :=
        law ▸ mem_support_mix_right _ _ _ canDrop reached
      obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q)
        players allowed 0 18 e final trace support
      have complete := completes q _ (menu.toRawTrace _ _ _ last) ⟨rfl, rfl⟩
      exact sender_failure_payoff positive deposit funded final complete (fails final reached)
  change expect _ value ≤ _
  rw [law, expect_mix _ _ _ _ _ _ (integrable offered) (integrable omitted)]
  calc
    _ ≤ q.1 * reward + (1 - q.1) * (reward - forfeit) :=
      add_le_add (mul_le_mul_of_nonneg_left left q.2.1)
        (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr q.2.2))
    _ = _ := by ring

/-- Missing the protected service exposes the sender to the same quantitative bound,
before either late transmission and under arbitrary responses at both opportunities. -/
theorem missed_protected_payoff_le (q : Chance) (canDrop : q.1 < 1)
    {reward forfeit : ℝ} (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice)
    (players : Player → app.Policy)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    (early : app.Execution)
    (trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨24, none, early⟩))
    (pending : aliceEvent ∉ early.application.config.cut.completed) :
    expect (app.runRounds (scheduler q) players 24 early)
      (fun final => payoff reward forfeit deposit (app.finished final) alice) ≤
      reward - (1 - q.1) * forfeit := by
  let value := fun final => payoff reward forfeit deposit (app.finished final) alice
  let C := reward + 2 * forfeit + deposit alice
  have bound (final : app.Execution) : |value final| ≤ C :=
    sender_payoff_abs_bound positive penalty deposit funded (app.finished final)
  have cursor : early.environmentRecall.length = 2 := by
    have budget := command_budget q _ (menu.toRawTrace _ _ _ trace)
    change 24 + early.environmentRecall.length = 26 at budget
    omega
  change expect _ value ≤ _
  rw [show 24 = 6 + 18 from rfl, ReactiveApplication.runRounds_add,
    expect_bind_tower_bounded _ _ value bound]
  apply expect_le_const _ _ (payoffIntegrable_of_bounded _ _ (C := C) fun _ =>
    expect_abs_le_of_bounded (show 0 ≤ C by dsimp [C]; linarith) bound) _
  intro later supported
  obtain ⟨raw⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) players allowed
    18 6 early later trace supported
  have length := app.runRounds_environmentRecall_length (scheduler q) players 6 early later
    supported
  apply pending_lottery_payoff_le q canDrop positive penalty deposit funded players allowed later
    raw (by omega)
  exact interim_pending q players 6 early later (by omega) (by omega) pending supported

/-- At any fixed fallible rate, a finite forfeit makes every missed-protection continuation
strictly worse than zero, even if the receiver rewards the delay. -/
theorem fixed_rate_deterrent (q : Chance) (canDrop : q.1 < 1) {reward : ℝ}
    (positive : 0 ≤ reward) :
    ∃ forfeit : ℝ, 0 ≤ forfeit ∧ ∀ deposit : Player → ℝ, 0 ≤ deposit alice →
      ∀ players : Player → app.Policy,
      (∀ who, menu.Admissible initial horizon (scheduler q) who (players who)) →
      ∀ early : app.Execution,
      (menu.protocol initial horizon (scheduler q)).Trace (some ⟨24, none, early⟩) →
      aliceEvent ∉ early.application.config.cut.completed →
      expect (app.runRounds (scheduler q) players 24 early)
        (fun final => payoff reward forfeit deposit (app.finished final) alice) < 0 := by
  have drop : 0 < 1 - q.1 := sub_pos.mpr canDrop
  let forfeit := reward / (1 - q.1) + 1
  have penalty : 0 ≤ forfeit := add_nonneg (div_nonneg positive drop.le) zero_le_one
  refine ⟨forfeit, penalty, ?_⟩
  intro deposit funded players allowed early trace pending
  apply lt_of_le_of_lt (missed_protected_payoff_le q canDrop positive penalty deposit funded
    players allowed early trace pending)
  dsimp only [forfeit]
  have cancel : (1 - q.1) * (reward / (1 - q.1)) = reward := by
    field_simp
  rw [mul_add, cancel, mul_one]
  linarith

end Vegas.Examples.LateOpeningLedger
