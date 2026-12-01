module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerTimingDeviation

@[expose] public section

/-! # Posterior restrictions imposed by native sender deviations -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private theorem receipt_inputs_eq (bit : Bool) (label : Fin 3) (slot : Fin 2) (ok : Bool) :
    (afterExpiry bit label slot ok).network.inputs = [openingMessage bit] := by
  have prior := omitted_inputs bit label slot
  cases ok
  · exact prior
  · let e := beforeLottery bit label slot (slot == 0)
    change (e.includePending app (alice, 0)).network.inputs = _
    unfold ReactiveApplication.Execution.includePending
    rw [MessageNetwork.includePending, beforeLottery_lookup]
    exact prior

private theorem canonical_trace (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (ok : Bool) :
    Nonempty ((menu.protocol initial horizon (scheduler q)).Trace
      (some ⟨15, none, afterExpiry bit label slot ok⟩)) := by
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (scheduler q) _
    (initialPhysical_supported bit label)
  apply menu.trace_runRounds_of_admissible initial horizon (scheduler q) (latePlayers bit slot)
    (latePlayers_admissible q bit slot) 15 11 (initialExecution bit label) _ initialTrace
  rw [initialized_expiry]
  cases ok
  · exact mem_support_mix_right _ _ _ drops (by simp)
  · exact mem_support_mix_left _ _ _ offers (by simp)

private theorem canonical_settlement (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (ok : Bool)
    (p : Player → app.Policy) (allowed : ∀ i, menu.Admissible initial horizon (scheduler q) i (p i))
    (reward forfeit : ℝ) (deposit : Player → ℝ) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) p 15 (afterExpiry bit label slot ok)).support) :
    ∃ src, sourceReadout setup deadlines leaks (app.finished final) = some src ∧
      (setup.parameterOutcome parameter src).1.2 = label ∧
      aliceResult (publicOutcome program src) = (if ok then .success bit else .failure) ∧
      payoff reward forfeit deposit (app.finished final) alice =
        grossUtility reward (setup.parameterOutcome parameter src) alice -
          (if ok then 0 else forfeit) := by
  let e := afterExpiry bit label slot ok
  obtain ⟨trace⟩ := canonical_trace q offers drops bit label slot ok
  obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) p allowed
    0 15 e final trace reached
  have raw := menu.toRawTrace _ _ _ last
  obtain ⟨src, decoded⟩ := serviceSourceReadout_exists_of_terminal setup
    setup.informationDependencies deadlines.duration leaks ⟨0, none, final⟩
    (completes q _ raw ⟨rfl, rfl⟩)
  change sourceReadout setup deadlines leaks (app.finished final) = some src at decoded
  let other := Function.update p alice (fun _ _ => PMF.pure (⟨none⟩ : app.Action))
  have cursor := command_budget q _ (menu.toRawTrace _ _ _ trace)
  change 15 + e.environmentRecall.length = 26 at cursor
  have same := receiver_only_rounds q p other (Function.update_of_ne (by decide : bob ≠ alice) _ _
    |>.symm) 15 e (by omega)
  have sent : e.network.inputs.filter (fun m => decide (m.sender = alice)) = [openingMessage bit] :=
    by rw [show e.network.inputs = _ from receipt_inputs_eq ..]; rfl
  have own := (silent_policy_own_inputs other alice (Function.update_self ..) _).runRounds
    (scheduler q) 15 e final sent (same ▸ reached)
  have clean := no_charge_of_single_opening q bit final raw (by
    intro m member author
    apply List.mem_singleton.mp
    rw [← own]
    exact List.mem_filter.mpr ⟨member, decide_eq_true author⟩)
  have stored := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) p 15 e final reached)
    _ _ (expiry_publication bit label slot ok)
  have cell : final.application.config.store (.inr aliceEvent) =
      some (aliceResult (publicOutcome program src)) := by
    change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
    rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
    obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
    exact decodeState?_agrees (terminalRefs program) final.application.config.store _
      read alicePublication
  have known := terminal_label q p 15 e final reached src decoded
  have initLabel : executionLabel e = label := by
    apply Fin.ext
    unfold executionLabel
    change (e.application.config.inputs labelInput : Label).val.toNat = _
    rw [show e.application = _ from expiry_physical ..]
    cases ok <;> exact Int.toNat_natCast label.val
  refine ⟨src, decoded, known.trans initLabel, ?_, ?_⟩
  · exact Option.some.inj (cell.symm.trans stored)
  · rw [payoff, TerminalAudit.utility, clean, zero_mul, sub_zero]
    change (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ = _
    rw [decoded]
    change grossUtility reward _ alice -
      forfeit * (failedReveals program alice (publicOutcome program src) : ℝ) = _
    rw [sender_failed_count final src decoded _ stored]
    cases ok <;> norm_num [PublicationResult.isSuccess]

private theorem callback_support (q : Chance) (before final : app.Execution)
    (players : Player → app.Policy) (h : (menu.protocol initial horizon (scheduler q)).History)
    (state : h.state = some ⟨14, some bob, recorded before (.activate bob) before.application⟩)
    (cursor : before.environmentRecall.length = 11) (clock : before.application.clock = 3)
    (reached : final ∈ (app.runRounds (scheduler q) players 15 before).support) :
    app.finished final ∈ (app.finish initial horizon (scheduler q) players h.state).support := by
  have branch : app.finish initial horizon (scheduler q) players h.state =
      (app.runRounds (scheduler q) players 15 before).map app.finished := by
    rw [state, ReactiveApplication.runRounds, fixed_round q players before
      (recorded before (.activate bob) before.application) 11 (.activate bob) cursor rfl
      (bob_activation_no_sample _ (by omega))]
    rfl
  rw [branch, PMF.support_map]
  exact ⟨final, reached, rfl⟩

/-- In a preserving raw sequential equilibrium each successful late receipt assigns
between one fifth and two fifths of its posterior probability to each label. This follows from
Alice's unilateral deviation, separately for each published bit and each send time. -/
theorem preserving_posterior_bounds (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (profitable : reward / 2 < q.1 * reward - (1 - q.1) * forfeit)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (preserves : (app.roundsFrom initial (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
      (fun e => sourceReadout setup deadlines leaks (app.finished e)) =
        prior.map fun d => some (finalConfig d.1 d.2 true safe true))
    (bit : Bool) (representative : Fin 3) (slot : Fin 2) (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit representative (slot == 0)],
      (afterExpiry bit representative slot true).observe app bob)) :
    let labels := (a.belief bob site).map fun h => stateLabel h.1.state
    ∀ i, (labels i).toReal ∈ Set.Icc (1 / 5) (2 / 5) := by
  intro labels
  suffices cap : ∀ i, (labels i).toReal ≤ 2 / 5 by
    have total := pmf_weight_tsum_one labels
    rw [tsum_fintype, Fin.sum_univ_three] at total
    intro i
    refine ⟨?_, cap i⟩
    have first := cap 0
    have second := cap 1
    have third := cap 2
    fin_cases i <;> norm_num <;> linarith
  intro i
  by_contra! likely
  let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
  let changed := Function.update players alice (latePlayers bit slot alice)
  let branch := fun ok => app.runRounds (scheduler q) changed 15 (afterExpiry bit 0 slot ok)
  let value := fun e => payoff reward forfeit deposit (app.finished e) alice
  have okay (who) : menu.Admissible initial horizon (scheduler q) who (changed who) := by
    by_cases same : who = alice
    · subst who
      simpa only [changed, Function.update_self] using latePlayers_admissible q bit slot alice
    · simpa only [changed, Function.update_of_ne same] using
        menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy who
  obtain ⟨other, otherInfo, hist, state⟩ := successful_publication_history q offers bit 0 slot
  have same := receiver_record_eq bit bit 0 representative slot true (fun _ => rfl)
  have siteEq : other = site := Subtype.ext
    (otherInfo.trans ((congrArg some same).trans info.symm))
  subst other
  have gross (e : app.Execution) (reached : e ∈ (branch true).support) : value e = reward := by
    obtain ⟨src, read, label, opened, paid⟩ := canonical_settlement q offers drops bit 0 slot
      true changed okay reward forfeit deposit e reached
    have samePlay := receiver_only_rounds q changed players
      (Function.update_of_ne (by decide : bob ≠ alice) _ _) 15 (afterExpiry bit 0 slot true)
      (by fin_cases slot <;> change 7 < 11 <;> decide)
    obtain ⟨ans, guess, published, named, _⟩ := optimal_answer_after_success q bit representative
      slot reward forfeit deposit penalty (by linarith) a equilibrium site info ⟨i, likely⟩ hist
      (app.finished e)
      (callback_support q _ e players hist.1 state (by fin_cases slot <;> rfl)
        (by rw [expiry_physical]; rfl) (samePlay ▸ reached))
    rw [publicAnswer_of_decode e src read] at published
    change bobResult (setup.parameterOutcome parameter src).2 = .success ans at published
    change aliceResult (setup.parameterOutcome parameter src).2 = .success bit at opened
    change value e = _ at paid
    rw [paid, grossUtility, published]
    have small := guess.isLt
    have nonnegative := Int.natCast_nonneg guess.val
    simp only [↓reduceIte, opened, PublicationResult.isSuccess, named, label, sub_zero]
    have nonzero : (guess.val : Int) + 1 ≠ 0 := by omega
    have namedRange : 1 ≤ (guess.val : Int) + 1 ∧ (guess.val : Int) + 1 ≤ 3 := by omega
    simp [nonzero, namedRange]
  have loss (e : app.Execution) (reached : e ∈ (branch false).support) : -forfeit ≤ value e := by
    obtain ⟨src, _, _, _, paid⟩ := canonical_settlement q offers drops bit 0 slot false
      changed okay reward forfeit deposit e reached
    change value e = _ at paid
    rw [paid]
    have lower := (alice_gross_bounds positive (setup.parameterOutcome parameter src)).1
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  have integrable (law : PMF app.Execution) : PayoffIntegrable law value :=
    payoffIntegrable_of_bounded law value (fun e =>
      sender_payoff_abs_bound positive penalty deposit funded (app.finished e))
  have offered : expect (branch true) value = reward :=
    (expect_congr_on_support (g := fun _ => reward) gross).trans (expect_constant _ _)
  have dropped : -forfeit ≤ expect (branch false) value := by
    rw [← expect_constant (branch false) (-forfeit)]
    exact expect_mono loss (payoffIntegrable_constant ..) (integrable _)
  have upper := preserving_deviation_le_half q positive penalty deposit funded a equilibrium
    preserves _ (latePlayers_admissible q bit slot alice) bit 0
  change expect (app.runRounds (scheduler q) changed (11 + 15) _) value ≤ _ at upper
  rw [ReactiveApplication.runRounds_add, unilateral_late_lottery q bit 0 slot reward forfeit
    deposit penalty strict a equilibrium, mix_bind, PMF.pure_bind, PMF.pure_bind] at upper
  change expect (mix q.1 q.2.1 q.2.2 (branch true) (branch false)) value ≤ _ at upper
  rw [expect_mix _ _ _ _ _ _ (integrable _) (integrable _), offered] at upper
  linarith [mul_le_mul_of_nonneg_left dropped (sub_nonneg.mpr q.2.2)]

end Vegas.Examples.LateOpeningLedger
