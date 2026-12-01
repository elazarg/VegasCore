module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.PreservingPosterior
public import Vegas.Examples.LateLeak.Impossibility

@[expose] public section

/-! # Private labels with opposite strict preferences over native send times -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Math.Probability
  GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private def marker (published : Bool) : PublicationResult Answer :=
  .success (answerValue (if published then 0 else 5))

private def onMarker (reward forfeit : ℝ) (l : Fin 3) (published : Bool) : ℝ :=
  if published then reward / 2 else (if l = 0 then reward else 0) - forfeit

private def offMarker (reward forfeit : ℝ) (l : Fin 3) (published : Bool) : ℝ :=
  if published then (if l.val < 2 then reward else 0)
  else (if l = 1 then reward else 0) - forfeit

private def branchValue (reward forfeit : ℝ) (label : Fin 3) (published : Bool) (mass : ℝ) : ℝ :=
  mass * onMarker reward forfeit label published +
    (1 - mass) * offMarker reward forfeit label published

private theorem branch_mean (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let law := app.runRounds (scheduler q) p 15 (afterExpiry bit label slot published)
    expect law (fun e => payoff reward forfeit deposit (app.finished e) alice) =
      branchValue reward forfeit label published
        ((receiptAnswers q p bit 0 slot published (marker published)).toReal) := by
  classical
  intro p law
  let responses := receiptAnswers q p bit label slot published
  let score := fun x : PublicationResult Answer => if x = marker published then
    onMarker reward forfeit label published else offMarker reward forfeit label published
  have possible : if published then 0 < q.1 else q.1 < 1 := by cases published <;> assumption
  obtain ⟨site, info, h, rec⟩ := receipt_history q bit label slot published possible
  have same := receipt_answers_eq q bit bit label 0 slot published possible (fun _ => rfl) p
  have value : expect law (fun e => payoff reward forfeit deposit (app.finished e) alice) =
      expect responses score := by
    change _ = expect (law.map (publicAnswer ∘ app.finished)) score
    rw [expect_map]
    apply expect_congr_on_support
    intro z visited
    let reply := publicAnswer (app.finished z)
    have supp : reply ∈ responses.support := (PMF.mem_support_map_iff ..).2 ⟨z, visited, rfl⟩
    rw [show responses = _ from (rec p).symm] at supp
    obtain ⟨s, reached, eq⟩ := (PMF.mem_support_map_iff ..).1 supp
    have optimal := equilibrium_receipt_best_reply q bit label slot published reward forfeit
      deposit penalty funded a equilibrium site info h s reached
    rw [eq] at optimal
    obtain ⟨x, named, shape⟩ := best_reply_shape _ published reply optimal
    obtain ⟨src, read, hidden, outcome, paid⟩ := canonical_settlement q offers drops bit label slot
      published p (menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy)
      reward forfeit deposit z visited
    have answer := (publicAnswer_of_decode z src read).symm.trans named
    change bobResult (setup.parameterOutcome parameter src).2 = _ at answer
    change aliceResult (setup.parameterOutcome parameter src).2 = _ at outcome
    change _ = score reply
    rw [paid, grossUtility, answer, named]
    simp only [↓reduceIte, outcome, hidden]
    cases published <;> fin_cases label <;> fin_cases x <;>
      norm_num at shape <;>
      norm_num [score, marker, onMarker, offMarker, answerValue, PublicationResult.isSuccess,
        Fin.ext_iff]
  rw [value, lateLeak_expect_two_point responses (marker published) score
    (offMarker reward forfeit label published) (fun x _ hx => ite_eq_right hx)]
  change _ = branchValue _ _ _ _ (_ : ℝ)
  rw [show responses = _ from same]
  simp [score, branchValue]

/-- Alice's conditional settled payoff when she alone chooses a specified late turn. -/
def timingValue (q : Chance) (p : Player → app.Policy) (reward forfeit : ℝ)
    (deposit : Player → ℝ) (bit : Bool) (label : Fin 3) (slot : Fin 2) : ℝ :=
  expect (app.runRounds (scheduler q) (Function.update p alice (latePlayers bit slot alice))
    horizon (initialExecution bit label))
    (fun e => payoff reward forfeit deposit (app.finished e) alice)

private theorem timing_value_eq (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 ≤ reward) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    timingValue q p reward forfeit deposit bit label slot =
      q.1 * branchValue reward forfeit label true
        ((receiptAnswers q p bit 0 slot true (marker true)).toReal) +
      (1 - q.1) * branchValue reward forfeit label false
        ((receiptAnswers q p bit 0 slot false (marker false)).toReal) := by
  intro p
  let updated := Function.update p alice (latePlayers bit slot alice)
  let start := initialExecution bit label
  let value := fun e => payoff reward forfeit deposit (app.finished e) alice
  let law := fun ok => app.runRounds (scheduler q) updated 15 (afterExpiry bit label slot ok)
  have same (ok : Bool) :
      law ok = app.runRounds (scheduler q) p 15 (afterExpiry bit label slot ok) :=
    receiver_only_rounds q updated p (Function.update_of_ne (by decide : bob ≠ alice) _ _) 15
      (afterExpiry bit label slot ok) (by cases ok <;> fin_cases slot <;> change 7 < 11 <;> decide)
  have integrable (mu : PMF app.Execution) : PayoffIntegrable mu value :=
    payoffIntegrable_of_bounded _ _ (fun z =>
      sender_payoff_abs_bound positive penalty deposit funded (app.finished z))
  change expect (app.runRounds (scheduler q) updated (11 + 15) start) value = _
  rw [ReactiveApplication.runRounds_add, unilateral_late_lottery q bit label slot reward forfeit
    deposit penalty strict a equilibrium, mix_bind, PMF.pure_bind, PMF.pure_bind]
  change expect (mix q.1 q.2.1 q.2.2 (law true) (law false)) value = _
  rw [expect_mix _ _ _ _ _ _ (integrable _) (integrable _), same, same]
  exact congrArg₂ (· + ·)
    (congrArg (q.1 * ·) (branch_mean q offers drops reward forfeit deposit penalty
      (by linarith) a equilibrium bit label slot true))
    (congrArg ((1 - q.1) * ·) (branch_mean q offers drops reward forfeit deposit penalty
      (by linarith) a equilibrium bit label slot false))

/-- In every native sequential equilibrium two private labels of the same bit strictly
prefer opposite unilateral timing deviations. Both values include the physical service
lottery, the receiver's equilibrium continuation, the audit and the fixed forfeit. -/
theorem opposite_timing_preferences (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 < reward) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let value := timingValue q p reward forfeit deposit
    ∃ bit early late, value bit early 1 < value bit early 0 ∧
      value bit late 0 < value bit late 1 := by
  intro p value
  let w := fun b slot => (receiptAnswers q p b 0 slot false (marker false)).toReal
  let s := fun b slot => (receiptAnswers q p b 0 slot true (marker true)).toReal
  have seen (b) : w b 0 = if b then 1 else 0 := by
    unfold w
    rw [observed_expiry_answer_law q drops reward forfeit deposit penalty (by linarith)
      a equilibrium b 0]
    cases b <;> norm_num [marker, PMF.pure_apply, answerValue]
  have blind : w true 1 = w false 1 :=
    congrArg (fun law : PMF (PublicationResult Answer) => (law (marker false)).toReal)
      (receipt_answers_eq q true false 0 0 1 false drops (by simp) p)
  obtain ⟨bit, diff⟩ : ∃ b, w b 0 ≠ w b 1 := by
    by_cases zero : w false 1 = 0
    · exact ⟨true, by rw [seen, blind, zero]; norm_num⟩
    · exact ⟨false, by rw [seen]; exact Ne.symm zero⟩
  let pull := q.1 * (s bit 1 - s bit 0) * (reward / 2)
  let leak := (1 - q.1) * (w bit 0 - w bit 1) * reward
  have separates : leak ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr drops.ne') (sub_ne_zero.mpr diff)) positive.ne'
  let label : LateLeakLabel → Fin 3 := fun l => match l with
    | .a => 0 | .b => 1 | .c => 2
  have delta (l) : value bit (label l) 0 - value bit (label l) 1 =
      lateLeakLabelPreference pull leak l := by
    change timingValue q p reward forfeit deposit bit (label l) 0 -
      timingValue q p reward forfeit deposit bit (label l) 1 = _
    rw [timing_value_eq q offers drops reward forfeit positive.le deposit penalty funded strict a
      equilibrium, timing_value_eq q offers drops reward forfeit positive.le deposit penalty funded
      strict a equilibrium]
    cases l <;> simp [branchValue, onMarker, offMarker, label, pull, leak, s, w,
      lateLeakLabelPreference] <;> ring
  obtain ⟨early, late, hi, lo⟩ := lateLeak_opposite_label_preferences pull leak separates
  exact ⟨bit, label early, label late, by linarith [delta early], by linarith [delta late]⟩

/-- A forfeit below half the reward fails in the native game at every nondegenerate
inclusion rate. On the true-bit, label-zero draw Alice can disclose at the first late
turn. She receives at least half the reward on acceptance and the full reward less the
forfeit on expiry, since Bob saw her pending bit. -/
theorem no_preserving_equilibrium_of_small_forfeit (q : Chance) (offers : 0 < q.1)
    (drops : q.1 < 1) (reward forfeit : ℝ) (penalty : 0 ≤ forfeit) (small : forfeit < reward / 2)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    (app.roundsFrom initial (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
      (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
        prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  intro preserves
  let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
  have positive : 0 ≤ reward := by linarith
  let safeMass := (receiptAnswers q p true 0 0 true (marker true)).toReal
  have cap : safeMass ≤ 1 := pmf_toReal_apply_le_one _ _
  have seen : (receiptAnswers q p true 0 0 false (marker false)).toReal = 1 := by
    rw [observed_expiry_answer_law q drops reward forfeit deposit penalty (by linarith)
      a equilibrium]
    simp [marker]
  have upper := preserving_deviation_le_half q positive penalty deposit funded a equilibrium
    preserves _ (latePlayers_admissible q true 0 alice) true 0
  change timingValue q p reward forfeit deposit true 0 0 ≤ reward / 2 at upper
  rw [timing_value_eq q offers drops reward forfeit positive deposit penalty funded strict a
    equilibrium, seen] at upper
  change q.1 * branchValue reward forfeit 0 true safeMass +
    (1 - q.1) * branchValue reward forfeit 0 false 1 ≤ reward / 2 at upper
  norm_num [branchValue, onMarker, offMarker] at upper
  have success : reward / 2 ≤ safeMass * (reward / 2) + (1 - safeMass) * reward := by
    nlinarith [mul_nonneg (sub_nonneg.mpr cap) positive]
  linarith [mul_le_mul_of_nonneg_left success q.2.1,
    mul_pos (sub_pos.mpr drops) (show 0 < reward - forfeit - reward / 2 by linarith)]

end Vegas.Examples.LateOpeningLedger
