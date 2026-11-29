module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.InformationLocalization
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Local gains in bounded-payoff protocols -/

noncomputable section

namespace GameTheory.IncentiveComparison

open GameTheory.Math.Probability

variable {Outcome : Type*} {fine coarse : IncentiveComparison Outcome} {weight : ℝ}

/-- The localization identity also scales integrated incentive gains when
the carrier is infinite. -/
theorem IsLocalizedIn.gain_eq (localized : fine.IsLocalizedIn coarse weight)
    (utility : Outcome → ℝ) {bound : ℝ}
    (bounded : ∀ result, |utility result| ≤ bound) :
    expect coarse.alternative utility - expect coarse.prescribed utility =
      weight * (expect fine.alternative utility - expect fine.prescribed utility) := by
  have integrable (law : PMF Outcome) := payoffIntegrable_of_bounded law utility bounded
  simp only [expect]
  rw [← (integrable coarse.alternative).summable.tsum_sub
    (integrable coarse.prescribed).summable,
    ← (integrable fine.alternative).summable.tsum_sub
      (integrable fine.prescribed).summable, ← tsum_mul_left]
  apply tsum_congr
  intro result
  have point := congrArg (fun law : EuclideanSpace ℝ Outcome => law result) localized
  simp only [difference, PiLp.smul_apply, smul_eq_mul] at point
  calc
    (coarse.alternative result).toReal * utility result -
        (coarse.prescribed result).toReal * utility result =
      -((coarse.prescribed result).toReal - (coarse.alternative result).toReal) * utility result :=
        by ring
    _ = weight * ((fine.alternative result).toReal * utility result -
        (fine.prescribed result).toReal * utility result) := by rw [point]; ring

end GameTheory.IncentiveComparison

namespace GameTheory.Protocol.InformationModel

open Filter GameTheory.Math.Probability
open scoped ENNReal

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] (M : InformationModel E)

omit [DecidableEq Player] in
/-- Consistency forces Bayes at positive-mass sites even on infinite fibers.
Pairwise odds eliminate the normalization factor before taking limits. -/
theorem BehavioralAssessment.IsSequentiallyConsistent.isBayesConsistent_of_pointwise
    {assessment : M.BehavioralAssessment} (antichain : M.DecisionInformationAntichain)
    (consistent : assessment.IsSequentiallyConsistent antichain) :
    BehavioralAssessment.IsBayesConsistent M assessment antichain := by
  obtain ⟨sequence, approximates, converges⟩ := consistent
  intro who site positive history
  let mass := M.informationMass assessment.strategy who site
  let reach (h : M.InformationHistory who site.1) := M.historyReachWeight assessment.strategy h.1
  let belief := assessment.belief who site
  have massFinite : mass ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (M.informationMass_le_one
    assessment.strategy who site (antichain who site)) ENNReal.one_lt_top)
  have anchorExists : ∃ anchor, reach anchor ≠ 0 := by
    by_contra! none
    have zero : mass = 0 := tsum_eq_zero_iff.mpr none
    exact positive.ne' zero
  obtain ⟨anchor, anchorPos⟩ := anchorExists
  have odds (other : M.InformationHistory who site.1) :
      belief other * reach anchor = belief anchor * reach other := by
    have reference h (n : ℕ) := (approximates n).2 who site
      (M.informationMass_pos_of_fullSupport _ (approximates n).1 who site) h
    have same (n : ℕ) : (sequence n).belief who site other *
        M.historyReachWeight (sequence n).strategy anchor.1 =
      (sequence n).belief who site anchor * M.historyReachWeight (sequence n).strategy other.1 := by
      rw [reference other n, reference anchor n, div_eq_mul_inv, div_eq_mul_inv]
      simp only [mul_left_comm, mul_comm]
    have left := ENNReal.Tendsto.mul (converges.belief who site other)
      (Or.inr ((M.runBehavioral assessment.strategy anchor.1.trace.length).apply_ne_top _))
      (converges.historyReachWeight anchor.1) (Or.inr (PMF.apply_ne_top _ _))
    have right := ENNReal.Tendsto.mul (converges.belief who site anchor)
      (Or.inr ((M.runBehavioral assessment.strategy other.1.trace.length).apply_ne_top _))
      (converges.historyReachWeight other.1) (Or.inr (PMF.apply_ne_top _ _))
    exact tendsto_nhds_unique left (right.congr (fun n => (same n).symm))
  have normalized : reach anchor = belief anchor * mass := by
    calc
      _ = (∑' other, belief other * reach anchor) := by
        rw [ENNReal.tsum_mul_right, belief.tsum_coe, one_mul]
      _ = ∑' other, belief anchor * reach other := tsum_congr odds
      _ = _ := ENNReal.tsum_mul_left
  have anchorBelief : belief anchor ≠ 0 := by
    intro zero
    exact anchorPos (by simp [normalized, zero])
  change belief history = reach history / mass
  have weighted : belief history * mass = reach history := by
    apply (ENNReal.mul_right_inj anchorBelief (belief.apply_ne_top anchor)).mp
    calc belief anchor * (belief history * mass) = belief history * reach anchor := by
          rw [mul_left_comm, ← normalized]
      _ = _ := odds history
  exact (ENNReal.eq_div_iff positive.ne' massFinite).mpr (by rw [mul_comm]; exact weighted)

/-- Root Nash error bounds a reached site's gain after multiplication by its
reach probability. The comparison uses all behavioral replacement policies. -/
theorem reached_gain_mul_le_nash_error (assessment : M.BehavioralAssessment)
    (decisionMemory : M.DecisionRecall) {fuel : Nat} (finiteHorizon : E.BoundedHorizon fuel)
    (payoff : E.History → Player → ℝ) (bound : Player → ℝ)
    (bounded : ∀ history who, |payoff history who| ≤ bound who)
    (consistent : assessment.IsSequentiallyConsistent decisionMemory.decisionInformationAntichain)
    {error : ℝ} (root : IsεNash (M.toBehavioralGameForm fuel) payoff error assessment.strategy)
    {who : Player} (site : M.InformationSite who)
    (positive : 0 < M.informationMass assessment.strategy who site)
    (replacement : M.BehavioralPolicy who) :
    let ends := finiteHorizon.wellFoundedHistories
    let localGame := M.assessmentComparison ends id assessment who (site, replacement)
    (M.informationMass assessment.strategy who site).toReal *
      (expect localGame.alternative (payoff · who) -
        expect localGame.prescribed (payoff · who)) ≤ error := by
  let ends := finiteHorizon.wellFoundedHistories
  have bayes := BehavioralAssessment.IsSequentiallyConsistent.isBayesConsistent_of_pointwise
    M _ consistent
  have localized := M.assessmentComparison_isLocalizedIn ends id assessment site
    (decisionMemory.decisionInformationAntichain who site)
    (M.isClosedBelow_of_decisionRecall decisionMemory site)
    positive (bayes who site positive) replacement
  dsimp only
  rw [← localized.gain_eq (payoff · who) (fun result => bounded result who)]
  have rootBound := (isεNash_iff_expect_le_of_integrable
    (form := M.toBehavioralGameForm fuel) (profile := assessment.strategy) payoff
    (fun strategies player => payoffIntegrable_of_bounded _ _
      (fun history => bounded history player))).mp root who
    (M.spliceBehavioral site replacement (assessment.strategy who))
  simp only [behavioralRootComparison, PMF.map_id,
    M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends finiteHorizon]
  change expect (M.runBehavioral (Profile.update (sig := M.behavioralSignature)
    assessment.strategy who (M.spliceBehavioral site replacement (assessment.strategy who)))
    fuel) (payoff · who) - expect (M.runBehavioral assessment.strategy fuel)
      (payoff · who) ≤ error
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using rootBound)

/-- Exact Nash, consistent beliefs and optimal continuation at unreached
sites suffice for SE on the full bounded-payoff history carrier. -/
theorem sequentialEquilibrium_of_bounded_nash (assessment : M.BehavioralAssessment)
    (decisionMemory : M.DecisionRecall) {fuel : Nat} (finiteHorizon : E.BoundedHorizon fuel)
    (payoff : E.History → Player → ℝ) (bound : Player → ℝ)
    (bounded : ∀ history who, |payoff history who| ≤ bound who)
    (consistent : assessment.IsSequentiallyConsistent decisionMemory.decisionInformationAntichain)
    (root : IsNash (M.toBehavioralGameForm fuel) (euPreference payoff) assessment.strategy)
    (unreached : ∀ who (deviation : M.AssessmentDeviation who),
      M.informationMass assessment.strategy who deviation.1 = 0 →
      (M.assessmentComparison finiteHorizon.wellFoundedHistories id assessment who
        deviation).Holds (payoff · who)) :
    assessment.IsSequentialEquilibrium decisionMemory.decisionInformationAntichain
      finiteHorizon.wellFoundedHistories (fun who history => payoff history who) := by
  refine ⟨(M.isSequentiallyRational_iff_holds _ id assessment payoff).mpr ?_, consistent⟩
  rintro who ⟨site, policy⟩
  by_cases zero : M.informationMass assessment.strategy who site = 0
  · exact unreached who (site, policy) zero
  · let comparison := M.assessmentComparison finiteHorizon.wellFoundedHistories id assessment
      who (site, policy)
    have positive := pos_iff_ne_zero.2 zero
    have massFinite := ne_of_lt (lt_of_le_of_lt (M.informationMass_le_one assessment.strategy
      who site (decisionMemory.decisionInformationAntichain who site)) ENNReal.one_lt_top)
    have gain := M.reached_gain_mul_le_nash_error assessment decisionMemory finiteHorizon
      payoff bound bounded consistent ((isNash_iff_isεNash_zero _ _).mp root) site positive policy
    have localOptimal : expect comparison.alternative (payoff · who) ≤
        expect comparison.prescribed (payoff · who) := by
      apply sub_nonpos.mp
      exact nonpos_of_mul_nonpos_right gain (ENNReal.toReal_pos zero massFinite)
    exact (comparison.holds_iff_of_integrable _
      (payoffIntegrable_of_bounded _ _ (fun history => bounded history who))
      (payoffIntegrable_of_bounded _ _ (fun history => bounded history who))).mpr localOptimal

end GameTheory.Protocol.InformationModel
