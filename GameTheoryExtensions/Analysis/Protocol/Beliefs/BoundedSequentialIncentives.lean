module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.InformationLocalization
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Sequential consistency implies Bayes' rule at reached sites

The statement needs no finiteness of the sites: pairwise odds eliminate the normalization factor
before the limit is taken.
-/

noncomputable section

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

end GameTheory.Protocol.InformationModel
