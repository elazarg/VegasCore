module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.RareOperaDeposit
public import Vegas.Game.SpreadCoverageBudget

@[expose] public section

/-! # Collateral at a fixed audit coverage and payoff spread -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Enforcement
open OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts

/-- The venue service with a specified batch capture rate, reliable report delivery,
and the deposit certified by the twenty-unit spread. -/
def rareOperaSpecAtCoverage (t : Set.Ioo (0 : ℝ) 1) (q : Set.Ioc (0 : ℝ) 1) :
    ClientSpec setup rt leaks bounds OddsEvensService.horizon OddsEvensService.scheduler
      (fun _ => ()) (publicationUtility (rareOperaCash t)) (fun _ => 0) where
  __ := rareOperaSpec t
  evidenceService := EvidenceReportService.thinned ⟨q.val, q.property.1.le, q.property.2⟩
    ⟨1, zero_le_one, le_rfl⟩
  observationRate := fun _ => q.val
  deliveryRate := fun _ => 1
  delivery_nonnegative := fun _ => zero_le_one
  coverage := thinnedCountEvidence_coverage ⟨q.val, q.property.1.le, q.property.2⟩
    ⟨1, zero_le_one, le_rfl⟩
  deposit := fun _ => 20 / q.val
  deposit_nonnegative := fun _ => div_nonneg (by norm_num) q.property.1.le
  funded c d who := by
    have gap := (rareOperaSpec t).funded c d who
    change _ ≤ (1 / 2 : ℝ) * (1 / 2) * 80 at gap
    change _ ≤ q.val * 1 * (20 / q.val)
    rw [mul_one, mul_div_cancel₀ _ q.property.1.ne']
    norm_num at gap
    linarith only [gap]

/-- Every implementing assessment in the thinned venue game must collect at least
the disclosure gain in expectation. This holds at every positive coverage. -/
theorem rareOpera_deposit_at_coverage (t : Set.Ioo (0 : ℝ) 1) (q : Set.Ioc (0 : ℝ) 1)
    (deposit : Player → ℝ) (nonnegative : ∀ i, 0 ≤ deposit i)
    (implements : (rareOperaSpecAtCoverage t q).ImplementsAtDeposit
      (rareOperaAssessment t) deposit) :
    20 * (1 - t.val)^2 ≤ q.val * deposit even := by
  classical
  let converted := fun i => 4 * q.val * deposit i
  have equivalent : (rareOperaSpec t).ImplementsAtDeposit (rareOperaAssessment t) converted := by
    obtain ⟨assessment, rational, law⟩ := implements
    refine ⟨assessment, ?_, law⟩
    have same (i : Player) (state : app.ProtocolState) :
        TerminalAudit.utility (exclusionBase setup rt (fun _ => ())
          (publicationUtility (rareOperaCash t)) (fun _ => 0) leaks) app.stateTraffic
          ((countAudit rt) leaks (rareOperaSpec t).evidenceService.sample) converted state i =
        TerminalAudit.utility (exclusionBase setup rt (fun _ => ())
          (publicationUtility (rareOperaCash t)) (fun _ => 0) leaks) app.stateTraffic
          ((countAudit rt) leaks (rareOperaSpecAtCoverage t q).evidenceService.sample)
            deposit state i := by
      unfold TerminalAudit.utility TerminalAudit.charge
      simp only [rareOperaSpec, OddsEvensRaw.boundedSpecification, rareOperaSpecAtCoverage,
        OddsEvensRaw.evidenceService, thinnedCountAudit_charge_eq]
      split <;> simp [converted, OddsEvensRaw.halfRate]
      ring
    simpa only [same] using rational
  have floor := rareOpera_deposit_le t converted
    (fun i => mul_nonneg (mul_nonneg (by norm_num) q.property.1.le) (nonnegative i)) equivalent
  dsimp only [converted] at floor
  linarith

end Vegas.Examples.CoordinationService

namespace Vegas

open Examples.CoordinationService
open Filter Topology

/-- For each nonnegative spread and each positive collection rate up to one, the least
uniform nominal cap is their quotient. The venue witnesses change the physical evidence
kernel with coverage, and every implementing native assessment is subject to the bound. -/
theorem uniformDepositCap_iff_div_le {spread cap : ℝ} (q : Set.Ioc (0 : ℝ) 1)
    (nonnegative : 0 ≤ spread) : UniformDepositCap spread q.val cap ↔ spread / q.val ≤ cap := by
  refine ⟨fun guarantee => ?_, uniformDepositCap_of_div_le nonnegative q.property.1⟩
  let scale := spread / 20
  have scaleNonneg : 0 ≤ scale := div_nonneg nonnegative (by norm_num)
  have witness (t : Set.Ioo (0 : ℝ) 1) :
      ∃ deposit, (∀ i, deposit i ∈ Set.Icc 0 cap) ∧
        ((rareOperaSpecAtCoverage t q).scaleUtilities (fun _ => scale)
          (fun _ => scaleNonneg)).ImplementsAtDeposit (rareOperaAssessment t) deposit := by
    let spec := rareOperaSpecAtCoverage t q
    let scaled := spec.scaleUtilities (fun _ => scale) (fun _ => scaleNonneg)
    apply guarantee scaled (rareOperaAssessment t)
      (spec.sourceEquilibrium_scale _ (rareOpera_source_sequential t) _ (fun _ => scaleNonneg))
      (fun _ => mul_one _)
    intro c d who
    refine (scaled.funded c d who).trans_eq ?_
    change q.val * 1 * (spread / 20 * (20 / q.val)) = spread
    field_simp [q.property.1.ne']
  by_cases zero : spread = 0
  · obtain ⟨d, bounded, _⟩ := witness ⟨1 / 2, by constructor <;> norm_num⟩
    simpa only [zero, zero_div] using
      (bounded Examples.OddsEvens.even).1.trans (bounded Examples.OddsEvens.even).2
  have positive : 0 < scale := div_pos (lt_of_le_of_ne nonnegative (Ne.symm zero)) (by norm_num)
  have bound (t : Set.Ioo (0 : ℝ) 1) : spread * (1 - t.val)^2 ≤ cap * q.val := by
    obtain ⟨deposit, bounded, implements⟩ := witness t
    have old := (rareOperaSpecAtCoverage t q).implementsAtDeposit_unscale (rareOperaAssessment t)
      (fun _ => scale) (fun _ => positive) deposit implements
    have floor := rareOpera_deposit_at_coverage t q _
      (fun i => div_nonneg (bounded i).1 positive.le) old
    rw [← mul_div_assoc] at floor
    have paid := (le_div_iff₀ positive).mp floor
    have ceiling := mul_le_mul_of_nonneg_left (bounded Examples.OddsEvens.even).2 q.property.1.le
    dsimp only [scale] at paid
    linarith
  apply (div_le_iff₀ q.property.1).mpr
  have limit : Tendsto (fun t : ℝ => spread * (1 - t)^2) (𝓝[>] 0) (𝓝 spread) := by
    have continuous : Continuous (fun t : ℝ => spread * (1 - t)^2) := by fun_prop
    simpa only [ContinuousWithinAt, sub_zero, one_pow, mul_one] using
      continuous.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply le_of_tendsto limit
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact bound ⟨t, ht⟩

end Vegas
