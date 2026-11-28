module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.BehavioralContinuity

@[expose] public section

/-! # Exact initialized readout at an assessment limit -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability Filter

variable {Player : Type} [Finite Player]
  {E T : ExecutionProtocol Player} {M : InformationModel E} {N : InformationModel T}
  [Finite E.History] [Finite T.History]

/-- If two converging behavioral sequences produce asymptotically equal
observed probabilities, their limiting observed laws agree. -/
theorem runBehavioral_map_eq_of_distributionError
    {Outcome : Type*} (sourceObserve : E.History → Outcome) (targetObserve : T.History → Outcome)
    (sourceFuel targetFuel : ℕ)
    {sourceSequence : ℕ → ∀ who, M.BehavioralPolicy who}
    {targetSequence : ℕ → ∀ who, N.BehavioralPolicy who}
    {source : ∀ who, M.BehavioralPolicy who} {target : ∀ who, N.BehavioralPolicy who}
    (sourceConverges : ∀ who (site : M.InformationSite who),
      PMFConvergesPointwise (fun n => sourceSequence n who site.1) (source who site.1))
    (targetConverges : ∀ who (site : N.InformationSite who),
      PMFConvergesPointwise (fun n => targetSequence n who site.1) (target who site.1))
    {distributionError : ℕ → ℝ} (distributionErrorVanishes : Tendsto distributionError atTop
      (nhds 0))
    (initialized : ∀ n outcome,
      |(((N.runBehavioral (targetSequence n) targetFuel).map targetObserve) outcome).toReal -
        (((M.runBehavioral (sourceSequence n) sourceFuel).map sourceObserve) outcome).toReal| ≤
          distributionError n) :
    (N.runBehavioral target targetFuel).map targetObserve =
      (M.runBehavioral source sourceFuel).map sourceObserve := by
  classical
  apply pmf_ext_toReal
  intro outcome
  let indicator (observed : Outcome) : ℝ := if outcome = observed then 1 else 0
  have sourceLimit := M.runBehavioralFrom_expect_tendsto (.of_finite_history)
    sourceSequence source sourceConverges (fun history => indicator (sourceObserve history))
    sourceFuel E.initHistory
  have targetLimit := N.runBehavioralFrom_expect_tendsto (.of_finite_history)
    targetSequence target targetConverges (fun history => indicator (targetObserve history))
    targetFuel T.initHistory
  let sourceMass n := expect (M.runBehavioral (sourceSequence n) sourceFuel)
    (fun history => indicator (sourceObserve history))
  let targetMass n := expect (N.runBehavioral (targetSequence n) targetFuel)
    (fun history => indicator (targetObserve history))
  have differenceVanishes : Tendsto (fun n => targetMass n - sourceMass n) atTop (nhds 0) := by
    apply squeeze_zero_norm _ distributionErrorVanishes
    intro n
    have bound := initialized n outcome
    rw [toReal_map_apply, toReal_map_apply] at bound
    simpa only [Real.norm_eq_abs] using bound
  have limits := sub_eq_zero.mp
    (tendsto_nhds_unique (targetLimit.sub sourceLimit) differenceVanishes)
  rw [toReal_map_apply, toReal_map_apply]
  exact limits

end GameTheory.Protocol.InformationModel
