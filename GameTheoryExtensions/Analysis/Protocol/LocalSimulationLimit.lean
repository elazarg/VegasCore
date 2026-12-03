module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.RestrictionIncentives
public import GameTheory.Analysis.Protocol.SequentialOneShot
public import GameTheoryExtensions.Protocol.ContinuationHorizon
public import GameTheoryExtensions.Analysis.Protocol.UniformPolicyLimit
public import GameTheory.Analysis.Protocol.Incentives
public import GameTheoryExtensions.Analysis.Protocol.ConsistencyCompletion
public import GameTheoryExtensions.Analysis.Protocol.GainComparison
public import GameTheoryExtensions.Analysis.Protocol.ReadoutLimit
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash

@[expose] public section

/-! # Sequential equilibrium from local continuation comparisons

Only pure local target deviations need a simulation, up to a uniformly vanishing
gain error. A local choice can instead have gain bounded by that same error.
This includes private response aliases at implementation-only decision sites.

All comparisons use the original source assessment sequence. Intermediate
behavioral realizations need neither be equilibria nor converge at unreachable
information sets. One common target subsequence supplies consistent beliefs;
decision recall then upgrades limiting local optimality to whole-policy SE by
the one-shot deviation principle, with no common decision clock.

The comparisons may be restricted to a set of copied information sites, provided
the limit is optimal at every other site by some separate argument such as
rational completion.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability Filter

variable {Player : Type} [Finite Player] [DecidableEq Player]
  {E T : ExecutionProtocol Player} {M : InformationModel E} {N : InformationModel T}
  [Finite E.History] [Finite T.History]
  [∀ who, DecidableEq (N.InfoState who)]

/-- A vanishing comparison error certifies one pure choice at a limiting
assessment. Only this site and choice need comparison hypotheses. The
source lottery may vary along the sequence because the source rationality
bound is uniform over its whole continuation policies. -/
theorem pureChoice_optimal_of_gain_comparison_limit
    (sourceFuel targetFuel : Nat) (sourcePayoff : E.History → Player → ℝ)
    (targetPayoff : T.History → Player → ℝ) (who : Player)
    {source : M.BehavioralAssessment} {sourceSequence : ℕ → M.BehavioralAssessment}
    (sourceConverges : BehavioralAssessmentConvergesPointwise sourceSequence source)
    (sourceRational : ∀ site : M.InformationSite who, source.IsSequentiallyRationalAt site
      (source.truncatedContinuationContext site (sourcePayoff · who) sourceFuel))
    {targetSequence : ℕ → N.BehavioralAssessment} {target : N.BehavioralAssessment}
    {index : ℕ → ℕ} (increasing : StrictMono index)
    (targetConverges : BehavioralAssessmentConvergesPointwise
      (fun n => targetSequence (index n)) target)
    {comparisonError : ℕ → ℝ} (errorVanishes : Tendsto comparisonError atTop (nhds 0))
    (site : N.InformationSite who) (choice : N.Choice who site.1)
    (localComparison : ∀ n,
      let context := (targetSequence n).truncatedContinuationContext site
        (targetPayoff · who) targetFuel
      GainComparison
        (context.value (((targetSequence n).strategy who).withLaw site.1 (PMF.pure choice)) -
          context.value ((targetSequence n).strategy who))
        (fun (deviation : M.AssessmentDeviation who) =>
          let context := (sourceSequence n).truncatedContinuationContext deviation.1
            (sourcePayoff · who) sourceFuel
          context.value deviation.2 - context.value ((sourceSequence n).strategy who))
        (comparisonError n)) :
    (target.truncatedContinuationContext site (targetPayoff · who) targetFuel).value
          ((target.strategy who).withLaw site.1 (PMF.pure choice)) ≤
      (target.truncatedContinuationContext site (targetPayoff · who) targetFuel).value
          (target.strategy who) := by
  classical
  have targetTransitions : T.FiniteTransitions := .of_finite_history
  let law : PMF (N.Choice who site.1) := PMF.pure choice
  obtain ⟨error, nonnegative, vanishes, bound⟩ :=
    sourceConverges.exists_uniform_policy_gain_bound who (sourcePayoff · who) sourceFuel
      sourceRational
  obtain ⟨largest, largestBound⟩ :=
    (Set.finite_range fun history : E.History => |sourcePayoff history who|).bddAbove
  have bounded (history : E.History) : |sourcePayoff history who| ≤ largest :=
    largestBound ⟨history, rfl⟩
  have largestNonnegative : 0 ≤ largest := (abs_nonneg _).trans (bounded E.initHistory)
  have sourceGainBounded (n : ℕ) (deviation : M.AssessmentDeviation who) :
      let context := (sourceSequence n).truncatedContinuationContext deviation.1
        (sourcePayoff · who) sourceFuel
      |context.value deviation.2 - context.value ((sourceSequence n).strategy who)| ≤
        2 * largest := by
    let first := M.assessmentLawWith (M.truncatedRunner sourceFuel) (sourceSequence n)
      deviation.1 deviation.2
    let second := M.assessmentLawWith (M.truncatedRunner sourceFuel) (sourceSequence n)
      deviation.1 ((sourceSequence n).strategy who)
    change |expect first (sourcePayoff · who) - expect second (sourcePayoff · who)| ≤ 2 * largest
    have firstBound := expect_abs_le_of_bounded (μ := first) largestNonnegative bounded
    have secondBound := expect_abs_le_of_bounded (μ := second) largestNonnegative bounded
    exact (abs_sub _ _).trans (by linarith)
  have targetBound (n : ℕ) :
      let context := (targetSequence n).truncatedContinuationContext site
        (targetPayoff · who) targetFuel
      context.value (((targetSequence n).strategy who).withLaw site.1 law) -
        context.value ((targetSequence n).strategy who) ≤ error n + comparisonError n := by
    rcases localComparison n with harmless | ⟨mixture, comparison⟩
    · exact harmless.trans (le_add_of_nonneg_left (nonnegative n))
    · apply comparison.trans
      have estimate := expect_le_const mixture _
        (payoffIntegrable_of_bounded mixture _ (C := 2 * largest) (sourceGainBounded n))
        (error n) fun deviation _ => bound n deviation.1 deviation.2
      linarith
  have alternate := targetConverges.context_value targetTransitions
    site (targetPayoff · who)
    targetFuel (fun n => ((targetSequence (index n)).strategy who).withLaw site.1 law)
    ((target.strategy who).withLaw site.1 law) (by
      intro decision
      by_cases same : decision = site
      · subst decision
        simpa only [BehavioralPolicy.withLaw_self] using pmfConvergesPointwise_const law
      · have different : decision.1 ≠ site.1 := fun equal => same (Subtype.ext equal)
        simpa only [BehavioralPolicy.withLaw_of_ne _ _ _ different] using
          targetConverges.strategy who decision)
  have prescribed := targetConverges.context_value targetTransitions
    site (targetPayoff · who)
      targetFuel (fun n => (targetSequence (index n)).strategy who) (target.strategy who)
        (targetConverges.strategy who)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto (alternate.sub prescribed)
    (by simpa only [zero_add, Function.comp_def] using
      (vanishes.add errorVanishes).comp increasing.tendsto_atTop)
    (Eventually.of_forall fun n => targetBound (index n)))

end GameTheory.Protocol.InformationModel
