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

/-- Sequential rationality at a common consistent assessment limit, from local
comparisons at copied information sites and optimality of the limit at the
remaining free sites. At a copied site, every local target gain is bounded by an
original-source gain mixture, up to one uniformly vanishing error. Mixtures may
depend on the perturbation, site, and pure local choice; the source and target games
and utilities remain fixed. An error-bound-only branch covers harmless
implementation choices with no source decision site. At a free site the limit
itself must already be optimal against single-site law changes, as rational
completion supplies; no comparison with the source is required there.

The perturbed target laws need only approach the perturbed source laws: every
observed outcome's probability may differ by a uniformly vanishing error. A
total-variation bound gives this. The limit laws then agree exactly.

The bounded target horizon covers completion. The source conclusion is its law
at the stated source fuel; choosing an adequate source horizon makes this a
terminal-law theorem. -/
theorem sequentialEquilibrium_of_copied_comparisons_limit_of_distributionError
    {Outcome : Type*} (sourceObserve : E.History → Outcome) (targetObserve : T.History → Outcome)
    (sourceFuel targetFuel : Nat)
    (targetBounded : T.BoundedHorizon targetFuel) (targetRecall : N.DecisionRecall)
    (utility : Outcome → Player → ℝ)
    (source : M.BehavioralAssessment) (sourceSequence : ℕ → M.BehavioralAssessment)
    (sourceConverges : BehavioralAssessmentConvergesPointwise sourceSequence source)
    (sourceRational : source.IsSequentiallyRationalFor fun who site =>
        source.truncatedContinuationContext site (fun history => utility (sourceObserve history)
            who) sourceFuel)
    (targetSequence : ℕ → N.BehavioralAssessment)
    (copied : ∀ who, N.InformationSite who → Prop)
    (comparisonError : ℕ → ℝ)
    (errorVanishes : Tendsto comparisonError atTop (nhds 0))
    (localComparisons : ∀ n who (site : N.InformationSite who), copied who site →
      ∀ choice : N.Choice who site.1,
      let comparison := N.assessmentComparisonWith (N.truncatedRunner
          targetFuel) targetObserve (targetSequence n)
        who (site, ((targetSequence n).strategy who).withLaw site.1 (PMF.pure choice))
      expect comparison.alternative (utility · who) -
          expect comparison.prescribed (utility · who) ≤ comparisonError n ∨
        ∃ mixture : PMF (M.AssessmentDeviation who),
          expect comparison.alternative (utility · who) -
              expect comparison.prescribed (utility · who) ≤
            expect mixture (fun deviation =>
              let sourceComparison := M.assessmentComparisonWith (M.truncatedRunner
                  sourceFuel) sourceObserve
                (sourceSequence n) who deviation
              expect sourceComparison.alternative (utility · who) -
                expect sourceComparison.prescribed (utility · who)) + comparisonError n)
    (distributionError : ℕ → ℝ) (distributionErrorVanishes : Tendsto distributionError atTop
      (nhds 0))
    (initialized : ∀ n outcome,
      |(((N.runBehavioral (targetSequence n).strategy targetFuel).map targetObserve)
          outcome).toReal -
        (((M.runBehavioral (sourceSequence n).strategy sourceFuel).map sourceObserve)
          outcome).toReal| ≤ distributionError n)
    (target : N.BehavioralAssessment) (index : ℕ → ℕ) (increasing : StrictMono index)
    (targetConverges : BehavioralAssessmentConvergesPointwise
      (fun n => targetSequence (index n)) target)
    (consistent : target.IsSequentiallyConsistent targetRecall.decisionInformationAntichain)
    (freeOptimal : ∀ who (site : N.InformationSite who), ¬ copied who site →
      ∀ law : PMF (N.Choice who site.1),
        (target.truncatedContinuationContext site
            (fun history => utility (targetObserve history) who) targetFuel).value
              ((target.strategy who).withLaw site.1 law) ≤
          (target.truncatedContinuationContext site
            (fun history => utility (targetObserve history) who) targetFuel).value
              (target.strategy who)) :
    target.IsSequentialEquilibriumFor targetRecall.decisionInformationAntichain
        (fun who site => target.truncatedContinuationContext site
          (fun history => utility (targetObserve history) who) targetFuel) ∧
      (N.runBehavioral target.strategy targetFuel).map targetObserve =
        (M.runBehavioral source.strategy sourceFuel).map sourceObserve := by
  classical
  have pureOptimal (who : Player) (site : N.InformationSite who)
      (choice : N.Choice who site.1) :
      (target.truncatedContinuationContext site
          (fun history => utility (targetObserve history) who) targetFuel).value
            ((target.strategy who).withLaw site.1 (PMF.pure choice)) ≤
        (target.truncatedContinuationContext site
          (fun history => utility (targetObserve history) who) targetFuel).value
            (target.strategy who) := by
    by_cases kept : copied who site
    · refine pureChoice_optimal_of_gain_comparison_limit sourceFuel targetFuel
        (utility ∘ sourceObserve) (utility ∘ targetObserve) who sourceConverges
        (sourceRational who) increasing targetConverges errorVanishes site choice ?_
      intro n
      have compared := localComparisons n who site kept choice
      simp only [assessmentComparisonWith, expect_map, Function.comp_def] at compared
      exact compared
    · exact freeOptimal who site kept (PMF.pure choice)
  refine ⟨target.isSequentialEquilibriumFor_of_pureChoices N targetRecall targetBounded
    (fun who history => utility (targetObserve history) who) consistent pureOptimal, ?_⟩
  exact runBehavioral_map_eq_of_distributionError sourceObserve targetObserve sourceFuel targetFuel
    (fun who site => (sourceConverges.strategy who site).subseq increasing)
    targetConverges.strategy (distributionErrorVanishes.comp increasing.tendsto_atTop)
    (fun n => initialized (index n))

/-- Local target gains bounded by original-source gain mixtures, up to one
uniformly vanishing error, preserve sequential rationality at a common consistent
assessment limit: the case of
`sequentialEquilibrium_of_copied_comparisons_limit_of_distributionError` in which every
information site is copied. -/
theorem sequentialEquilibrium_of_local_comparisons_limit_of_distributionError
    {Outcome : Type*} (sourceObserve : E.History → Outcome) (targetObserve : T.History → Outcome)
    (sourceFuel targetFuel : Nat)
    (targetBounded : T.BoundedHorizon targetFuel) (targetRecall : N.DecisionRecall)
    (utility : Outcome → Player → ℝ)
    (source : M.BehavioralAssessment) (sourceSequence : ℕ → M.BehavioralAssessment)
    (sourceConverges : BehavioralAssessmentConvergesPointwise sourceSequence source)
    (sourceRational : source.IsSequentiallyRationalFor fun who site =>
        source.truncatedContinuationContext site (fun history => utility (sourceObserve history)
            who) sourceFuel)
    (targetSequence : ℕ → N.BehavioralAssessment)
    (comparisonError : ℕ → ℝ)
    (errorVanishes : Tendsto comparisonError atTop (nhds 0))
    (localComparisons : ∀ n who (site : N.InformationSite who)
      (choice : N.Choice who site.1),
      let comparison := N.assessmentComparisonWith (N.truncatedRunner
          targetFuel) targetObserve (targetSequence n)
        who (site, ((targetSequence n).strategy who).withLaw site.1 (PMF.pure choice))
      expect comparison.alternative (utility · who) -
          expect comparison.prescribed (utility · who) ≤ comparisonError n ∨
        ∃ mixture : PMF (M.AssessmentDeviation who),
          expect comparison.alternative (utility · who) -
              expect comparison.prescribed (utility · who) ≤
            expect mixture (fun deviation =>
              let sourceComparison := M.assessmentComparisonWith (M.truncatedRunner
                  sourceFuel) sourceObserve
                (sourceSequence n) who deviation
              expect sourceComparison.alternative (utility · who) -
                expect sourceComparison.prescribed (utility · who)) + comparisonError n)
    (distributionError : ℕ → ℝ) (distributionErrorVanishes : Tendsto distributionError atTop
      (nhds 0))
    (initialized : ∀ n outcome,
      |(((N.runBehavioral (targetSequence n).strategy targetFuel).map targetObserve)
          outcome).toReal -
        (((M.runBehavioral (sourceSequence n).strategy sourceFuel).map sourceObserve)
          outcome).toReal| ≤ distributionError n)
    (target : N.BehavioralAssessment) (index : ℕ → ℕ) (increasing : StrictMono index)
    (targetConverges : BehavioralAssessmentConvergesPointwise
      (fun n => targetSequence (index n)) target)
    (consistent : target.IsSequentiallyConsistent targetRecall.decisionInformationAntichain) :
    target.IsSequentialEquilibriumFor targetRecall.decisionInformationAntichain
        (fun who site => target.truncatedContinuationContext site
          (fun history => utility (targetObserve history) who) targetFuel) ∧
      (N.runBehavioral target.strategy targetFuel).map targetObserve =
        (M.runBehavioral source.strategy sourceFuel).map sourceObserve :=
  sequentialEquilibrium_of_copied_comparisons_limit_of_distributionError sourceObserve targetObserve
    sourceFuel targetFuel targetBounded targetRecall utility source sourceSequence
    sourceConverges sourceRational targetSequence (fun _ _ => True) comparisonError
    errorVanishes (fun n who site _ law => localComparisons n who site law) distributionError
    distributionErrorVanishes initialized target index increasing targetConverges consistent
    (fun _ _ free => absurd trivial free)

/-- Local target gains bounded by original-source gain mixtures, up to one
uniformly vanishing error, construct a single consistent target sequential
equilibrium. Mixtures may depend on the perturbation, site, and pure local choice;
the source and target games and utilities remain fixed. An error-bound-only
branch covers harmless implementation choices with no source decision site.
The perturbed target laws need only approach the perturbed source laws, by a
uniformly vanishing error in every observed outcome's probability.

The bounded target horizon covers completion. The source conclusion is its law
at the stated source fuel; choosing an adequate source horizon makes this a
terminal-law theorem. -/
theorem exists_sequentialEquilibrium_limit_of_local_comparisons_of_distributionError
    {Outcome : Type*} (sourceObserve : E.History → Outcome) (targetObserve : T.History → Outcome)
    (sourceFuel targetFuel : Nat)
    (targetBounded : T.BoundedHorizon targetFuel) (targetRecall : N.DecisionRecall)
    (utility : Outcome → Player → ℝ)
    (source : M.BehavioralAssessment) (sourceSequence : ℕ → M.BehavioralAssessment)
    (sourceConverges : BehavioralAssessmentConvergesPointwise sourceSequence source)
    (sourceRational : source.IsSequentiallyRationalFor fun who site =>
        source.truncatedContinuationContext site (fun history => utility (sourceObserve history)
            who) sourceFuel)
    (targetSequence : ℕ → N.BehavioralAssessment)
    (targetMixed : ∀ n, (targetSequence n).IsFullyMixed)
    (targetBayes : ∀ n, BehavioralAssessment.IsBayesConsistent N (targetSequence n)
      targetRecall.decisionInformationAntichain)
    (comparisonError : ℕ → ℝ)
    (errorVanishes : Tendsto comparisonError atTop (nhds 0))
    (localComparisons : ∀ n who (site : N.InformationSite who)
      (choice : N.Choice who site.1),
      let comparison := N.assessmentComparisonWith (N.truncatedRunner
          targetFuel) targetObserve (targetSequence n)
        who (site, ((targetSequence n).strategy who).withLaw site.1 (PMF.pure choice))
      expect comparison.alternative (utility · who) -
          expect comparison.prescribed (utility · who) ≤ comparisonError n ∨
        ∃ mixture : PMF (M.AssessmentDeviation who),
          expect comparison.alternative (utility · who) -
              expect comparison.prescribed (utility · who) ≤
            expect mixture (fun deviation =>
              let sourceComparison := M.assessmentComparisonWith (M.truncatedRunner
                  sourceFuel) sourceObserve
                (sourceSequence n) who deviation
              expect sourceComparison.alternative (utility · who) -
                expect sourceComparison.prescribed (utility · who)) + comparisonError n)
    (distributionError : ℕ → ℝ) (distributionErrorVanishes : Tendsto distributionError atTop
      (nhds 0))
    (initialized : ∀ n outcome,
      |(((N.runBehavioral (targetSequence n).strategy targetFuel).map targetObserve)
          outcome).toReal -
        (((M.runBehavioral (sourceSequence n).strategy sourceFuel).map sourceObserve)
          outcome).toReal| ≤ distributionError n) :
    ∃ target : N.BehavioralAssessment,
      target.IsSequentialEquilibriumFor targetRecall.decisionInformationAntichain
        (fun who site => target.truncatedContinuationContext site
          (fun history => utility (targetObserve history) who) targetFuel) ∧
      (N.runBehavioral target.strategy targetFuel).map targetObserve =
        (M.runBehavioral source.strategy sourceFuel).map sourceObserve ∧
      ∃ index : ℕ → ℕ, StrictMono index ∧
        BehavioralAssessmentConvergesPointwise (fun n => targetSequence (index n)) target := by
  classical
  obtain ⟨target, index, increasing, targetConverges, consistent⟩ :=
    BehavioralAssessment.exists_sequentiallyConsistent_subsequence
      targetRecall.decisionInformationAntichain
      targetSequence targetMixed targetBayes
      (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  have result := sequentialEquilibrium_of_local_comparisons_limit_of_distributionError sourceObserve
    targetObserve sourceFuel targetFuel targetBounded targetRecall utility source sourceSequence
    sourceConverges sourceRational targetSequence
    comparisonError errorVanishes localComparisons distributionError distributionErrorVanishes
      initialized target
    index increasing targetConverges consistent
  exact ⟨target, result.1, result.2, index, increasing, targetConverges⟩

/-- The exact-law case of
`exists_sequentialEquilibrium_limit_of_local_comparisons_of_distributionError`:
the perturbed target laws equal the perturbed source laws. -/
theorem exists_sequentialEquilibrium_limit_of_local_comparisons
    {Outcome : Type*} (sourceObserve : E.History → Outcome) (targetObserve : T.History → Outcome)
    (sourceFuel targetFuel : Nat)
    (targetBounded : T.BoundedHorizon targetFuel) (targetRecall : N.DecisionRecall)
    (utility : Outcome → Player → ℝ)
    (source : M.BehavioralAssessment) (sourceSequence : ℕ → M.BehavioralAssessment)
    (sourceConverges : BehavioralAssessmentConvergesPointwise sourceSequence source)
    (sourceRational : source.IsSequentiallyRationalFor fun who site =>
        source.truncatedContinuationContext site (fun history => utility (sourceObserve history)
            who) sourceFuel)
    (targetSequence : ℕ → N.BehavioralAssessment)
    (targetMixed : ∀ n, (targetSequence n).IsFullyMixed)
    (targetBayes : ∀ n, BehavioralAssessment.IsBayesConsistent N (targetSequence n)
      targetRecall.decisionInformationAntichain)
    (comparisonError : ℕ → ℝ)
    (errorVanishes : Tendsto comparisonError atTop (nhds 0))
    (localComparisons : ∀ n who (site : N.InformationSite who)
      (choice : N.Choice who site.1),
      let comparison := N.assessmentComparisonWith (N.truncatedRunner
          targetFuel) targetObserve (targetSequence n)
        who (site, ((targetSequence n).strategy who).withLaw site.1 (PMF.pure choice))
      expect comparison.alternative (utility · who) -
          expect comparison.prescribed (utility · who) ≤ comparisonError n ∨
        ∃ mixture : PMF (M.AssessmentDeviation who),
          expect comparison.alternative (utility · who) -
              expect comparison.prescribed (utility · who) ≤
            expect mixture (fun deviation =>
              let sourceComparison := M.assessmentComparisonWith (M.truncatedRunner
                  sourceFuel) sourceObserve
                (sourceSequence n) who deviation
              expect sourceComparison.alternative (utility · who) -
                expect sourceComparison.prescribed (utility · who)) + comparisonError n)
    (initialized : ∀ n,
      (N.runBehavioral (targetSequence n).strategy targetFuel).map targetObserve =
        (M.runBehavioral (sourceSequence n).strategy sourceFuel).map sourceObserve) :
    ∃ target : N.BehavioralAssessment,
      target.IsSequentialEquilibriumFor targetRecall.decisionInformationAntichain
        (fun who site => target.truncatedContinuationContext site
          (fun history => utility (targetObserve history) who) targetFuel) ∧
      (N.runBehavioral target.strategy targetFuel).map targetObserve =
        (M.runBehavioral source.strategy sourceFuel).map sourceObserve ∧
      ∃ index : ℕ → ℕ, StrictMono index ∧
        BehavioralAssessmentConvergesPointwise (fun n => targetSequence (index n)) target :=
  exists_sequentialEquilibrium_limit_of_local_comparisons_of_distributionError sourceObserve
    targetObserve sourceFuel targetFuel targetBounded targetRecall utility source sourceSequence
    sourceConverges sourceRational targetSequence targetMixed targetBayes comparisonError
    errorVanishes localComparisons (fun _ => 0) tendsto_const_nhds
    (fun n outcome => by rw [initialized n, sub_self, abs_zero])

end GameTheory.Protocol.InformationModel
