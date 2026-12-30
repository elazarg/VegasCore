module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateOpeningLedger.SourceContinuation
public import Vegas.Game.Nash.DisqualificationUtility
public import GameTheory.Math.Probability.ExpectationCommutation

@[expose] public section

/-! # The abstract sequential equilibria all induce the safe answer -/

noncomputable section
namespace Vegas.Examples.LateOpeningSource
open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability

private theorem parameter_final (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.parameterOutcome parameter (finalConfig bit label true answer true) =
      ((bit, label), publicOutcome program (finalConfig bit label true answer true)) := by
  apply Prod.ext _ rfl
  exact parameter_sourceInitial bit label

private def labelValueOfAnswer (reward : ℝ) (bit : Bool) (answer : Answer) :=
  expect (uniformLaw (Fin 3)) (fun label =>
    grossUtility reward ((bit, label),
      publicOutcome program (finalConfig bit label true answer true)) bob)

private theorem safe_value (reward : ℝ) (bit : Bool) : labelValueOfAnswer reward bit safe = 2 / 5 :=
  bob_uniform_success_value reward bit safe

private theorem ceiling (reward : ℝ) (bit : Bool) (answer : Answer) :
    labelValueOfAnswer reward bit answer ≤ 2 / 5 := by
  by_cases chosen : answer = safe
  · rw [chosen, safe_value]
  · exact (bob_safe_strictly_best reward bit answer chosen).le

private theorem root_value (reward : ℝ)
    (profile : Profile setup.abstractModel.behavioralSignature) :
    expect (setup.abstractModel.runBehavioral profile (instructionCount program + 1))
        (abstractPayoff reward bob) =
      expect bitDistribution (fun bit =>
        expect (bobAnswerDistribution profile bit) (labelValueOfAnswer reward bit)) := by
  let : Finite setup.abstractProtocol.History := setup.abstract_finite_history finiteBindingTypes
  have law := abstractTerminal_histories profile
  rw [setup.abstractModel.runBehavioralTerminalFrom_initHistory
    setup.abstract_bounded.wellFoundedHistories profile setup.abstract_bounded] at law
  change setup.abstractModel.runBehavioral profile (instructionCount program + 1) = _ at law
  rw [law, prior, expect_bind_of_finite]
  simp only [Function.comp_def, expect_bind_of_finite, expect_map]
  apply expect_congr_on_support
  intro bit _
  change expect (uniformLaw (Fin 3)) (fun label =>
    expect (bobAnswerDistribution profile bit) (fun answer =>
      abstractPayoff reward bob (finishedHistory bit label answer))) = _
  have result (label : Fin 3) (answer : Answer) :
      abstractPayoff reward bob (finishedHistory bit label answer) =
        grossUtility reward ((bit, label),
          publicOutcome program (finalConfig bit label true answer true)) bob := by
    simp only [abstractPayoff, finishedHistory_terminalConfig, Option.elim_some, parameter_final]
  simp only [result]
  exact expect_comm_of_support_finite _ _ (Set.toFinite _) (Set.toFinite _) _

private theorem safe_against (profile : Profile setup.abstractModel.behavioralSignature)
    (bit : Bool) :
    bobAnswerDistribution (Profile.update (sig := setup.abstractModel.behavioralSignature)
      profile bob (fun info => PMF.pure (abstractFallback bob info))) bit = PMF.pure safe := by
  simp only [bobAnswerDistribution, Profile.update_same, PMF.pure_map]
  change PMF.pure ((bobChoiceEquiv bit).symm (bobChoiceEquiv bit safe)) = _
  rw [Equiv.symm_apply_apply]

/-- Every abstract sequential equilibrium prescribes the safe answer at either observed bit. -/
theorem equilibrium_safe_answer (reward : ℝ) (assessment : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter (grossUtility reward) assessment)
    (bit : Bool) : bobAnswerDistribution assessment.strategy bit = PMF.pure safe := by
  let : Finite setup.abstractProtocol.History := setup.abstract_finite_history finiteBindingTypes
  have nash := equilibrium.isNash
  rw [isNash_iff_isεNash_zero] at nash
  have optimal := (isεNash_iff_expect_le_of_finite _).1 nash bob
    (fun info => PMF.pure (abstractFallback bob info))
  change expect (setup.abstractModel.runBehavioral
      (Profile.update (sig := setup.abstractModel.behavioralSignature) assessment.strategy bob
        (fun info => PMF.pure (abstractFallback bob info))) (instructionCount program + 1))
      (abstractPayoff reward bob) ≤ expect (setup.abstractModel.runBehavioral assessment.strategy
        (instructionCount program + 1)) (abstractPayoff reward bob) + 0 at optimal
  rw [root_value, root_value] at optimal
  simp only [safe_against, expect_pure, safe_value, expect_constant, add_zero] at optimal
  have ub (b : Bool) : expect (bobAnswerDistribution assessment.strategy b)
      (labelValueOfAnswer reward b) ≤ 2 / 5 :=
    expect_le_const _ _ (payoffIntegrable_of_finite ..) _ (fun a _ => ceiling reward b a)
  apply pmf_eq_pure_of_support_subset_singleton
  intro other supported
  by_contra nonsafe
  have strict := expect_lt_of_mem_support (payoffIntegrable_of_finite ..)
    (payoffIntegrable_constant _ (2 / 5)) (fun a _ => ceiling reward bit a)
    other supported (bob_safe_strictly_best reward bit other nonsafe)
  rw [expect_constant] at strict
  have occurs : bit ∈ bitDistribution.support := by
    cases bit
    · exact mem_support_mix_right _ (by norm_num) (by norm_num) (by norm_num) (by simp)
    · exact mem_support_mix_left _ (by norm_num) (by norm_num) (by norm_num) (by simp)
  have loss := expect_lt_of_mem_support (payoffIntegrable_of_finite ..)
    (payoffIntegrable_constant _ (2 / 5)) (fun b _ => ub b) bit occurs strict
  rw [expect_constant] at loss
  exact (not_lt_of_ge optimal) loss

/-- The abstract equilibrium's entire terminal configuration retains the initial draw. -/
theorem abstract_safe_terminalConfig (reward : ℝ)
    (assessment : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter (grossUtility reward) assessment) :
    (setup.abstractModel.runBehavioralTerminalFrom setup.abstract_bounded.wellFoundedHistories
      assessment.strategy setup.abstractProtocol.initHistory).map
        (fun h => setup.terminalConfig? h.state) =
      prior.map (fun draw => some (finalConfig draw.1 draw.2 true safe true)) := by
  rw [abstractTerminal_terminalConfig]
  simp only [equilibrium_safe_answer reward assessment equilibrium, PMF.pure_map]
  rfl

end Vegas.Examples.LateOpeningSource
