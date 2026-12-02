module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.ExpectationCommutation
public import Vegas.Examples.Coordination.Disclosure
public import Vegas.Examples.OddsEvens.RawEquilibrium
public import GameTheoryExtensions.Analysis.Protocol.BoundedSequentialIncentives

@[expose] public section

/-! # Conflicting venue preferences on the two-binding ledger

The two-Boolean source and periodic service are shared with Odds–Evens. Utilities on its
two successful publications are the coordination payouts. The uniform traffic certificate
uses the full interval of base payoffs, including exit.
-/

noncomputable section
namespace Vegas.Examples.CoordinationService

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime CoordinationDisclosure
  OddsEvens

def publicationCash (alice bob : PublicationResult Bool) (who : Bool) : ℝ :=
  match alice, bob with
  | .success a, .success b => CoordinationDisclosure.cash (⟨a, false⟩, b) who
  | .success _, .failure => if who then 0 else 20
  | .failure, .success _ => if who then 20 else 0
  | .failure, .failure => 0

def publicationUtility (cash : PublicationResult Bool → PublicationResult Bool → Player → ℝ)
    (outcome : Unit × PublicOutcome program) (who : Player) : ℝ :=
  cash (outcome.2.values.get (.there .here)) (outcome.2.values.get .here) who

def utility := publicationUtility publicationCash

theorem bounds_utility (outcome : Unit × PublicOutcome program) (who : Bool) :
    0 ≤ utility outcome who ∧ utility outcome who ≤ 20 := by
  unfold utility publicationUtility
  generalize outcome.2.values.get (.there .here) = alice
  generalize outcome.2.values.get .here = bob
  cases alice with
  | failure => cases bob <;> cases who <;> norm_num [publicationCash]
  | success a =>
    cases bob with
    | failure => cases who <;> norm_num [publicationCash]
    | success b => cases a <;> cases b <;> cases who <;> norm_num [publicationCash,
        CoordinationDisclosure.cash]

def venueLaw : Bool → PMF Bool
  | false => mix (5 / 6) (by norm_num) (by norm_num) (PMF.pure true) (PMF.pure false)
  | true => mixedReply

theorem venue_supported (who bit : Bool) : bit ∈ (venueLaw who).support := by
  cases bit with
  | false =>
    cases who <;> exact mem_support_mix_right _ (by norm_num) (by norm_num) (by norm_num) (by simp)
  | true =>
    cases who <;> exact mem_support_mix_left _ (by norm_num) (by norm_num) (by norm_num) (by simp)

theorem bitProfile_full (law : Player → PMF Bool) (positive : ∀ who bit, bit ∈ (law who).support)
    (who : Bool) (site : setup.intendedModel.InformationSite who)
    (choice : setup.intendedModel.Choice who site.1) :
    choice ∈ (bitProfile law who site.1).support := by
  obtain ⟨bit, rfl⟩ := intendedBitChoice_surjective who site.1 choice
  exact (PMF.mem_support_map_iff ..).2 ⟨bit, positive who bit, rfl⟩

theorem full : ∀ who (site : setup.intendedModel.InformationSite who)
    (choice : setup.intendedModel.Choice who site.1),
    choice ∈ (bitProfile venueLaw who site.1).support := bitProfile_full venueLaw venue_supported

def assessment := setup.intendedModel.bayesAssessment (bitProfile venueLaw) full
  setup.intended_decision_antichain

def publicationReward (cash : PublicationResult Bool → PublicationResult Bool → Player → ℝ)
    (h : setup.intendedProtocol.History) (who : Bool) : ℝ :=
  (setup.protocolReadout h.state).elim 0 (fun c =>
    publicationUtility cash (setup.parameterOutcome (fun _ => ()) c) who)

theorem ordinary_publication_value
    (cash : PublicationResult Bool → PublicationResult Bool → Player → ℝ)
    (bound : ℝ) (bounded : ∀ o i, |publicationUtility cash o i| ≤ bound)
    (p : Profile setup.intendedModel.behavioralSignature) (who : Bool) :
    expect (setup.intendedModel.runBehavioral p (instructionCount program + 1))
      (publicationReward cash · who) =
      expect (firstBitDistribution p) (fun a => expect (secondBitDistribution p)
        (fun b => cash (.success a) (.success b) who)) := by
  let u := fun (c : Config Player simpleExpr program.terminalCtx) =>
    publicationUtility cash (setup.parameterOutcome (fun _ => ()) c) who
  have law := congrArg (fun μ : PMF (Option (Config Player simpleExpr program.terminalCtx)) =>
    expect μ (fun c => c.elim 0 u)) (sourceDecoded_run p)
  simp only [expect_map] at law
  refine law.trans ?_
  change expect (setup.run (sourceDecoded p)) u = _
  rw [sourceDecoded_bitRun, expect_bind_tower _ _ _]
  · congr 1
    funext a
    rw [expect_map]
    rfl
  · apply payoffIntegrable_of_bounded _ _ (C := bound)
    intro c
    exact bounded _ _

private theorem indifferent (who : Bool) (replacement : setup.intendedModel.BehavioralPolicy who) :
    let p := Profile.update (sig := setup.intendedModel.behavioralSignature)
      (bitProfile venueLaw) who replacement
    expect (setup.intendedModel.runBehavioral p (instructionCount program + 1))
      (publicationReward publicationCash · who) =
      7 / 2 := by
  intro p
  rw [ordinary_publication_value publicationCash 20 (fun o i =>
    (abs_of_nonneg (bounds_utility o i).1).trans_le (bounds_utility o i).2)]
  simp only [publicationCash]
  cases who with
  | false =>
    have fixed : secondBitDistribution p = mixedReply := secondBitDistribution_bitProfile venueLaw
    rw [fixed]
    have inner (a : Bool) :
        expect mixedReply (fun b => CoordinationDisclosure.cash (⟨a, false⟩, b) false) = 7 / 2 := by
      rw [mixedReply, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
        (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
      cases a <;> norm_num [CoordinationDisclosure.cash]
    simp only [inner, expect_constant]
  | true =>
    have fixed : firstBitDistribution p = venueLaw false := firstBitDistribution_bitProfile venueLaw
    rw [fixed, expect_comm _ _ _ (payoffIntegrable_of_finite ..)]
    have inner (b : Bool) :
        expect (venueLaw false) (fun a => CoordinationDisclosure.cash (⟨a, false⟩, b) true) =
        7 / 2 := by
      rw [venueLaw, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
        (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
      cases b <;> norm_num [CoordinationDisclosure.cash]
    simp only [inner, expect_constant]

theorem intended_expected_payoff (who : Bool) :
    expect (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1))
      (fun h => (setup.protocolReadout h.state).elim 0 fun c =>
        utility (setup.parameterOutcome (fun _ => ()) c) who) = 7 / 2 := by
  have mean := indifferent who (bitProfile venueLaw who)
  simpa only [assessment, bayesAssessment_strategy, Profile.update_eq_self, publicationReward,
    utility] using mean

/-- Full-support independent mixtures giving every unilateral policy the same
payoff determine a sequential source assessment for the publication game. -/
theorem source_sequential_of_indifferent
    (cash : PublicationResult Bool → PublicationResult Bool → Player → ℝ)
    (bound : ℝ) (nonneg : 0 ≤ bound) (bounded : ∀ o i, |publicationUtility cash o i| ≤ bound)
    (law : Player → PMF Bool) (positive : ∀ who bit, bit ∈ (law who).support)
    (mean : Player → ℝ) (indiff : ∀ who (alt : setup.intendedModel.BehavioralPolicy who),
      expect (setup.intendedModel.runBehavioral (Profile.update
        (sig := setup.intendedModel.behavioralSignature) (bitProfile law) who alt)
        (instructionCount program + 1))
      (publicationReward cash · who) = mean who) :
    setup.IntendedSequentialEquilibrium (fun _ => ()) (publicationUtility cash)
      (setup.intendedModel.bayesAssessment (bitProfile law) (bitProfile_full law positive)
        setup.intended_decision_antichain) := by
  let full := bitProfile_full law positive
  let a := setup.intendedModel.bayesAssessment (bitProfile law) full
    setup.intended_decision_antichain
  apply setup.intendedModel.sequentialEquilibrium_of_bounded_nash a
    setup.intendedModel_decisionRecall setup.intended_bounded (publicationReward cash)
    (fun _ => bound)
  · intro h who
    unfold publicationReward
    cases setup.protocolReadout h.state with
    | none => exact (abs_zero.trans_le nonneg)
    | some c => exact bounded _ _
  · apply BehavioralAssessment.IsSequentiallyConsistent.of_fullyMixed_bayes
    · exact full
    · exact setup.intendedModel.bayesAssessment_isBayesConsistent _ full _
  · apply (isNash_iff_isεNash_zero _ _).2
    let form := setup.intendedModel.toBehavioralGameForm (instructionCount program + 1)
    let : Finite form.sig.Outcome := inferInstanceAs (Finite setup.intendedProtocol.History)
    apply (isεNash_iff_expect_le_of_finite (form := form) (publicationReward cash)).2
    intro who replacement
    have baseline := indiff who (bitProfile law who)
    simp only [Profile.update_eq_self] at baseline
    rw [add_zero]
    exact (indiff who replacement).le.trans baseline.ge
  · intro who deviation zero
    exact ((setup.intendedModel.informationMass_pos_of_fullSupport _ full who deviation.1).ne'
      zero).elim

/-- Both venue mixtures are fully supported and every unilateral intended policy earns 7/2. -/
theorem source_sequential :
    setup.IntendedSequentialEquilibrium (fun _ => ()) utility assessment :=
  source_sequential_of_indifferent publicationCash 20 (by norm_num)
    (fun o i => (abs_of_nonneg (bounds_utility o i).1).trans_le (bounds_utility o i).2)
    venueLaw venue_supported (fun _ => 7/2) indifferent

local notation "rt" => OddsEvensService.timeouts
local notation "wire" => OddsEvensService.leaks
local notation "builder" => OddsEvensService.scheduler

/-- With quarter coverage and payoffs in [0,20], a deposit of 80 funds the actual raw service. -/
def specification : ClientSpec setup rt wire bounds OddsEvensService.horizon builder
    (fun _ => ()) utility (fun _ => 0) where
  __ := OddsEvensRaw.specification
  exitBelow := fun _ _ _ who => (bounds_utility _ who).1
  deposit := fun _ => 80
  deposit_nonnegative := fun _ => by norm_num
  funded compliant deviating who := by
    have h := ClientSpec.basePayoffGap_le_of_readoutBounds (setup := setup) (timeouts := rt)
      (parameter := fun _ => ()) (utility := utility) (excludedPayoff := fun _ => 0)
      (leaks := wire) (fun _ => 0) (fun _ => 20) (fun _ who => bounds_utility _ who)
      compliant.1.state deviating.1.state who
    change _ ≤ OddsEvensRaw.halfRate.val * OddsEvensRaw.halfRate.val * 80
    norm_num [OddsEvensRaw.halfRate] at h ⊢
    exact h

theorem funded_equilibrium : Nonempty (ClientCompilation specification assessment) :=
  intended_raw_sequentialEquilibrium_preserved specification assessment source_sequential

end Vegas.Examples.CoordinationService
