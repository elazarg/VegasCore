module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.RestrictionExtension
public import VegasExamples.OddsEvens.FairDistribution
public import Vegas.Game.Program.AbstractPreservation
public import Vegas.Game.Ledger.DisqualificationPayoff

@[expose] public section

/-! # The fair equilibrium in the game with disqualification allowing failed moves -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

def publicationOutcome (disqualifications : Disqualifications Player)
    (re ro : PublicationResult Bool) : PublicOutcome program :=
  ⟨Env.cons ro (Env.cons re (Env.empty _)), disqualifications⟩

theorem publicationOutcome_eta (outcome : PublicOutcome program) :
    outcome = publicationOutcome outcome.disqualifications
      (outcome.values.get (.there .here)) (outcome.values.get .here) := by
  suffices values : outcome.values =
      Env.cons (outcome.values.get .here)
        (Env.cons (outcome.values.get (.there .here)) (Env.empty _)) by
    cases outcome
    exact congrArg (fun vars => PublicOutcome.mk vars _) values
  funext name kind var
  cases var with
  | here => rfl
  | there var =>
      cases var with
      | here => rfl
      | there absent => cases absent

theorem failedReveals_publicationOutcome (disqualifications : Disqualifications Player)
    (re ro : PublicationResult Bool) (who : Player) :
    failedReveals program who (publicationOutcome disqualifications re ro) =
      if (if who then ro else re).isFailure then 1 else 0 := by
  cases who <;> cases re <;> cases ro <;> rfl

theorem cash_zero_of_failedReveals (result : Unit × PublicOutcome program) (who : Player)
    (failed : 1 ≤ failedReveals program who result.2) : sourceUtility result who = 0 := by
  rcases result with ⟨⟨⟩, outcome⟩
  rw [publicationOutcome_eta outcome] at failed ⊢
  generalize outcome.values.get (.there .here) = re at failed ⊢
  generalize outcome.values.get .here = ro at failed ⊢
  rw [failedReveals_publicationOutcome] at failed
  cases who <;> cases re <;> cases ro
  all_goals
    first
    | solve | norm_num [PublicationResult.isFailure] at failed
    | norm_num [sourceUtility, cash, publicationOutcome, Env.get, Env.cons, even, odd]

abbrev fullRules := AdmissionRules.full program
abbrev fullProtocol := setup.disqualificationProtocol fullRules
abbrev fullModel := setup.disqualificationModel fullRules
theorem fullBounded : fullProtocol.BoundedHorizon (instructionCount program + 1) :=
  setup.protocol_bounded fullRules

def fullPayoff (who : Player) (final : fullProtocol.History) : ℝ :=
  (setup.terminalConfig? final.state).elim 0
    (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who)

theorem terminalUtility_nonnegative (who : Player) (history : setup.abstractProtocol.History) :
    0 ≤ terminalUtility who history := by
  unfold terminalUtility
  cases setup.terminalConfig? history.state with
  | none => exact le_rfl
  | some value => exact (sourceUtility_bounds _ who).1

open Classical in
theorem full_extra_value_zero (profile : ∀ who, fullModel.BehavioralPolicy who)
    (who : Player) (site : setup.abstractModel.InformationSite who)
    (action : fullModel.Choice who ((setup.abstractRestriction fullRules).site who site).1)
    (extra : action ∉ Set.range ((setup.abstractRestriction fullRules).choice who site.1))
    (history : setup.abstractModel.InformationHistory who site.1) :
    expect (fullModel.runBehavioralTerminalFrom fullBounded.wellFoundedHistories
      (Profile.update (sig := fullModel.behavioralSignature) profile who
        ((profile who).commit ((setup.abstractRestriction fullRules).site who site).1 action))
      ((setup.abstractRestriction fullRules).history history.1)) (fullPayoff who) = 0 := by
  classical
  have deviation := setup.deviation_failedReveals_pos fullRules wellFormed
    fullBounded.wellFoundedHistories profile who site action extra history
  calc _ = expect _ (fun _ => 0) := by
         apply expect_congr_on_support
         intro final supported
         obtain ⟨terminal, read, failed⟩ := deviation final supported
         unfold fullPayoff
         rw [read]
         exact cash_zero_of_failedReveals _ _ failed
       _ = 0 := expect_zero _

/-- Both a missed commitment and a withheld reveal are legal in this source
game. The unchanged program settlement deters every added move, so the fair
abstract assessment extends without an additional penalty mechanism. -/
theorem fair_full_source_equilibrium_exists :
    ∃ target : fullModel.BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain fullRules)
        fullBounded.wellFoundedHistories fullPayoff ∧
      (setup.abstractRestriction fullRules).ExtendsProfile uniformProfile target.strategy ∧
      (fullModel.runBehavioralTerminalFrom fullBounded.wellFoundedHistories target.strategy
        fullProtocol.initHistory).map
        (fun final => (setup.terminalConfig? final.state, fun who => fullPayoff who final)) =
          uniformJointDistribution := by
  classical
  let restriction := setup.abstractRestriction fullRules
  let sourceCertificate := setup.abstract_bounded.wellFoundedHistories
  let targetCertificate := fullBounded.wellFoundedHistories
  have : Finite fullProtocol.History := setup.finite_history finiteBindingTypes fullRules
  have matching : ∀ who (history : setup.abstractProtocol.History),
      fullPayoff who (restriction.history history) = terminalUtility who history := by
    intro who history
    rfl
  let comparator : ∀ who (site : setup.abstractModel.InformationSite who),
      fullModel.Choice who (restriction.site who site).1 →
        PMF (setup.abstractModel.Choice who site.1) :=
    fun _ _ _ => PMF.pure (Classical.arbitrary _)
  obtain ⟨target, sequential, extends_, _, _, jointDistribution⟩ :=
    restriction.sequentialEquilibrium_extends_of_comparator
      setup.abstract_decision_antichain sourceCertificate targetCertificate
      (setup.uniformReference finiteBindingTypes fullRules)
      (setup.uniformReference_fullyMixed finiteBindingTypes fullRules)
      (setup.protocol_decisionRecall fullRules) terminalUtility fullPayoff matching comparator
      (by
        intro sourceProfile targetProfile _ who site action extra history
        rw [full_extra_value_zero targetProfile who site action extra history]
        exact expect_nonneg _ _ (fun reached _ => terminalUtility_nonnegative who reached))
      uniformAssessment uniformAssessment_equilibrium
  refine ⟨target, sequential, extends_, ?_⟩
  have reads := congrArg (PMF.map fun pair => (setup.terminalConfig? pair.1.state, pair.2))
    jointDistribution
  simp only [PMF.map_comp] at reads
  change (setup.abstractModel.runBehavioralTerminalFrom sourceCertificate
    uniformProfile setup.abstractProtocol.initHistory).map
      (fun final => (setup.terminalConfig? final.state, fun who => terminalUtility who final)) =
    (fullModel.runBehavioralTerminalFrom fullBounded.wellFoundedHistories target.strategy
      fullProtocol.initHistory).map
      (fun final => (setup.terminalConfig? final.state,
        fun who => fullPayoff who final)) at reads
  apply reads.symm.trans
  rw [setup.abstractModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
    sourceCertificate setup.abstract_bounded]
  have same : (fun final : setup.abstractProtocol.History =>
      (setup.terminalConfig? final.state, fun who => terminalUtility who final)) =
      programConfigAndPayoffs setup (fun _ => ()) sourceUtility (fun _ => 0) := by
    funext final
    apply Prod.ext
    · rfl
    · funext who
      change terminalUtility who final =
        disqualificationConfigUtility setup (fun _ => ()) sourceUtility (fun _ => 0)
          (setup.terminalConfig? final.state) who
      exact (setup.abstract_disqualificationConfigUtility wellFormed (fun _ => ()) sourceUtility
        (fun _ => 0) final who).symm
  rw [same]
  exact uniform_source_joint_distribution

end Vegas.Examples.OddsEvens
