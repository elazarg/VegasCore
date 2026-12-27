module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.InformationLocalization
public import Vegas.Examples.OddsEvens.FairProfile
public import Vegas.Game.Program.IntendedPreservation

@[expose] public section

/-! # Root indifference in the two-binding source -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

def terminalUtility (who : Player) (final : setup.intendedProtocol.History) : ℝ :=
  (setup.protocolReadout final.state).elim 0
    (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who)

/-- A fully supported profile in the two-binding source reaches every decision site.
Root indifference supplies sequential rationality under its Bayesian beliefs. -/
theorem bayesAssessment_equilibrium_of_rootValue
    (profile : Profile setup.intendedModel.behavioralSignature)
    (full : ∀ who (site : setup.intendedModel.InformationSite who)
      (choice : setup.intendedModel.Choice who site.1),
      choice ∈ (profile who site.1).support)
    (reward : Player → setup.intendedProtocol.History → ℝ) (mean : Player → ℝ)
    (rootValue : ∀ who (deviation : setup.intendedModel.BehavioralPolicy who),
      expect (setup.intendedModel.runBehavioral
        (Profile.update (sig := setup.intendedModel.behavioralSignature)
          profile who deviation)
        (instructionCount setup.program + 1))
        (reward who) = mean who) :
    (setup.intendedModel.bayesAssessment profile full
      setup.intended_decision_antichain).IsSequentialEquilibrium
        setup.intended_decision_antichain setup.intended_bounded.wellFoundedHistories reward := by
  classical
  let : Fintype setup.intendedProtocol.History := Fintype.ofFinite _
  let certificate := setup.intended_bounded.wellFoundedHistories
  let assessment := setup.intendedModel.bayesAssessment profile full
    setup.intended_decision_antichain
  have terminalValue (who : Player) (deviation : setup.intendedModel.BehavioralPolicy who) :
      expect (setup.intendedModel.runBehavioralTerminalFrom certificate
        (Profile.update (sig := setup.intendedModel.behavioralSignature) profile who deviation)
        setup.intendedProtocol.initHistory)
        (reward who) = mean who := by
    rw [setup.intendedModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
      certificate setup.intended_bounded]
    exact rootValue who deviation
  have baseline (who : Player) :
      expect (setup.intendedModel.runBehavioralTerminalFrom certificate profile
        setup.intendedProtocol.initHistory) (reward who) = mean who := by
    simpa only [Profile.update_eq_self] using terminalValue who (profile who)
  have rootComparison (who : Player) (deviation : setup.intendedModel.BehavioralPolicy who) :
      (setup.intendedModel.behavioralRootComparison certificate id assessment.strategy
        who deviation).Holds (reward who) := by
    apply (IncentiveComparison.holds_iff _ _).mpr
    simp only [behavioralRootComparison, PMF.map_id]
    change expect (setup.intendedModel.runBehavioralTerminalFrom certificate
      (Profile.update (sig := setup.intendedModel.behavioralSignature) profile who deviation)
      setup.intendedProtocol.initHistory) (reward who) ≤
      expect (setup.intendedModel.runBehavioralTerminalFrom certificate profile
        setup.intendedProtocol.initHistory) (reward who)
    rw [terminalValue, baseline]
  have bayes := setup.intendedModel.bayesAssessment_isBayesConsistent profile full
    setup.intended_decision_antichain
  have positive (who : Player) (site : setup.intendedModel.InformationSite who) :
      0 < setup.intendedModel.informationMass assessment.strategy who site :=
    setup.intendedModel.informationMass_pos_of_fullSupport profile full who site
  have comparisons := setup.intendedModel.implies_assessment_of_decisionRecall certificate id
    assessment (setup.offeredModel_decisionRecall false) bayes positive
    (fun final who => reward who final) rootComparison
  refine ⟨?_, BehavioralAssessment.IsSequentiallyConsistent.of_fullyMixed_bayes
    setup.intended_decision_antichain full bayes⟩
  exact (setup.intendedModel.isSequentiallyRational_iff_holds certificate id assessment
    (fun final who => reward who final)).mpr comparisons

end Vegas.Examples.OddsEvens
