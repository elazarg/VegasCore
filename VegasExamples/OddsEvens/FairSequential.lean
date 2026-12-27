module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.InformationLocalization
public import VegasExamples.OddsEvens.FairProfile
public import Vegas.Game.Program.AbstractPreservation

@[expose] public section

/-! # Root indifference in the two-binding source -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

def terminalUtility (who : Player) (final : setup.abstractProtocol.History) : ℝ :=
  (setup.protocolReadout final.state).elim 0
    (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who)

/-- A fully supported profile in the two-binding source reaches every decision site.
Root indifference supplies sequential rationality under its Bayesian beliefs. -/
theorem bayesAssessment_equilibrium_of_rootValue
    (profile : Profile setup.abstractModel.behavioralSignature)
    (full : ∀ who (site : setup.abstractModel.InformationSite who)
      (choice : setup.abstractModel.Choice who site.1),
      choice ∈ (profile who site.1).support)
    (reward : Player → setup.abstractProtocol.History → ℝ) (mean : Player → ℝ)
    (rootValue : ∀ who (deviation : setup.abstractModel.BehavioralPolicy who),
      expect (setup.abstractModel.runBehavioral
        (Profile.update (sig := setup.abstractModel.behavioralSignature)
          profile who deviation)
        (instructionCount setup.program + 1))
        (reward who) = mean who) :
    (setup.abstractModel.bayesAssessment profile full
      setup.abstract_decision_antichain).IsSequentialEquilibrium
        setup.abstract_decision_antichain setup.abstract_bounded.wellFoundedHistories reward := by
  classical
  let : Fintype setup.abstractProtocol.History := Fintype.ofFinite _
  let certificate := setup.abstract_bounded.wellFoundedHistories
  let assessment := setup.abstractModel.bayesAssessment profile full
    setup.abstract_decision_antichain
  have terminalValue (who : Player) (deviation : setup.abstractModel.BehavioralPolicy who) :
      expect (setup.abstractModel.runBehavioralTerminalFrom certificate
        (Profile.update (sig := setup.abstractModel.behavioralSignature) profile who deviation)
        setup.abstractProtocol.initHistory)
        (reward who) = mean who := by
    rw [setup.abstractModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
      certificate setup.abstract_bounded]
    exact rootValue who deviation
  have baseline (who : Player) :
      expect (setup.abstractModel.runBehavioralTerminalFrom certificate profile
        setup.abstractProtocol.initHistory) (reward who) = mean who := by
    simpa only [Profile.update_eq_self] using terminalValue who (profile who)
  have rootComparison (who : Player) (deviation : setup.abstractModel.BehavioralPolicy who) :
      (setup.abstractModel.behavioralRootComparison certificate id assessment.strategy
        who deviation).Holds (reward who) := by
    apply (IncentiveComparison.holds_iff _ _).mpr
    simp only [behavioralRootComparison, PMF.map_id]
    change expect (setup.abstractModel.runBehavioralTerminalFrom certificate
      (Profile.update (sig := setup.abstractModel.behavioralSignature) profile who deviation)
      setup.abstractProtocol.initHistory) (reward who) ≤
      expect (setup.abstractModel.runBehavioralTerminalFrom certificate profile
        setup.abstractProtocol.initHistory) (reward who)
    rw [terminalValue, baseline]
  have bayes := setup.abstractModel.bayesAssessment_isBayesConsistent profile full
    setup.abstract_decision_antichain
  have positive (who : Player) (site : setup.abstractModel.InformationSite who) :
      0 < setup.abstractModel.informationMass assessment.strategy who site :=
    setup.abstractModel.informationMass_pos_of_fullSupport profile full who site
  have comparisons := setup.abstractModel.implies_assessment_of_decisionRecall certificate id
    assessment (setup.offeredModel_decisionRecall false) bayes positive
    (fun final who => reward who final) rootComparison
  refine ⟨?_, BehavioralAssessment.IsSequentiallyConsistent.of_fullyMixed_bayes
    setup.abstract_decision_antichain full bayes⟩
  exact (setup.abstractModel.isSequentiallyRational_iff_holds certificate id assessment
    (fun final who => reward who final)).mpr comparisons

end Vegas.Examples.OddsEvens
