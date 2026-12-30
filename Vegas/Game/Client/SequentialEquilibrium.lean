module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Implementation
public import Vegas.Game.OnePacket.Raw.Client
public import Vegas.Game.OnePacket.Raw.Fidelity

@[expose] public section

/-! # Sequential equilibria of a program on the audited raw ledger

Two steps compose. A sequential equilibrium of the program is played with one packet per event, and
the audit deters every other packet. So it is played on the raw ledger, with the same decisions and
beliefs and the same joint law of complete source configurations and settled payoffs, and nobody is
charged. Sequential rationality covers whole continuation policies in the supplied bounded raw menu.

* If players may omit actions, this holds for every equilibrium, also one in which players
  withhold (`Vegas.offered_raw_sequentialEquilibrium_preserved`). The private inputs are
  independent, and those of a player that has failed are irrelevant for the payoffs of the others.
* If everyone has to follow the rules, the initial law is arbitrary, and nobody is disqualified
  (`Vegas.abstract_raw_sequentialEquilibrium_preserved`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "Initial" => initialDistribution setup

variable {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

/-- **Sequential equilibria of a program in which players may omit actions are played on the raw
ledger**, by clients of the strategies and with the decisions and beliefs of the program. A player
that omits an action leaves with its disqualification utility. The joint law of source
configurations and settled payoffs is the same, and nobody is charged. -/
theorem offered_raw_sequentialEquilibrium_preserved
    (spec : LedgerSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility)
    {assessment : setup.omissionModel.BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (setup.offered_bounded true).wellFoundedHistories
      (programPayoff parameter utility disqualifiedPayoff)) :
    ∃ target : ((bounds.rawMenu deadlines leaks).information Initial horizon
        builder).BehavioralAssessment,
      (∃ filling : ClientFilling (.omissions independent spec.finiteBindingTypes spec.wellFormed)
        deadlines leaks bounds horizon builder, target.strategy = rawClient filling
        assessment.strategy) ∧
      AssessmentFidelity (.omissions independent spec.finiteBindingTypes spec.wellFormed) deadlines
        leaks bounds horizon builder (bounds.rawMenu deadlines leaks) assessment target ∧
      target.IsSequentialEquilibrium
        ((bounds.rawMenu deadlines leaks).decisionInformationAntichain Initial horizon builder)
        ((bounds.rawMenu deadlines leaks).bounded Initial horizon builder).wellFoundedHistories
        (fun who final => spec.game.payoff who final.state) ∧
      (∀ final ∈ ((bounds.rawMenu deadlines leaks).run Initial horizon builder
          target.strategy).support, ∀ who,
        TerminalAudit.charge (application setup deadlines leaks).stateTraffic
          (countAudit deadlines leaks spec.game.evidenceCollector.sample) final.state who = 0) ∧
      ((bounds.rawMenu deadlines leaks).run Initial horizon builder target.strategy).bind
          (fun final => spec.game.observation final.state) =
        (setup.omissionModel.runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
          (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  have both := (spec.preserves_omissions_to_onePacket independent irrelevant).trans
    spec.preserves_of_onePacket
  obtain ⟨target, ⟨_, ⟨client, fidelity⟩, extension, clean, -⟩, joint, sequential⟩ :=
    both assessment equilibrium
  rw [ClientGame.implementationProblem_law] at joint
  refine ⟨target, exists_rawClient_of_extends extension client, fidelity.raw extension,
    sequential, clean, ?_⟩
  rw [← setup.omissionModel.runBehavioralTerminalFrom_initHistory
    (setup.offered_bounded true).wellFoundedHistories _ (setup.offered_bounded true)]
  exact joint

/-- An abstract sequential equilibrium compiles to an actual ledger assessment
that is sequentially rational against every policy in the supplied bounded raw
menu and preserves the joint complete source configuration and settled payoff. -/
theorem abstract_raw_sequentialEquilibrium_preserved
    (spec : ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    Nonempty (ClientCompilation spec abstract) :=
  (spec.implements_iff_nonempty_compilation abstract).mp (spec.preserves abstract equilibrium)

end Vegas
