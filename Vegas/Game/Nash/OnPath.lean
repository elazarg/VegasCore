module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Deviation
public import Vegas.Game.Client.Specification
public import Vegas.Game.Nash.DisqualificationUtility
public import Vegas.Game.Nash.PromptClient

@[expose] public section

/-! # The compiled client and the equilibrium have the same runs

The Nash theorems are about the compiled client. A sequential equilibrium of the ledger game
consists of other clients of the same strategy. They differ only in what they do after a missed
chance and at inputs without rules, and nobody gets there if everyone runs a client
(`GameTheory.Protocol.InformationModel.Delivery.Laws.runBehavioral_client`). So the histories have
the same distribution.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "menu" => bounds.onePacketMenu deadlines leaks
local notation "protocol" => ReactiveApplication.ResponseMenu.protocol (menu) initial horizon
  builder
local notation "model" => onePacketModel setup deadlines leaks bounds (initialDistribution setup)
  horizon builder

variable {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {disqualifiedPayoff : Player → ℝ}
  (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
    disqualifiedPayoff)

/-- The compiled client and an assessment that keeps the program have the same distribution of
one-packet histories at every length. -/
theorem OnePacketAssessmentFidelity.firstTurn_run
    {abstract : setup.abstractModel.BehavioralAssessment}
    {onLedger : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup deadlines leaks bounds horizon builder
      abstract onLedger) (turns fuel : Nat) :
    (model).runBehavioral (firstTurnOnePacketProfile (setup := setup) (deadlines := deadlines)
      (leaks := leaks) (bounds := bounds) (horizon := horizon) (builder := builder)
      spec.bound turns abstract.strategy) fuel = (model).runBehavioral onLedger.strategy fuel := by
  have := spec.finiteNature
  have laws := delivery_laws (O := .whole spec.wellFormed) spec.outputValues spec.capacity
    spec.reaction spec.inclusion spec.completes spec.meets
  obtain ⟨late, unplanned, client⟩ := fidelity.strategy
  have compiled := restrict_compiledClient_eq_client spec.outputValues spec.capacity
    spec.reaction spec.meets (AdmissionRules.values setup.program)
    (setup.abstractSourceProfile_extends (AdmissionRules.values setup.program)
      abstract.strategy) turns laws
  exact (congrArg ((model).runBehavioral · fuel) compiled).trans
    ((laws.runBehavioral_client _ late _ unplanned fuel).trans
      (congrArg ((model).runBehavioral · fuel) client).symm)

/-- On the bounded raw ledger, normalizing packet aliases gives precisely the complete history
law of the embedded first-turn clients at settlement. -/
theorem ClientAssessmentRefinement.normalized_run_firstTurn
    {abstract : setup.abstractModel.BehavioralAssessment}
    {rawAssessment : ((bounds.rawMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup deadlines leaks bounds horizon builder
      abstract rawAssessment) (turns : Nat) :
    let raw := bounds.rawMenu deadlines leaks
    ((raw.run initial horizon builder rawAssessment.strategy).map
      ((reactiveNormalization deadlines leaks).history raw (bounds.rawMenu_recall deadlines leaks)
        initial horizon builder)) =
      ((menu).run initial horizon builder (firstTurnOnePacketProfile (bounds := bounds)
        spec.bound turns abstract.strategy)).map
          (bounds.onePacketRestriction deadlines leaks initial horizon builder).history := by
  intro raw
  have continuation := refinement.continuation (protocol).initHistory
    (raw.protocol initial horizon builder).initHistory rfl
  exact continuation.trans (congrArg (PMF.map _) (refinement.fidelity.firstTurn_run spec turns
    (2 * horizon + 1)).symm)

end Vegas
