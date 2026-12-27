module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Deviation
public import Vegas.Game.Client.Specification
public import Vegas.Game.Nash.FixedExit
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
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {builder : (application setup timeouts leaks).Builder}

local notation "initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "protocol" => ReactiveApplication.ResponseMenu.protocol (menu) initial horizon
  builder
local notation "model" => onePacketModel setup timeouts leaks bounds (initialDistribution setup)
  horizon builder

variable {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exitPayoff : Player → ℝ}
  (spec : ClientSpec setup timeouts leaks bounds horizon builder parameter utility exitPayoff)

/-- The compiled client and an assessment that keeps the program have the same distribution of
one-packet histories at every length. -/
theorem OnePacketAssessmentFidelity.firstTurn_run
    {intended : setup.intendedModel.BehavioralAssessment}
    {onLedger : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon builder
      intended onLedger) (turns fuel : Nat) :
    (model).runBehavioral (firstTurnOnePacketProfile (setup := setup) (timeouts := timeouts)
      (leaks := leaks) (bounds := bounds) (horizon := horizon) (builder := builder)
      spec.bound turns intended.strategy) fuel = (model).runBehavioral onLedger.strategy fuel := by
  have := spec.finiteNature
  have laws := delivery_laws (O := .whole spec.wellFormed) spec.outputValues spec.capacity
    spec.opportunity spec.inclusion spec.completes spec.meets
  obtain ⟨late, unplanned, client⟩ := fidelity.strategy
  have compiled := restrict_compiledClient_eq_client spec.outputValues spec.capacity
    spec.opportunity spec.meets (CommitmentInterface.values setup.program)
    (setup.intendedSourceProfile_extends (CommitmentInterface.values setup.program)
      intended.strategy) turns laws
  exact (congrArg ((model).runBehavioral · fuel) compiled).trans
    ((laws.runBehavioral_client _ late _ unplanned fuel).trans
      (congrArg ((model).runBehavioral · fuel) client).symm)

/-- On the bounded raw ledger, normalizing packet aliases gives precisely the complete history
law of the embedded first-turn clients at settlement. -/
theorem ClientAssessmentRefinement.normalized_run_firstTurn
    {intended : setup.intendedModel.BehavioralAssessment}
    {rawAssessment : ((bounds.rawMenu timeouts leaks).information initial horizon
      builder).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup timeouts leaks bounds horizon builder
      intended rawAssessment) (turns : Nat) :
    let raw := bounds.rawMenu timeouts leaks
    ((raw.run initial horizon builder rawAssessment.strategy).map
      ((reactiveNormalization timeouts leaks).history raw (bounds.rawMenu_recall timeouts leaks)
        initial horizon builder)) =
      ((menu).run initial horizon builder (firstTurnOnePacketProfile (bounds := bounds)
        spec.bound turns intended.strategy)).map
          (bounds.onePacketRestriction timeouts leaks initial horizon builder).history := by
  intro raw
  have continuation := refinement.continuation (protocol).initHistory
    (raw.protocol initial horizon builder).initHistory rfl
  exact continuation.trans (congrArg (PMF.map _) (refinement.fidelity.firstTurn_run spec turns
    (2 * horizon + 1)).symm)

end Vegas
