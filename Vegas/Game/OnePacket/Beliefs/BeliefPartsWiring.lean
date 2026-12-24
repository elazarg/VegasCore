module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.BeliefWiring

@[expose] public section

/-! # The certificate's side of the own inputs

The own part of the forced-belief inputs takes the certificate's operational
steps of the assembled profiles (`Vegas.OnePacketOwnInputs.ofCertificate`). The
intended own completions and the common fibers remain inputs.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction
  EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]
  [Finite setup.intendedProtocol.History]

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

variable [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]

open Classical in
/-- **The own inputs from the certificate.** For a well-formed setup, along
profiles assembled from the certificate's components at the tremble scale over
the combined floor of the source sequence to a depth, the operational steps are
the certificate's. The intended own completions and the common fibers remain
inputs. -/
def OnePacketOwnInputs.ofCertificate (wellFormed : setup.WellFormed)
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    {scale : ℕ → ℝ} {scale_pos : ∀ n, 0 < scale n} {scale_le_one : ∀ n, scale n ≤ 1}
    (depth : ℕ)
    (scaleEq : ∀ n, scale n = trembleScale
      (combinedFloor setup timeouts leaks bounds horizon scheduler (sequence n)) depth n)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {slots : Nat}
    {weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p)}
    {targetSequence : ℕ → (onePacketN).BehavioralAssessment}
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos
      scale_le_one weights targetSequence)
    {who : Player} {site : (onePacketN).InformationSite who}
    {sourceSite : setup.intendedModel.InformationSite who}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (decision : site.1 = some (past, view))
    (projected : sourceSite.1 = projectView setup timeouts leaks who site.1)
    (ownIntended : ∀ n (history : (onePacketN).InformationHistory who site.1),
      RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who history.1.trace →
      OwnCompletionsIntended (timeouts := timeouts) (bounds := bounds) (horizon := horizon)
        (scheduler := scheduler) who
        history.1.trace)
    (fiberMass : ℕ → ℝ)
    (fiber : ∀ n point, ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler
        (sequence n) who history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
          projected
          history = point,
      operationalWeight setup timeouts leaks who
        (roundOrResponseMass (timeouts := timeouts) (scheduler := scheduler)
          (stepResponse (timeouts := timeouts) bounds (keyWeights setup timeouts leaks bounds
            horizon
            scheduler (weights n))
            (scale n)))
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
          fiberMass n) :
    OnePacketOwnInputs setup timeouts leaks bounds horizon scheduler sequence targetSequence site
      sourceSite decision projected where
  steps := assembledOperationalSteps (timeouts := timeouts) wellFormed sequence
    scale scale_pos scale_le_one depth
    scaleEq covers capacity weights assembled who
  ownIntended := ownIntended
  fiberMass := fiberMass
  fiber := fiber

end Vegas
