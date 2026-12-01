module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceFailureReadout
public import Vegas.Game.IntendedOpeningContinuation
public import Vegas.Game.OnePacket.Choice.IntendedProjection
public import Vegas.Game.OnePacket.Beliefs.DistributionApproximation
public import Vegas.Game.OnePacket.Beliefs.HonestForced

@[expose] public section

/-! # Honest continuation laws exclude latent source failures -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- An honest source continuation law rules out latent debt at every reached
native history, without a global native completion assumption. -/
theorem honest_reached_intended_of_readout_distribution
    (bounds : MessageBounds setup.informationGraph) (wellFormed : setup.WellFormed)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    (assessment : setup.intendedModel.BehavioralAssessment)
    (certificate : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).WellFoundedHistories)
    (start : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).History)
    (point : ProtocolState setup.program)
    (static : ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context) point)
    (intended : ProtocolState.Intended setup.program point)
    (law : (InformationModel.runBehavioralTerminalFrom
      (onePacketModel (timeouts := timeouts) setup leaks bounds (initialDistribution setup) horizon
        scheduler) certificate
        (honestProfile (timeouts := timeouts) setup leaks bounds (initialDistribution setup) horizon
          scheduler assessment)
        start).map (fun final => sourceReadout setup timeouts leaks final.state) =
          (setup.continuationDistribution (setup.intendedOpeningProfile assessment.strategy)
            (some point)).map some)
    (fuel : Nat)
    (history : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).History)
    (reached : history ∈ ((onePacketModel (timeouts := timeouts) setup leaks bounds
      (initialDistribution
      setup) horizon
      scheduler).runBehavioralFrom
        (honestProfile (timeouts := timeouts) setup leaks bounds (initialDistribution setup) horizon
          scheduler assessment)
        fuel start).support)
    (control : (application setup timeouts leaks).Control) (current : history.state = some
      control) :
    ∃ decoded, decodedPoint setup control.execution.application.config = some decoded ∧
      ProtocolState.Intended setup.program decoded := by
  let menu := bounds.onePacketMenu timeouts leaks
  let model := onePacketModel (timeouts := timeouts) setup leaks bounds (initialDistribution setup)
    horizon scheduler
  let honest := honestProfile (timeouts := timeouts) setup leaks bounds (initialDistribution setup)
    horizon scheduler assessment
  let opening := setup.intendedOpeningProfile assessment.strategy
  obtain ⟨rank, ⟨residual⟩, holds⟩ := decodedState_intended_or_owes (timeouts := timeouts)
    wellFormed opening menu
    horizon scheduler history.trace control current
  have noDebt : ∀ player, ¬ ProtocolState.OwesFailure player setup.program
      (residual.lift (ProtocolState.entry residual.program residual.source)) := by
    intro player debt
    have owing : DecodedState setup timeouts leaks opening (ProtocolState.OwesFailure player
      setup.program)
        history.state := by
      rw [current]
      refine ⟨rank, ⟨residual⟩, fun decodedPoint decoded => ?_⟩
      rw [residual.decode, Option.some.injEq] at decoded
      exact decoded ▸ debt
    obtain ⟨final, supported⟩ :=
      (model.runBehavioralTerminalFrom certificate honest history).support_nonempty
    have inLaw : final ∈ (model.runBehavioralTerminalFrom certificate honest start).support := by
      rw [model.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom certificate honest fuel start]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨history, reached, supported⟩
    have readInLaw : sourceReadout setup timeouts leaks final.state ∈
        ((setup.continuationDistribution opening (some point)).map some).support := by
      rw [← law]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, inLaw, rfl⟩
    obtain ⟨terminal, sourceMem, read⟩ := (PMF.mem_support_map_iff _ _ _).mp readInLaw
    have reachedOwing := model.runBehavioralTerminalFrom_support_closed certificate honest
      (DecodedState setup timeouts leaks opening (ProtocolState.OwesFailure player setup.program))
      (fun before joint _ after holds member =>
        decodedHolds_transition (timeouts := timeouts) (owesFailure_stepClosed player)
          (initialDistribution setup) horizon
          scheduler before after joint holds member)
      history owing final supported
    have failed := decoded_owesFailure_failedReveals_of_readout player final.state reachedOwing
      terminal read.symm
    have zero := setup.intendedOpening_continuation_failedReveals assessment.strategy _ point
      le_rfl static intended terminal sourceMem player
    omega
  refine ⟨_, (decodedPoint_eq_of_isPrefix residual.checkpoint.ordered).trans residual.decode, ?_⟩
  rcases holds _ residual.decode with preserved | ⟨player, debt⟩
  · exact preserved
  · exact (noDebt player debt).elim

end Vegas
