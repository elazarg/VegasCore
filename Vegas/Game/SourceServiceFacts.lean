module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealService
public import Vegas.Pending.RecordedCall
public import Vegas.Pending.ExecutionFacts
public import Vegas.EventGraph.SolitaryEvent
public import Vegas.Pending.ReactiveSignedCommitments
public import Vegas.Pending.ReactiveEventStability
public import Vegas.Pending.ReactiveAssociationEvidence
public import Vegas.Pending.ReactivePacketEvidence
public import Vegas.Pending.ReactiveStateInvariant
public import Vegas.Pending.ReactiveSubmissionRecall
public import Vegas.Pending.EventCommandFrame
public import Interaction.ReactiveProvenance
public import Interaction.ReactiveMessageIdentity
public import Interaction.ReactiveAllocation
public import Interaction.ReactiveReceipts

@[expose] public section

/-! # Raw initialized service-history facts

Readiness, fixed binding meanings, authentic evidence, recall and packet identities follow
from the native operations at every initialized history. They require no reserved schedule,
source policy, factorization or successful public guards.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-- The initial native law is the image of the existing typed setup inputs. -/
theorem serviceInitialDistribution_eq_inputs :
    serviceInitialDistribution setup deps =
      (setup.initialDistribution.map setup.eventInputs).map
        (EventGraphRuntime.State.initial (graph := serviceGraph setup deps)) := by
  rw [PMF.map_comp]
  rfl

/-- Every initialized raw history supplies these facts under arbitrary responses and scheduler. -/
theorem legalFacts (horizon : Nat)
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (control : (serviceApplication setup deps duration leaks).Control)
    (trace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace (some control)) :
    LegalFacts (serviceTimeouts setup deps duration) leaks control.execution := by
  rw [serviceInitialDistribution_eq_inputs setup] at trace
  exact EventGraphRuntime.legalFacts _ leaks _ horizon scheduler control trace

end Vegas
