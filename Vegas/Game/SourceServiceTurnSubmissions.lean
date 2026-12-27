module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ForeignBindingTraffic
public import Vegas.Pending.CanonicalTransmission
public import Vegas.Game.RevealService
public import Vegas.Pending.ExecutionFacts
public import Vegas.Game.SourceServiceCompletion
public import Vegas.Pending.ReactiveAcceptedOutput
public import Vegas.Pending.TurnSubmissionDiscipline

@[expose] public section

/-! # Fresh submissions only at the author's own turn

The prescribed clients submit fresh packets only for the event at which it is their player's turn
(`Vegas.SubmitsAtTurn`), trembles included. The property holds along the rounds of any players
with such a client, under every scheduler.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

theorem sourceServiceTurnPolicy_submitsAtTurn (bound : (serviceGraph setup deps).EventId → Nat)
    (turns : Nat) (timing : TurnTiming (serviceGraph setup deps) turns)
    (profile : BehavioralProfile setup.program) (who : Player) :
    SubmitsAtTurn _ leaks
        (serviceTurnPolicy setup deps duration leaks bound turns timing profile who)
      who :=
  turnPolicy_submitsAtTurn _ leaks bound turns timing _ who

end Vegas
