module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Menu.Canonical
public import Interaction.ReactiveRawRoundTrace
public import Vegas.Ledger.Client.OwnFreshCalls
public import Vegas.Ledger.Response.CanonicalTransmission
public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Game.Ledger.Completion
public import Vegas.Ledger.Execution.AcceptedOutput
public import Vegas.Ledger.Client.TurnSubmission

@[expose] public section

/-! # Counted slots and timely submissions of compiled source clients -/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-! ## Fresh submissions only at the author's own turn

The prescribed clients submit fresh packets only for the event at which it is their player's turn
(`Vegas.SubmitsAtTurn`), trembles included. The property holds along the rounds of any players
with such a client, under every scheduler.
-/

theorem sourceServiceTurnPolicy_submitsAtTurn (bound : (serviceGraph setup deps).EventId → Nat)
    (turns : Nat) (timing : TurnTiming (serviceGraph setup deps) turns)
    (profile : BehavioralProfile setup.program) (who : Player) :
    SubmitsAtTurn _ leaks
        (serviceTurnPolicy setup deps duration leaks bound turns timing profile who)
      who :=
  turnPolicy_submitsAtTurn _ leaks bound turns timing _ who

section CompiledClients

variable {setup leaks}

/-- A fresh transmission from a compiled source client is its timely, unrecorded own turn. -/
theorem sourceServiceTurnPolicy_submission {bound : (serviceGraph setup deps).EventId → Nat}
    {turns : Nat} {timing : TurnTiming (serviceGraph setup deps) turns}
      {profile : BehavioralProfile setup.program}
    {who : Player} {past : List (serviceApplication setup deps duration leaks).PlayerEntry}
    {view : (serviceApplication setup deps duration leaks).PlayerView}
    {response : (serviceApplication setup deps duration leaks).Action}
    (chosen : response ∈
        (serviceTurnPolicy setup deps duration leaks bound turns timing profile who past
        view).support) {material : (serviceApplication setup deps duration leaks).Submission}
    (submits : response.transmission = some material) : ∃ event action,
    view.application.publicView.ownTurn? who = some event ∧
    (eventRecorded (serviceTimeouts setup deps duration)) leaks past event = false ∧
    view.application.publicView.InclusionFitsDeadline (serviceTimeouts setup deps duration)
    bound event ∧
      response = (canonicalServiceDecision (serviceTimeouts setup deps duration)) leaks who past
        view
          event action := by
  exact turnPolicy_canonical_transmission (serviceTimeouts setup deps duration) leaks
    chosen submits

/-- Compiled source clients use the canonical decision at each unrecorded own turn. -/
theorem serviceTurnPolicy_submitsCanonically (bound : (serviceGraph setup deps).EventId → Nat)
    (turns : Nat) (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) :
    EventGraphRuntime.SubmitsCanonically (serviceTimeouts setup deps duration) leaks
      (serviceTurnPolicy setup deps duration leaks bound turns timing profile who)
      who :=
  turnPolicy_submitsCanonically (serviceTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who

end CompiledClients

section Initialized

variable {setup leaks}

end Initialized

variable {setup leaks}

end Vegas
