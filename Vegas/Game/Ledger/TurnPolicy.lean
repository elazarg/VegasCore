module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.Turn
public import Vegas.Game.Ledger.Basic
public import Vegas.Game.Ledger.Payoffs
public import Interaction.Policy.Mixture
public import Interaction.Trace.RoundReachability
public import Interaction.Policy.ScheduledOpening

@[expose] public section

/-! # The client of a program for every ledger policy

A turn of a player is an activation at which an event of this player is ready. A client counts its
turns for each event, and makes the decision of the strategy at one of them
(`Vegas.compiledClient`). At every other activation it is silent. The count is read from its own
recall, so the client needs neither a roster nor the cursor of the builder. A commitment uses the
slot that the audit expects. No packet is sent that could miss the deadline, given the inclusion
bound of its event.

`Vegas.Ledger.TurnTiming` says at which turn the client decides. The Nash theorems use the first
turn (`Vegas.Ledger.firstTurnTiming`). A later turn need not occur, so a client that defers can miss
its decision. The probability that it defers bounds the error (`Vegas.Ledger.TurnTiming.deferral`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))

/-- **The client of a strategy**: it decides at the turn that `timing` draws, and goes on with the
program whatever the others have done. -/
def compiledClient (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) : (ledgerApplication setup deps duration leaks).Policy :=
  turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who

end Configured

end Vegas
