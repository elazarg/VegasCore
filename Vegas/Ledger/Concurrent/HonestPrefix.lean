module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.HonestHistory
public import Vegas.Ledger.Event.Boundary
public import Vegas.Ledger.Event.Untouched

@[expose] public section

/-! # Honest histories at a completed prefix

A phase of concurrent events starts where the events before it are complete and nobody has yet seen
one of the later events ready. `Vegas.HonestPrefix` is such a state after a history in which a given
set of players followed the rules.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- The `honest` players have followed the rules, exactly the events before `rank` are complete,
and no player has seen a later event ready. -/
structure HonestPrefix (inputs : PMF graph.Inputs) (horizon : Nat) (builder : (app).Builder)
    (bound : graph.EventId → Nat) (honest : Player → Prop) (rank : Nat)
    (execution : (app).Execution) : Prop
    extends HonestHistory inputs horizon builder bound honest execution where
  ordered : execution.application.config.cut.IsPrefix rank
  untouched : ∀ event : graph.EventId, rank ≤ event.val → Untouched event execution

theorem Ledger.PrefixBoundary.honest {horizon turns rank : Nat} {builder : (app).Builder}
    {bound : graph.EventId → Nat} {honest : Player → Prop} {players : Player → (app).Policy}
    {reference : graph.BehavioralProfile} {execution : (app).Execution}
    (boundary : PrefixBoundary (inputs.map State.initial) builder players rank execution)
    (serial : graph.ActorSerial)
    (follows : ∀ owner, honest owner →
      players owner = turnPolicy timeouts leaks bound turns firstTurnTiming reference owner)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    HonestPrefix inputs horizon builder bound honest rank execution where
  toHonestHistory := .of_roundsFrom serial follows boundary.supported bounded
  ordered := boundary.ordered
  untouched := boundary.untouched

end Vegas
