module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveService

@[expose] public section

/-! # Watcher observation rounds and packets outside the current public event

A watcher's service round activates it and then idles the round's network
slot: the service includes nothing on the watcher's behalf
(`Vegas.EventGraphRuntime.idleNetwork`).

A barrier-ordered graph has at most one ready public event, so while it stays
ready the handler rejects every differently addressed packet.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- A network slot in which nothing is included. -/
def idleNetwork (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :
    (NetworkPolicy timeouts) leaks := fun _ _ => PMF.pure .wait

end Vegas.EventGraphRuntime
