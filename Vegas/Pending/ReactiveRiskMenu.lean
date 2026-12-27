module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveCanonicalMenu
public import Vegas.Pending.ReactiveServiceConformance
public import Interaction.ReactiveSubmissionSerial

@[expose] public section

/-! # The envelope a player's submission would carry

A player can compute, before sending, the signed envelope of a submission from its own recall and
current view. Response menus use it to test a submission against the public check at sending time.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
  (bound : graph.EventId → Nat)

/-- The signed envelope a submission would carry, computed from the owner's
recall and current view: the next own serial, the call, the requested evidence
as the owner can resolve it, and the token the public view issues for the
call. -/
def localEnvelope (who : Player)
    (past : List ((reactiveApplication timeouts) leaks).PlayerEntry)
    (view : ((reactiveApplication timeouts) leaks).PlayerView)
    (material : ((reactiveApplication timeouts) leaks).Submission) :
    Message Player (WitnessedPacket graph) :=
  ⟨(who, ((reactiveApplication timeouts) leaks).submissionCount past),
    ⟨material.call.packet,
      material.evidence.resolve who (material.call.candidateAfter who view.application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets past view),
      view.application.publicView.tokenFor material.call.packet⟩⟩

end Vegas.EventGraphRuntime
