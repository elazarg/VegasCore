module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveCanonicalMenu
public import Vegas.Pending.ReactiveServiceConformance
public import Interaction.ReactiveSubmissionSerial

@[expose] public section

/-! # A candidate continuation menu after locally visible service risk

Own recall remembers unprotected submissions by this player and unprotected
first binding opportunities. They include a ready binding already
due for expiry and open the complete effective menu before the first attempt. Any response
latches the opportunity, including silence or a packet for a foreign event.
Each recorded before-view is tested against the recall prefix preceding it,
so a protected pending submission stays clear.

Persistent risk and the current opportunity are separate. Environment commands
can change the current opportunity without changing own recall. When both are
clear the menu admits the canonical responses and every first submission whose
envelope, computed from own recall and view, passes the public send-time check,
whatever its private material; otherwise it admits every bounded effective
response.
Resolution withholding does not itself trigger expansion: it is represented
by silence and is not a binding opportunity. No trigger reads hidden execution
state, an unsampled packet, or a watcher verdict.

These are local menu and recall facts for a candidate one-escrow continuation
design. The trigger alone does not establish a collected charge or that
expected collection is constant across continuations. No equilibrium theorem
is asserted here.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
  (bound : graph.EventId → Nat)

/-- An owned event call made outside its protected inclusion window. A
protected call remains clear regardless of prior calls of the same event. -/
def submissionRisk (who : Player)
    (entry : ((reactiveApplication timeouts) leaks).PlayerEntry) : Bool :=
  if entry.beforeView.application.who = who then
    match (submittedEvent? timeouts) leaks entry.action with
    | none => false
    | some event => decide (graph.actor? event = some who) &&
        !decide (entry.beforeView.application.publicView.InclusionFitsDeadline timeouts bound event)
  else false

/-- Persistent private risk in the owner's supplied response recall. -/
def recalledSubmissionRisk (who : Player)
    (past : List ((reactiveApplication timeouts) leaks).PlayerEntry) : Bool :=
  past.any ((submissionRisk timeouts) leaks bound who)

@[simp] theorem recalledSubmissionRisk_nil (who : Player) :
    (recalledSubmissionRisk timeouts) leaks bound who [] = false := rfl

open Classical in
/-- A ready binding has no recorded call and its inclusion is no longer
protected. Due-but-unexpired bindings are included: expiry is explicit. This
is tested before choosing a response, not after sending. -/
def firstUnprotectedBindingOpportunity (who : Player)
    (past : List ((reactiveApplication timeouts) leaks).PlayerEntry)
    (view : ((reactiveApplication timeouts) leaks).PlayerView) : Bool :=
  if view.application.who = who then
    match view.application.publicView.ownTurn? who with
    | none => false
    | some event =>
        match graph.outputLayout event with
        | .binding _ _ => !(eventRecorded timeouts leaks past event) &&
            !decide (view.application.publicView.InclusionFitsDeadline timeouts bound event)
        | _ => false
  else false

/-- Scan before-views using the recall prefix that preceded each response.
The response itself is appended only after testing its opportunity. -/
def recalledBindingOpportunityRiskFrom (who : Player)
    (earlier : List ((reactiveApplication timeouts) leaks).PlayerEntry) :
    List ((reactiveApplication timeouts) leaks).PlayerEntry → Bool
  | [] => false
  | entry :: rest => (firstUnprotectedBindingOpportunity timeouts) leaks bound who earlier
      entry.beforeView || recalledBindingOpportunityRiskFrom who (earlier ++ [entry]) rest

def recalledBindingOpportunityRisk (who : Player)
    (past : List ((reactiveApplication timeouts) leaks).PlayerEntry) : Bool :=
  (recalledBindingOpportunityRiskFrom timeouts) leaks bound who [] past

@[simp] theorem recalledBindingOpportunityRisk_nil (who : Player) :
    (recalledBindingOpportunityRisk timeouts) leaks bound who [] = false := rfl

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

namespace MessageBounds

variable [Fintype Player] (bounds : MessageBounds graph)

end MessageBounds

end Vegas.EventGraphRuntime
