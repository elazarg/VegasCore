module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.Response

@[expose] public section

/-! # What a packet says about the program

A packet carries a choice of the program (`Vegas.packetContent`). The handle in a commitment has a
meaning for whoever knows what it binds. The contract looks it up in its state. The sender knows
the value that it submits, so it can tell what its own response says (`Vegas.spoken`).
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

/-- **The content of a packet**, if handles are read by `meaning`: at a binding event, the
commitment of the value that its handle means there; at a resolve event, the attempt; nothing
otherwise. -/
def packetContent
    (meaning : Handle setup.programOrderGraph → (payload : L.Ty) →
      PublicationResult (L.Val payload))
    (call : Packet setup.programOrderGraph) : Option (OwnAction Player L) :=
  match call with
  | .commitment event handle =>
      match nodeView setup.programOrderGraph event with
      | .bind _ payload outputEq _ =>
          decodeEventAction setup.program event
            (cast (congrArg EventGraph.EventField.Action outputEq.symm)
              (some (meaning handle payload)))
      | _ => none
  | .opening event _ _ =>
      match nodeView setup.programOrderGraph event with
      | .resolve _ _ _ _ outputEq _ =>
          decodeEventAction setup.program event
            (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      | _ => none
  | .malformed _ => none

/-- A packet never omits an action. -/
theorem sent_of_callContent {setup : Setup (Player := Player) (L := L)}
    {meaning : Handle setup.programOrderGraph → (payload : L.Ty) →
      PublicationResult (L.Val payload)}
    {call : Packet setup.programOrderGraph} {action : OwnAction Player L}
    (content : action ∈ packetContent setup meaning call) : action.sent ≠ none := by
  cases call with
  | malformed => cases content
  | commitment event handle =>
      cases view : nodeView setup.programOrderGraph event with
      | bind _ _ outputEq _ =>
          simp only [packetContent, view] at content
          rw [Ne, decodeEventAction_sent _ _ _ content, EventGraph.EventField.omits_cast outputEq]
          exact nofun
      | _ => simp only [packetContent, view] at content; cases content
  | opening event =>
      cases view : nodeView setup.programOrderGraph event with
      | resolve _ _ _ _ outputEq _ =>
          simp only [packetContent, view] at content
          rw [Ne, decodeEventAction_sent _ _ _ content, EventGraph.EventField.omits_cast outputEq]
          exact nofun
      | _ => simp only [packetContent, view] at content; cases content

/-- **What a response says** about the program. A commitment says the value that the player submits
with it, and an opening says to open. Silence says nothing. -/
def spoken (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    (response : (application setup deadlines leaks).Action) : Option (OwnAction Player L) :=
  response.transmission.bind fun submission => packetContent setup
    (fun _ payload => submission.prepared.opening.elim .failure fun raw =>
      (raw.as? payload).elim .failure .success) submission.prepared.packet

end Vegas
