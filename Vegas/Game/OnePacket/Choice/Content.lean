module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.HonestResponse

@[expose] public section

/-! # What a packet says about the program

A packet carries a choice of the program (`Vegas.callContent`). The handle in a commitment has a
meaning for whoever knows what it binds. The contract looks it up in its state. The sender knows
the value that it submits, so it can tell what its own response says (`Vegas.spoken`).
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

/-- **The content of a call**, if handles are read by `meaning`: at a binding event, the
commitment of the value that its handle means there; at a resolve event, the disclosure; nothing
otherwise. -/
def callContent
    (meaning : Handle setup.informationGraph → (payload : L.Ty) →
      PublicationResult (L.Val payload))
    (call : Payload setup.informationGraph) : Option (OwnAction Player L) :=
  match call with
  | .commitment event handle =>
      match nodeView setup.informationGraph event with
      | .bind _ payload outputEq _ =>
          decodeEventAction setup.program event
            (cast (congrArg EventGraph.EventField.Action outputEq.symm)
              (some (meaning handle payload)))
      | _ => none
  | .opening event _ _ =>
      match nodeView setup.informationGraph event with
      | .resolve _ _ _ _ outputEq _ =>
          decodeEventAction setup.program event
            (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      | _ => none
  | .malformed _ => none

/-- A call never omits an action. -/
theorem sent_of_callContent {setup : Setup (Player := Player) (L := L)}
    {meaning : Handle setup.informationGraph → (payload : L.Ty) →
      PublicationResult (L.Val payload)}
    {call : Payload setup.informationGraph} {action : OwnAction Player L}
    (content : action ∈ callContent setup meaning call) : action.sent ≠ none := by
  cases call with
  | malformed => cases content
  | commitment event handle =>
      cases view : nodeView setup.informationGraph event with
      | bind _ _ outputEq _ =>
          simp only [callContent, view] at content
          rw [Ne, decodeEventAction_sent _ _ _ content, EventGraph.EventField.omits_cast outputEq]
          exact nofun
      | _ => simp only [callContent, view] at content; cases content
  | opening event =>
      cases view : nodeView setup.informationGraph event with
      | resolve _ _ _ _ outputEq _ =>
          simp only [callContent, view] at content
          rw [Ne, decodeEventAction_sent _ _ _ content, EventGraph.EventField.omits_cast outputEq]
          exact nofun
      | _ => simp only [callContent, view] at content; cases content

/-- **What a response says** about the program. A commitment says the value that the player submits
with it, and an opening says to open. Silence says nothing. -/
def spoken (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (response : (application setup timeouts leaks).Action) : Option (OwnAction Player L) :=
  response.transmission.bind fun submission => callContent setup
    (fun _ payload => submission.call.opening.elim .failure fun raw =>
      (raw.as? payload).elim .failure .success) submission.call.packet

end Vegas
