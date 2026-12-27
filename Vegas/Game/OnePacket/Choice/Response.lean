module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Policy.ActionBacktranslation
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.Replay.View

@[expose] public section

/-! # The packet of a choice

A choice of the program at an event has a canonical packet, or none if it omits the action
(`Vegas.choiceResponse`). A response is a choice of the one-packet game if the menu offers it
(`Vegas.responseChoice`).

`Vegas.operationalView` is the part of a player's view that shows no private value: the contract's
public view, the traffic and the receipts.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Filter Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

/-- **The canonical packet of a choice** of the program at an event. The response is silence if the
choice omits the action or does not encode at the event. -/
def choiceResponse (who : Player) (past : List (application setup deadlines leaks).PlayerEntry)
    (view : (application setup deadlines leaks).PlayerView)
    (event : setup.programOrderGraph.EventId) (choice : Option (OwnAction Player L)) :
    (application setup deadlines leaks).Action :=
  match choice.bind (encodeEventAction? setup.program event) with
  | none => ⟨none⟩
  | some action => canonicalResponse deadlines leaks who past view event action

section Components

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph)
  (initial : PMF (application setup deadlines leaks).State) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)

open Classical in
/-- The one-packet choice transmitting a response: the response itself when the
one-packet menu offers it, silence otherwise, and the unique empty choice at a
non-decision input. -/
def responseChoice (who : Player) :
    (info : (application setup deadlines leaks).Info) → (application setup deadlines leaks).Action →
      (onePacketModel setup deadlines leaks bounds initial horizon builder).Choice who info
  | none, _ => ⟨none, rfl⟩
  | some (past, view), response =>
      if member : response ∈ bounds.onePacketActions deadlines leaks who past view then
        ⟨some response, response, member, rfl⟩
      else
        ⟨some ⟨none⟩, ⟨none⟩, bounds.silence_onePacket deadlines leaks who past view, rfl⟩

end Components

section Operational

/-- The operational part of a player view: the contract's public view, the
network view and the receipts. It leaves out the masked store, the player's own
source actions and its candidate material. -/
abbrev OperationalView :=
  Ledger.PublicView setup.programOrderGraph ×
    MessageNetwork.PlayerView Player (application setup deadlines leaks).Payload ×
    List (MessageId Player × Bool)

/-- The operational part of a player view. -/
def operationalView (view : (application setup deadlines leaks).PlayerView) :
    OperationalView setup deadlines leaks :=
  (view.application.publicView, view.messages, view.receipts)

end Operational

end

end Vegas
