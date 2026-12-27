module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Policy.ActionBacktranslation
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.Replay.View

@[expose] public section

/-! # As-if-honest play

A strategy of the intended game is defined at every view of the program, also after the player has
bound a bad value. Read at the projected view of a ledger information state, it gives the
*as-if-honest* law of a source action there (`Vegas.asIfHonestProfile`). The ledger response is
the canonical packet of the choice (`Vegas.choiceResponse`), or silence if there is no turn
(`Vegas.honestResponse`). As a choice of the one-packet game it is `Vegas.honestChoice`,
and `Vegas.honestProfile` plays it everywhere.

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
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section AsIfHonest

/-- **As-if-honest play.** The law over source choices that an intended
assessment's strategy gives at the projected source view of a ledger
information state. At the owner's own bad-binding views it is the intended law
over the intended menu of that view. -/
def asIfHonestProfile (assessment : setup.intendedModel.BehavioralAssessment) (who : Player)
    (info : (application setup timeouts leaks).Info) : PMF (Option (OwnAction Player L)) :=
  (assessment.strategy who (projectView setup timeouts leaks who info)).map Subtype.val

/-- **The canonical packet of a choice** of the program at an event. The response is silence if the
choice omits the action or does not encode at the event. -/
def choiceResponse (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView)
    (event : setup.informationGraph.EventId) (choice : Option (OwnAction Player L)) :
    (application setup timeouts leaks).Action :=
  match choice.bind (encodeEventAction? setup.program event) with
  | none => ⟨none⟩
  | some action => canonicalResponse timeouts leaks who past view event action

/-- The ledger realization of as-if-honest play at a player view: at the
owner's turn, the canonical packet of the source choice; silence when it is not
the player's turn. -/
def honestResponse (assessment : setup.intendedModel.BehavioralAssessment) (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) : PMF (application setup timeouts
      leaks).Action :=
  match view.application.publicView.ownTurn? who with
  | none => PMF.pure ⟨none⟩
  | some event => (asIfHonestProfile setup timeouts leaks assessment who (some (past, view))).map
      (choiceResponse setup timeouts leaks who past view event)

variable {setup timeouts leaks} in
/-- At its turn an as-if-honest player sends the canonical packet of its choice. -/
theorem honestResponse_of_turn {assessment : setup.intendedModel.BehavioralAssessment}
    {who : Player} {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    {event : setup.informationGraph.EventId}
    (own : view.application.publicView.ownTurn? who = some event) :
    honestResponse setup timeouts leaks assessment who past view =
      (asIfHonestProfile setup timeouts leaks assessment who (some (past, view))).map
        (choiceResponse setup timeouts leaks who past view event) := by
  unfold honestResponse
  rw [own]

end AsIfHonest

section Components

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph)
  (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (builder : (application setup timeouts leaks).Builder)

open Classical in
/-- The one-packet choice transmitting a response: the response itself when the
one-packet menu offers it, silence otherwise, and the unique empty choice at a
non-decision input. -/
def responseChoice (who : Player) :
    (info : (application setup timeouts leaks).Info) → (application setup timeouts leaks).Action →
      (onePacketModel setup timeouts leaks bounds initial horizon builder).Choice who info
  | none, _ => ⟨none, rfl⟩
  | some (past, view), response =>
      if member : response ∈ bounds.onePacketActions timeouts leaks who past view then
        ⟨some response, response, member, rfl⟩
      else
        ⟨some ⟨none⟩, ⟨none⟩, bounds.silence_onePacket timeouts leaks who past view, rfl⟩

/-- The one-packet choice of silence. -/
def silenceChoice (who : Player) (info : (application setup timeouts leaks).Info) :
    (onePacketModel setup timeouts leaks bounds initial horizon builder).Choice who info :=
  responseChoice setup timeouts leaks bounds initial horizon builder who info ⟨none⟩

/-- The as-if-honest response as a law over one-packet choices. -/
def honestChoice (assessment : setup.intendedModel.BehavioralAssessment) (who : Player) :
    (info : (application setup timeouts leaks).Info) →
      PMF ((onePacketModel setup timeouts leaks bounds initial horizon builder).Choice who info)
  | none => PMF.pure ⟨none, rfl⟩
  | some (past, view) => (honestResponse setup timeouts leaks assessment who past view).map
      (responseChoice setup timeouts leaks bounds initial horizon builder who (some (past, view)))

end Components

section Operational

/-- The operational part of a player view: the contract's public view, the
network view and the receipts. It leaves out the masked store, the player's own
source actions and its candidate material. -/
abbrev OperationalView :=
  Ledger.PublicView setup.informationGraph ×
    MessageNetwork.PlayerView Player (application setup timeouts leaks).Payload ×
    List (MessageId Player × Bool)

/-- The operational part of a player view. -/
def operationalView (view : (application setup timeouts leaks).PlayerView) :
    OperationalView setup timeouts leaks :=
  (view.application.publicView, view.messages, view.receipts)

end Operational

end

section Profile

variable [Fintype Player] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph)
  (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (builder : (application setup timeouts leaks).Builder)

/-- **As-if-honest play.** Every player plays the as-if-honest choice at every
information state of the one-packet game. -/
def honestProfile (assessment : setup.intendedModel.BehavioralAssessment) :
    ∀ who, (onePacketModel setup timeouts leaks bounds initial horizon builder).BehavioralPolicy
      who :=
  fun who => honestChoice setup timeouts leaks bounds initial horizon builder assessment who

end Profile

end Vegas
