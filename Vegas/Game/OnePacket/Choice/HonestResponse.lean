module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphBacktranslation
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.OnePacket.Replay.Forced

@[expose] public section

/-! # As-if-honest play

A strategy of the intended game is defined at every view of the program, also after the player has
bound a bad value. Read at the projected view of a native information state, it gives the
*as-if-honest* law of a source action there (`Vegas.asIfHonestProfile`). The native response is
the canonical packet of the encoded action, or silence if there is no turn or the action does not
encode (`Vegas.honestResponse`). As a choice of the one-packet game it is `Vegas.honestChoice`,
and `Vegas.honestProfile` plays it everywhere.

`Vegas.operationalView` is the part of a player's view that shows no private value: the contract's
public view, the traffic and the receipts.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Filter EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section AsIfHonest

/-- **As-if-honest play.** The law over source choices that an intended
assessment's strategy gives at the projected source view of a native
information state. At the owner's own bad-binding views it is the intended law
over the intended menu of that view. -/
def asIfHonestProfile (assessment : setup.intendedModel.BehavioralAssessment) (who : Player)
    (info : (application setup timeouts leaks).Info) : PMF (Option (OwnAction Player L)) :=
  (assessment.strategy who (projectView setup timeouts leaks who info)).map Subtype.val

/-- The native realization of as-if-honest play at a player view: at the
owner's turn, the canonical decision of the encoded source action, and silence
where the law chooses no action or the action does not encode at the event;
silence when it is not the player's turn. -/
def honestResponse (assessment : setup.intendedModel.BehavioralAssessment) (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) : PMF (application setup timeouts
      leaks).Action :=
  match view.application.publicView.ownTurn? who with
  | none => PMF.pure ⟨none⟩
  | some event =>
      (asIfHonestProfile setup timeouts leaks assessment who (some (past, view))).map fun choice =>
        match choice.bind (encodeEventAction? setup.program event) with
        | none => ⟨none⟩
        | some action =>
            (canonicalServiceDecision timeouts) leaks who past view event action

end AsIfHonest

section Components

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph)
  (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

open Classical in
/-- The one-packet choice transmitting a response: the response itself when the
one-packet menu offers it, silence otherwise, and the unique empty choice at a
non-decision input. -/
def responseChoice (who : Player) :
    (info : (application setup timeouts leaks).Info) → (application setup timeouts leaks).Action →
      (onePacketModel setup timeouts leaks bounds initial horizon scheduler).Choice who info
  | none, _ => ⟨none, rfl⟩
  | some (past, view), response =>
      if member : response ∈ bounds.onePacketActions timeouts leaks who past view then
        ⟨some response, response, member, rfl⟩
      else
        ⟨some ⟨none⟩, ⟨none⟩, bounds.silence_onePacket timeouts leaks who past view, rfl⟩

/-- The one-packet choice of silence. -/
def silenceChoice (who : Player) (info : (application setup timeouts leaks).Info) :
    (onePacketModel setup timeouts leaks bounds initial horizon scheduler).Choice who info :=
  responseChoice setup timeouts leaks bounds initial horizon scheduler who info ⟨none⟩

/-- The as-if-honest response as a law over one-packet choices. -/
def honestChoice (assessment : setup.intendedModel.BehavioralAssessment) (who : Player) :
    (info : (application setup timeouts leaks).Info) →
      PMF ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).Choice who info)
  | none => PMF.pure ⟨none, rfl⟩
  | some (past, view) => (honestResponse setup timeouts leaks assessment who past view).map
      (responseChoice setup timeouts leaks bounds initial horizon scheduler who (some (past, view)))

end Components

section Operational

/-- The operational part of a player view: the contract's public view, the
network view and the receipts. It leaves out the masked store, the player's own
source actions and its candidate material. -/
abbrev OperationalView :=
  EventGraphRuntime.PublicView setup.informationGraph ×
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
  (scheduler : (application setup timeouts leaks).Scheduler)

/-- **As-if-honest play.** Every player plays the as-if-honest choice at every
information state of the one-packet game. -/
def honestProfile (assessment : setup.intendedModel.BehavioralAssessment) :
    ∀ who, (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy
      who :=
  fun who => honestChoice setup timeouts leaks bounds initial horizon scheduler assessment who

end Profile

end Vegas
