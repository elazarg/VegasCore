module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Decisions.RetainedDeviation
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Client
public import Vegas.Game.OnePacket.Delivery.Game
public import Vegas.Game.OnePacket.Raw.Extension

@[expose] public section

/-! # Clients on the bounded raw ledger

A client plays a strategy of the program. Its rules apply at the player's turns, and they leave
three things open (`Vegas.ClientHoles`): whether and how to send after a missed chance, what to do
at the other inputs of the one-packet game, and what to do at the inputs that the one-packet game
does not have, which are those after a packet that the audit forbids. The client is a function of
the strategy and of these holes (`Vegas.rawClient`).

If an assessment of the one-packet game consists of clients, then so does its extension to the
bounded raw ledger (`Vegas.exists_rawClient_of_extends`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool}

/-- **What the rules of a client leave open.** -/
structure ClientHoles (O : ProgramOutline setup omits)
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
    (builder : (application setup timeouts leaks).Builder) where
  /-- Whether and how to send after a missed chance. -/
  late : (delivery O timeouts leaks bounds horizon builder).Key →
    PMF (Option (delivery O timeouts leaks bounds horizon builder).Way)
  /-- What to do at the inputs of the one-packet game for which there are no rules. -/
  unplanned : (who : Player) →
    (onePacketInformation setup timeouts leaks bounds horizon builder).BehavioralPolicy who
  /-- What to do at the inputs that the one-packet game does not have. -/
  violation : (who : Player) → ((bounds.menu timeouts leaks).information
    (initialDistribution setup) horizon builder).BehavioralPolicy who

variable {O : ProgramOutline setup omits} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {builder : (application setup timeouts leaks).Builder}

/-- **The client of a strategy on the bounded raw ledger.** It is the client of the one-packet game
at the inputs of that game. It does not remember which of several submissions with the same effect
it has made. -/
def rawClient (holes : ClientHoles O timeouts leaks bounds horizon builder)
    (strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who) (who : Player) :
    ((bounds.rawMenu timeouts leaks).information (initialDistribution setup) horizon
      builder).BehavioralPolicy who :=
  bounds.canonicalRawPolicy timeouts leaks (initialDistribution setup) horizon builder who
    ((bounds.onePacketRestriction timeouts leaks (initialDistribution setup) horizon
      builder).extendProfile ((delivery O timeouts leaks bounds horizon builder).client strategy
        holes.late holes.unplanned) holes.violation who)

/-- **The extension of clients to the bounded raw ledger consists of clients** of the same
strategy. -/
theorem exists_rawClient_of_extends
    {onePacket : (onePacketInformation setup timeouts leaks bounds horizon
      builder).BehavioralAssessment}
    {target : ((bounds.rawMenu timeouts leaks).information (initialDistribution setup) horizon
      builder).BehavioralAssessment}
    (extension : bounds.ExtendsOnePacketAssessment timeouts leaks (initialDistribution setup)
      horizon builder onePacket target)
    {strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who}
    (client : ∃ late unplanned, onePacket.strategy =
      (delivery O timeouts leaks bounds horizon builder).client strategy late unplanned) :
    ∃ holes : ClientHoles O timeouts leaks bounds horizon builder,
      target.strategy = rawClient holes strategy := by
  obtain ⟨late, unplanned, same⟩ := client
  obtain ⟨effective, extended, -, played, -⟩ := extension
  refine ⟨⟨late, unplanned, effective.strategy⟩, played.trans (funext fun who => ?_)⟩
  exact congrArg _ (congrFun (extended.eq_extendProfile.trans (by rw [same])) who)

end Vegas
