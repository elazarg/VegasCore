module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseEvaluation
public import Vegas.Game.IntendedAuthenticOpening
public import Vegas.Game.OnePacket.Delivery.Game
public import Vegas.Pending.ReactiveNormalization

@[expose] public section

/-! # An assessment of a ledger game keeps an assessment of the program

A player of a ledger game has a *turn* for a decision of the program (`Vegas.ProgramTurn`) if it
sees of the program what it sees at the decision, and may think that everyone has played the
program so far, that the open event is its own, and that it still has to send its packet.
`Vegas.AssessmentFidelity` says that an assessment of the ledger game keeps the decisions and
beliefs of an assessment of the program, on and off the equilibrium path.

* Every decision of the program has a first turn.
* At every turn, the player's belief about the program is the belief at the decision, for all that
  matters. If a player may omit an action, then what it kept to itself does not matter after that.
* At every turn, the player either keeps silent or says what the strategy of the program says, with
  the same probabilities. To omit an action is to keep silent. At a first turn the player keeps
  silent only for this reason.

This makes sense for both kinds of program and for every menu of responses. So the same statement
is about the one-packet game and about the raw ledger.

If nobody may omit an action, then more is kept in the one-packet game
(`Vegas.OnePacketAssessmentFidelity`): the packets are those of an honest player, and the results
from a clean service boundary have the law of the program.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]

section Program

variable {setup : Setup (Player := Player) (L := L)} {omits : Bool} (O : ProgramOutline setup omits)
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

/-- **A turn for a decision of the program.** What the player sees of the program is what it sees at
the decision. Up to the names of its own packets, its information is that of a history of the
one-packet game in which everyone has played the program, the open event is the player's, and it has
sent nothing for the event. -/
structure ProgramTurn {who : Player} (source : (setup.offeredModel omits).InformationSite who)
    (info : (application setup timeouts leaks).Info) : Prop where
  projected : source.1 = projectView setup timeouts leaks who info
  own : (delivery O timeouts leaks bounds horizon scheduler).Own who
    (((reactiveNormalization timeouts) leaks).info who info)

/-- **An assessment of a ledger game keeps the decisions and beliefs of an assessment of the
program.** -/
structure AssessmentFidelity (menu : (application setup timeouts leaks).ResponseMenu)
    (assessment : (setup.offeredModel omits).BehavioralAssessment)
    (client : (menu.information (initialDistribution setup) horizon
      scheduler).BehavioralAssessment) : Prop where
  /-- Every decision of the program has a first turn. -/
  coverage : ∀ {who} (source : (setup.offeredModel omits).InformationSite who),
    ∃ site : (menu.information (initialDistribution setup) horizon scheduler).InformationSite who,
      ProgramTurn O timeouts leaks bounds horizon scheduler source site.1 ∧
        FirstActivation setup timeouts leaks who site.1
  /-- At a turn, the belief about the program is the belief at the decision, for all that
  matters. -/
  belief : ∀ {who} (source : (setup.offeredModel omits).InformationSite who)
    (site : (menu.information (initialDistribution setup) horizon scheduler).InformationSite who),
    ProgramTurn O timeouts leaks bounds horizon scheduler source site.1 →
      (client.belief who site).map (fun history =>
          (programHistory? setup timeouts leaks history.1.state).map O.outline.spot) =
        (assessment.belief who source).map fun history => some (O.outline.spot history.1)
  /-- At a turn, the player draws whether to speak now. If so, it says what the strategy of the
  program says, where an omission is silence. At a first turn it surely speaks. -/
  speech : ∀ {who} (source : (setup.offeredModel omits).InformationSite who)
    (site : (menu.information (initialDistribution setup) horizon scheduler).InformationSite who),
    ProgramTurn O timeouts leaks bounds horizon scheduler source site.1 →
      ∃ now : PMF Bool,
        (FirstActivation setup timeouts leaks who site.1 → now = PMF.pure true) ∧
        (client.strategy who site.1).map
            (fun choice => choice.1.bind (spoken setup timeouts leaks)) =
          now.bind fun speaks => if speaks then
            (assessment.strategy who source.1).map fun choice => choice.1.bind OwnAction.sent
          else PMF.pure none

end Program

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

local notation "Initial" => initialDistribution setup
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds Initial horizon scheduler
local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu timeouts leaks) Initial horizon scheduler

/-- **What the one-packet game keeps if nobody may omit an action.** Decisions and beliefs are those
of the program. At a first turn the packets are those of an honest player. At every turn, every
history that the program allows at the decision is possible. From a clean service boundary, also off
the path, the results have the law of the program. -/
structure OnePacketAssessmentFidelity
    (intended : setup.intendedModel.BehavioralAssessment)
    (native : (N).BehavioralAssessment) : Prop where
  wellFormed : setup.WellFormed
  program : AssessmentFidelity (.whole wellFormed) timeouts leaks bounds horizon scheduler (menu)
    intended native
  strategy : ∀ {who} (source : setup.intendedModel.InformationSite who)
    (site : (N).InformationSite who),
    ProgramTurn (.whole wellFormed) timeouts leaks bounds horizon scheduler source site.1 →
    FirstActivation setup timeouts leaks who site.1 →
      native.strategy who site.1 =
        honestChoice setup timeouts leaks bounds Initial horizon scheduler intended who site.1
  replay : ∀ {who} (source : setup.intendedModel.InformationSite who)
    (site : (N).InformationSite who),
    ProgramTurn (.whole wellFormed) timeouts leaks bounds horizon scheduler source site.1 →
    ∀ sourceHistory : setup.intendedModel.InformationHistory who source.1,
      ∃ history : (N).InformationHistory who site.1,
        programHistory? setup timeouts leaks history.1.state = some sourceHistory.1
  continuation : ∀ (rank : Nat) (start : (E).History)
    (anchor : (application setup timeouts leaks).Execution),
    start.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩ →
    ReachedBoundary setup timeouts leaks horizon scheduler rank anchor →
    ∀ point, sourceServicePrefix? setup rank anchor.application.config = some point →
    ProtocolState.Intended setup.program point →
      ((menu).runFrom Initial horizon scheduler native.strategy start).map
          (fun final => sourceReadout setup timeouts leaks final.state) =
        sourceContinuation setup (setup.intendedOpeningProfile intended.strategy) rank
          anchor.application.config

end Vegas
