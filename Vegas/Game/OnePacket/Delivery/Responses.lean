module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Rounds
public import Vegas.Game.OnePacket.History.Factorization

@[expose] public section

/-! # Responses move the delivery record

A player who is activated keeps silent or submits one packet. Silence changes the
service record only (`Vegas.Stands.silent`). A packet names the open event, the event is
the player's own, and nobody has sent anything for it
(`Vegas.Replayed.atTurn_of_submits`). So a player submits only at its turn
(`Vegas.AtTurn`), and then the program moves by the choice in the packet
(`Vegas.AtTurn.submitted`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player}

omit [Fintype Player] in
variable (setup timeouts leaks) in
/-- The state after a response. -/
abbrev answered (control : (application setup timeouts leaks).Control) (who : Player)
    (action : (application setup timeouts leaks).Action) :
    (application setup timeouts leaks).Control :=
  { control with
    actor := none
    execution := control.execution.respond (application setup timeouts leaks) who action }

namespace Replayed

variable (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
include stands

/-- The place after a response. -/
theorem follow_response (acting : control.actor = some who)
    {joint : Player → Option (application setup timeouts leaks).Action}
    (legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal h.state joint)
    {action : (application setup timeouts leaks).Action} (chosen : joint who = some action) :
    (h.follow joint).map (place setup timeouts leaks bounds horizon scheduler) =
      PMF.pure (stand setup timeouts leaks (advanceIntended? setup timeouts leaks x (some control)
          (some (answered setup timeouts leaks control who action)))
        (some (answered setup timeouts leaks control who action))) := by
  rw [h.follow_map_eq legal _ fun target => stand setup timeouts leaks
    ((intendedHistory? setup timeouts leaks bounds horizon scheduler h.trace).bind fun x =>
      advanceIntended? setup timeouts leaks x h.state target) target]
  · have step : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).step h.state
        ⟨joint, legal⟩ = PMF.pure (some (answered setup timeouts leaks control who action)) := by
      change (application setup timeouts leaks).transition (initialDistribution setup) horizon
        scheduler h.state joint = _
      rw [stands.current, transition_respond (horizon := horizon) (scheduler := scheduler) control
        acting joint, chosen, Option.getD_some]
    rw [step, PMF.pure_map, stands.replay, stands.current]
    rfl
  · exact fun _ _ => rfl

/-- The packet that a submission emits is the one that the player computes. -/
theorem emitted_eq (submission : (application setup timeouts leaks).Submission) :
    emitted control.execution who ⟨some submission⟩ =
      some ((localEnvelope timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) submission).payload := by
  have recalled := (countRecall_history timeouts) leaks stands.rawTrace
  rw [(localEnvelope_eq_of_recall timeouts) leaks control.execution recalled.1 recalled.2.1]
  rfl

end Replayed

theorem Stands.silent (stands : Stands setup timeouts leaks bounds horizon scheduler h control x
    point y) {action : (application setup timeouts leaks).Action}
    (silent : action.transmission = none) :
    stand setup timeouts leaks (advanceIntended? setup timeouts leaks x (some control)
        (some (answered setup timeouts leaks control who action)))
      (some (answered setup timeouts leaks control who action)) =
      some (y, .of (some ((serviceRecord setup timeouts leaks control).respond who none))
        y.state) := by
  obtain ⟨transmission⟩ := action
  change transmission = none at silent
  subst silent
  have moved := stand_undisturbed (before := control)
    (after := answered setup timeouts leaks control who ⟨none⟩) ⟨rfl, rfl, rfl⟩ (some x)
  rw [Option.bind_some, Option.bind_some, stands.sent, Option.map_some,
    serviceRecord_respond] at moved
  exact moved

variable (setup timeouts leaks bounds horizon scheduler) in
/-- **A player's turn**: the player is activated, the open event is its own, and
nothing has been sent for it. -/
structure AtTurn (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control) (x : setup.intendedProtocol.History)
    (point : ProtocolState setup.program) (who : Player) (event : setup.informationGraph.EventId) :
    Prop extends Replayed setup timeouts leaks bounds horizon scheduler h control x point where
  acting : control.actor = some who
  own : control.execution.application.publicView.ownTurn? who = some event
  unsent : openPacket control.execution.network.inputs
    control.execution.application.publicView = none

/-- **A player submits only at its turn.** The packet names the open event. -/
theorem Replayed.atTurn_of_submits
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    (acting : control.actor = some who) {action : (application setup timeouts leaks).Action}
    (member : action ∈ bounds.onePacketActions timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who))
    {submission : (application setup timeouts leaks).Submission}
    (sends : action.transmission = some submission) :
    ∃ event, AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event ∧
      submission.call.packet.event? setup.informationGraph = some event ∧
      CountPermits ((application setup timeouts leaks).outputs (control.execution.logs who))
        ((localEnvelope timeouts) leaks who (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who) submission) := by
  have verdict : CountPermits ((application setup timeouts leaks).outputs
      (control.execution.logs who)) ((localEnvelope timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) submission) := by
    rcases ((bounds.mem_onePacketActions timeouts leaks who _ _ action).mp member).2 with
      silent | ⟨other, otherSends, permitted⟩
    · rw [sends] at silent
      cases silent
    · obtain rfl := Option.some.inj (sends.symm.trans otherSends)
      exact (countPermits_eq_true_iff _ _).mp permitted
  obtain ⟨event, named, _⟩ := (WitnessedPacket.tokenValid_iff _).mp verdict.1
  have rawTrace := stands.rawTrace
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler stands.trace control rfl
  obtain ⟨remaining, actor, execution⟩ := control
  change actor = some who at acting
  subst acting
  have turn : execution.application.publicView.ownTurn? who = some event := by
    refine (onePacket_submission_atTurn (timeouts := timeouts) bounds (failureProfile setup.program)
      rawTrace residual action member event ?_).resolve_right ?_
    · unfold EventGraphRuntime.submittedEvent?
      rw [sends]
      exact named
    · intro owes
      have here := Option.some.inj ((decodedPoint_eq residual).symm.trans stands.decoded)
      exact ProtocolState.Intended.not_owesFailure who setup.program point stands.intended
        (here ▸ owes _ residual.decode)
  refine ⟨event, ⟨stands, rfl, turn, openPacket_eq_none.mpr fun message input other name ready =>
    ?_⟩, named, verdict⟩
  have recalled := (countRecall_history timeouts) leaks rawTrace
  have ready' := (execution.application.publicView_eventReady other).mp ready
  obtain rfl := setup.informationGraph.sequentialize_ready_unique _ ready'
    ((execution.application.publicView_eventReady event).mp
      (PublicView.ownTurn?_spec _ who event turn).1)
  have actor := ((countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)).2.1.actor name
  have sender : message.sender = who := Option.some.inj
    (actor.symm.trans (PublicView.ownTurn?_spec _ who other turn).2)
  have output : message ∈ (application setup timeouts leaks).outputs (execution.logs who) := by
    rw [← recalled.1 who]
    exact List.mem_filter.mpr ⟨input, by simp [sender]⟩
  have earlier := earlierOwnPacket_of_output rawTrace who ((localEnvelope timeouts) leaks who
    (execution.logs who) (execution.observe (application setup timeouts leaks) who)
    submission).payload message output
  refine verdict.2.2 message ?_ (name.trans named.symm)
  rw [(localEnvelope_eq_of_recall timeouts) leaks execution recalled.1 recalled.2.1] at earlier ⊢
  exact earlier

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event)
include turn

theorem ready : control.execution.application.config.cut.Ready event :=
  (control.execution.application.publicView_eventReady event).mp
    (PublicView.ownTurn?_spec _ who event turn.own).1

theorem owned : setup.informationGraph.actor? event = some who :=
  (PublicView.ownTurn?_spec _ who event turn.own).2

/-- Nothing has been sent, so the history stands at the replay. -/
theorem stands : Stands setup timeouts leaks bounds horizon scheduler h control x point x where
  toReplayed := turn.toReplayed
  sent := by simp only [withSent, sentChoice?, turn.unsent, Option.map_none, Option.elim_none]

/-- After a submission, the submitted packet is the one for the open event. -/
theorem openPacket_submitted {submission : (application setup timeouts leaks).Submission}
    (named : submission.call.packet.event? setup.informationGraph = some event) :
    openPacket (answered setup timeouts leaks control who
        ⟨some submission⟩).execution.network.inputs
      (answered setup timeouts leaks control who
        ⟨some submission⟩).execution.application.publicView =
      some ⟨(who, control.execution.network.nextSerial who),
        (application setup timeouts leaks).packet
          ((application setup timeouts leaks).submit control.execution.application who submission)
          who (control.execution.network.known who) submission⟩ := by
  rw [((reactive_respond_application timeouts) leaks control.execution who ⟨some submission⟩).2]
  exact openPacket_append turn.unsent named
    ((control.execution.application.publicView_eventReady event).mpr turn.ready)

/-- After a submission, the choice for the open event has been sent. -/
theorem sent_submitted {submission : (application setup timeouts leaks).Submission}
    (named : submission.call.packet.event? setup.informationGraph = some event) :
    ((serviceRecord setup timeouts leaks control).respond who
      (emitted control.execution who ⟨some submission⟩)).Sent := by
  rw [← serviceRecord_respond]
  exact Option.isSome_iff_exists.mpr ⟨_, turn.openPacket_submitted named⟩

/-- **Sending moves the program** by the choice in the packet, if the intended game
offers it. -/
theorem submitted {submission : (application setup timeouts leaks).Submission}
    (named : submission.call.packet.event? setup.informationGraph = some event) :
    stand setup timeouts leaks (advanceIntended? setup timeouts leaks x (some control)
        (some (answered setup timeouts leaks control who ⟨some submission⟩)))
      (some (answered setup timeouts leaks control who ⟨some submission⟩)) =
      (ahead? setup x (callContent setup (answered setup timeouts leaks control who
        ⟨some submission⟩).execution.application submission.call.packet)).map fun z =>
          (z, .of (some ((serviceRecord setup timeouts leaks control).respond who
            (emitted control.execution who ⟨some submission⟩))) z.state) := by
  have still : advanceIntended? setup timeouts leaks x (some control)
      (some (answered setup timeouts leaks control who ⟨some submission⟩)) = some x := by
    simp only [advanceIntended?, ((reactive_respond_application timeouts) leaks control.execution
      who ⟨some submission⟩).1, List.drop_length]
  rw [still]
  simp only [stand, Option.bind_some, withSent, sentChoice?, turn.openPacket_submitted named,
    Option.map_some, Option.elim_some, serviceRecord_respond]
  rfl

end AtTurn

end Vegas
