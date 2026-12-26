module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Rounds

@[expose] public section

/-! # Responses move the delivery record

A player who is activated keeps silent or submits one packet. Silence changes the
service record only (`Vegas.Stands.silent`). A packet of a player who has not failed names the open
event, the event is the player's own, and nobody has sent anything for it
(`Vegas.Stands.atTurn_of_submits`). So such a player submits only at its turn
(`Vegas.AtTurn`), and then the program moves by the choice in the packet
(`Vegas.AtTurn.submitted`). A player who has failed has no turn, so it breaks the rules if it
submits something (`Vegas.Stands.active_of_orderly`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control}
  {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
  {who : Player}

omit [Fintype Player] in
variable (setup timeouts leaks) in
/-- The state after a response. -/
abbrev answered (control : (application setup timeouts leaks).Control) (who : Player)
    (action : (application setup timeouts leaks).Action) :
    (application setup timeouts leaks).Control :=
  { control with
    actor := none
    execution := control.execution.respond (application setup timeouts leaks) who action }

omit [Fintype Player] in
/-- After a response all packets were sent at turns exactly if the new one was too. -/
theorem orderly_answered (orderly : Orderly setup timeouts leaks (some control))
    {action : (application setup timeouts leaks).Action} :
    Orderly setup timeouts leaks (some (answered setup timeouts leaks control who action)) ↔
      ∀ submission, action.transmission = some submission → ∃ event,
        submission.call.packet.event? setup.informationGraph = some event ∧
          control.execution.application.publicView.ownTurn? who = some event := by
  have before := orderly _ rfl
  constructor
  · intro after submission sends
    have turns := after _ rfl who
    rw [serviceRecord_respond] at turns
    obtain ⟨_⟩ := action
    cases sends
    have found := turns ((serviceRecord setup timeouts leaks control).seen who,
      (emitted control.execution who ⟨some submission⟩).map fun packet =>
        ((serviceRecord setup timeouts leaks control).network.submit who packet).1) (by
      change _ ∈ ite _ _ _
      rw [ite_eq_left rfl]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)) _ rfl
    exact found
  · rintro sends _ ⟨⟩ observer turn member message emits
    rw [serviceRecord_respond] at member
    change _ ∈ ite _ _ _ at member
    split at member
    · rename_i same
      subst same
      rcases List.mem_append.mp member with old | new
      · exact before observer turn old message emits
      · obtain rfl := List.mem_singleton.mp new
        obtain ⟨_ | submission⟩ := action
        · cases emits
        · cases emits
          exact sends submission rfl
    · exact before observer turn member message emits

namespace Stands

variable (stands : Stands O h control x point y)
include stands

/-- The place after a response. -/
theorem follow_response (acting : control.actor = some who)
    {joint : Player → Option (application setup timeouts leaks).Action}
    (legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal h.state joint)
    {action : (application setup timeouts leaks).Action} (chosen : joint who = some action) :
    (h.follow joint).map (place O) =
      PMF.pure (stand O
        (some (answered setup timeouts leaks control who action))) := by
  have step : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).step h.state
      ⟨joint, legal⟩ = PMF.pure (some (answered setup timeouts leaks control who action)) := by
    change (application setup timeouts leaks).transition (initialDistribution setup) horizon
      scheduler h.state joint = _
    rw [stands.current, transition_respond (horizon := horizon) (scheduler := scheduler) control
      acting joint, chosen, Option.getD_some]
  rw [show (h.follow joint).map (place O) = _ from ExecutionProtocol.History.follow_readAll
    stands.placed legal, h.follow_map_eq legal _ (stand O) fun _ _ => rfl, step, PMF.pure_map]

/-- The packet that a submission emits is the one that the player computes. -/
theorem emitted_eq (submission : (application setup timeouts leaks).Submission) :
    emitted control.execution who ⟨some submission⟩ =
      some ((localEnvelope timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) submission).payload := by
  have recalled := (countRecall_history timeouts) leaks stands.rawTrace
  rw [(localEnvelope_eq_of_recall timeouts) leaks control.execution recalled.1 recalled.2.1]
  rfl

/-- Whoever submits something at a turn has not failed. -/
theorem active_of_orderly {action : (application setup timeouts leaks).Action}
    (orderly : Orderly setup timeouts leaks
      (some (answered setup timeouts leaks control who action)))
    (sends : action.transmission ≠ none) :
    who ∉ control.execution.application.config.defaulted := by
  obtain ⟨submission, sends⟩ := Option.ne_none_iff_exists'.mp sends
  obtain ⟨event, _, turn⟩ := (orderly_answered stands.orderly).mp orderly submission sends
  obtain ⟨opened, owned⟩ := PublicView.ownTurn?_spec _ who event turn
  exact stands.active ((control.execution.application.publicView_eventReady event).mp opened) owned

/-- Silence changes the service record only. -/
theorem silent {action : (application setup timeouts leaks).Action}
    (silent : action.transmission = none) :
    stand O (some (answered setup timeouts leaks control who action)) =
      some (y, ⟨some ((serviceRecord setup timeouts leaks control).respond who none),
        toOpen setup point⟩) := by
  obtain ⟨transmission⟩ := action
  change transmission = none at silent
  subst silent
  refine (stands.stand_undisturbed (after := answered setup timeouts leaks control who ⟨none⟩)
    stands.sent ⟨rfl, rfl, rfl⟩ ((orderly_answered stands.orderly).mpr
      fun _ same => by cases same)).trans ?_
  rw [serviceRecord_respond]
  rfl

end Stands

variable (O) in
/-- **A player's turn**: the player is activated, the open event is its own, and
nothing has been sent for it. -/
structure AtTurn (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control)
    (x : (setup.offeredProtocol omits).History) (point : ProtocolState setup.program)
    (who : Player) (event : setup.informationGraph.EventId) : Prop
    extends Stands O h control x point x where
  acting : control.actor = some who
  own : control.execution.application.publicView.ownTurn? who = some event
  unsent : openPacket control.execution.network.inputs
    control.execution.application.publicView = none

/-- **Until a player fails, it submits only at its turn.** The packet names the open event, and
nothing was sent for it before. -/
theorem Ends.own_of_submits (ends : Ends h control)
    (active : who ∉ control.execution.application.config.defaulted)
    (acting : control.actor = some who) {action : (application setup timeouts leaks).Action}
    (member : action ∈ bounds.onePacketActions timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who))
    {submission : (application setup timeouts leaks).Submission}
    (sends : action.transmission = some submission) :
    ∃ event, control.execution.application.publicView.ownTurn? who = some event ∧
      openPacket control.execution.network.inputs control.execution.application.publicView = none ∧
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
  have rawTrace := ends.rawTrace
  obtain ⟨remaining, actor, execution⟩ := control
  change actor = some who at acting
  subst acting
  have turn : execution.application.publicView.ownTurn? who = some event := by
    refine (onePacket_submission_atTurn (timeouts := timeouts) bounds rawTrace action member event
      ?_).resolve_right active
    unfold EventGraphRuntime.submittedEvent?
    rw [sends]
    exact named
  refine ⟨event, turn, openPacket_eq_none.mpr fun message input other name ready => ?_, named,
    verdict⟩
  have recalled := (countRecall_history timeouts) leaks rawTrace
  have ready' := (execution.application.publicView_eventReady other).mp ready
  obtain rfl := setup.informationGraph.sequentialize_ready_unique _ ready'
    ((execution.application.publicView_eventReady event).mp
      (PublicView.ownTurn?_spec _ who event turn).1)
  have actor := ((countPermits_eq_true_iff _ _).mp (ends.clean.2 message input)).2.1.actor name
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

/-- **Until a player fails, it submits only at its turn.** -/
theorem Stands.atTurn_of_submits (stands : Stands O h control x point y)
    (active : who ∉ control.execution.application.config.defaulted)
    (acting : control.actor = some who) {action : (application setup timeouts leaks).Action}
    (member : action ∈ bounds.onePacketActions timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who))
    {submission : (application setup timeouts leaks).Submission}
    (sends : action.transmission = some submission) :
    ∃ event, AtTurn O h control y point who event ∧
      submission.call.packet.event? setup.informationGraph = some event ∧
      CountPermits ((application setup timeouts leaks).outputs (control.execution.logs who))
        ((localEnvelope timeouts) leaks who (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who) submission) := by
  obtain ⟨event, own, unsent, submits⟩ := stands.own_of_submits active acting member sends
  obtain rfl := eq_of_unsent stands.sent unsent
  exact ⟨event, ⟨stands, acting, own, unsent⟩, submits⟩

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn O h control x point who event)
include turn

theorem ready : control.execution.application.config.cut.Ready event :=
  (control.execution.application.publicView_eventReady event).mp
    (PublicView.ownTurn?_spec _ who event turn.own).1

theorem owned : setup.informationGraph.actor? event = some who :=
  (PublicView.ownTurn?_spec _ who event turn.own).2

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

/-- After the player emits a packet for the open event, the choice for it has been sent. -/
theorem sent_respond {packet : WitnessedPacket setup.informationGraph}
    (named : packet.call.event? setup.informationGraph = some event) :
    ((serviceRecord setup timeouts leaks control).respond who (some packet)).Sent :=
  Option.isSome_iff_exists.mpr ⟨_, openPacket_append turn.unsent named
    ((control.execution.application.publicView_eventReady event).mpr turn.ready)⟩

/-- **Sending moves the program** by the choice in the packet, if the program offers it. -/
theorem submitted {submission : (application setup timeouts leaks).Submission}
    (named : submission.call.packet.event? setup.informationGraph = some event) :
    stand O (some (answered setup timeouts leaks control who ⟨some submission⟩)) =
      (ahead? O x (callContent setup (answered setup timeouts leaks control who
        ⟨some submission⟩).execution.application.bindingResult submission.call.packet)).map fun z =>
          (z, ⟨some ((serviceRecord setup timeouts leaks control).respond who
            (emitted control.execution who ⟨some submission⟩)), toOpen setup point⟩) := by
  have decoded : nativeDecodedState setup timeouts leaks (some (answered setup timeouts leaks
      control who ⟨some submission⟩)) = some point :=
    (congrArg (decodedPoint setup) ((reactive_respond_application timeouts) leaks
      control.execution who ⟨some submission⟩).1).trans turn.decoded
  have record : deliveryRecord setup timeouts leaks (some (answered setup timeouts leaks control
      who ⟨some submission⟩)) = ⟨some ((serviceRecord setup timeouts leaks control).respond who
        (emitted control.execution who ⟨some submission⟩)), toOpen setup point⟩ :=
    DeliveryRecord.ext (congrArg some (serviceRecord_respond ..))
      (congrArg (Option.bind · (toOpen setup)) decoded)
  have orderly : Orderly setup timeouts leaks
      (some (answered setup timeouts leaks control who ⟨some submission⟩)) :=
    (orderly_answered turn.orderly).mpr fun _ same => by
      cases same
      exact ⟨event, named, turn.own⟩
  rw [stand_of_played orderly (turn.state.trans decoded.symm), record]
  simp only [withSent, sentChoice?, turn.openPacket_submitted named, Option.map_some,
    Option.elim_some]
  rfl

end AtTurn

end Vegas
