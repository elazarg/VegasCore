module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Protocol.StateHistory
public import Vegas.Game.OnePacket.Delivery.Record

@[expose] public section

/-! # Where a history of the one-packet game stands

A history of the one-packet game stands for a history of the program and a delivery record
(`Vegas.place`). The program history is the one that ends in the decoded point, moved ahead by the
choice in the packet for the event that is open, if one was submitted (`Vegas.withSent`). So the
program moves when a player sends, not when the contract accepts. The turns of players who have
failed are skipped, as the contract does it.

A history stands nowhere once somebody has sent something that the program does not offer, or has
sent something when it had no turn.

A step of the one-packet game changes the place in one of two ways. Most steps leave the
contract and the submitted packets alone (`Vegas.Undisturbed`), and then only the
service record changes. The others complete the open event, and then the completed event
takes the place of the packet (`Vegas.Replayed.completes_ahead`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} (O : ProgramOutline setup omits)

section Program

variable {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
  {who : Player} {choice : Option (OwnAction Player L)}

open Classical in
/-- The program one choice of its acting player further, if it offers that choice. -/
def ahead? (x : (setup.offeredProtocol omits).History) (choice : Option (OwnAction Player L)) :
    Option (setup.offeredProtocol omits).History :=
  if legal : (setup.offeredProtocol omits).Legal x.state (actingJoint setup x.state choice) then
    some (O.outline.settle ⟨_, x.trace.extend _ legal
      ((setup.offeredProtocol omits).step x.state ⟨_, legal⟩).support_nonempty.choose_spec⟩)
  else none

variable {O}

theorem ahead?_eq_some (moved : ahead? O x choice = some y) :
    ∃ (legal : (setup.offeredProtocol omits).Legal x.state (actingJoint setup x.state choice))
      (target : setup.ProtocolState)
      (reached : target ∈ ((setup.offeredProtocol omits).step x.state ⟨_, legal⟩).support),
        O.outline.settle (x.extend legal reached) = y := by
  unfold ahead? at moved
  split at moved
  · rename_i legal
    cases moved
    exact ⟨legal, _, _, rfl⟩
  · cases moved

theorem ahead?_isSome
    (legal : (setup.offeredProtocol omits).Legal x.state (actingJoint setup x.state choice)) :
    (ahead? O x choice).isSome := by
  unfold ahead?
  rw [dite_eq_left legal]
  rfl

/-- Where a player acts, a choice leads to one state. -/
theorem offeredStep_unique (current : x.state = some point)
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    {joint : {joint // (setup.offeredProtocol omits).Legal x.state joint}}
    {first second : setup.ProtocolState}
    (left : first ∈ ((setup.offeredProtocol omits).step x.state joint).support)
    (right : second ∈ ((setup.offeredProtocol omits).step x.state joint).support) :
    first = second := by
  obtain ⟨state, trace⟩ := x
  change state = some point at current
  subst current
  obtain ⟨target, only⟩ := ProtocolState.step_eq_pure_of_actor who who setup.program point
    joint.1 acting
  have law : (setup.offeredProtocol omits).step (some point) joint = PMF.pure (some target) := by
    change (ProtocolState.step setup.program point joint.1).map some = _
    rw [only, PMF.pure_map]
  have only' : ∀ {state}, state ∈ ((setup.offeredProtocol omits).step (some point) joint).support →
      state = some target := fun member =>
    (PMF.mem_support_pure_iff _ _).mp (law ▸ member)
  exact (only' left).trans (only' right).symm

/-- Where a player acts, moving ahead by a choice passes the state that the choice leads to. -/
theorem ahead?_state {next : ProtocolState setup.program} (current : x.state = some point)
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    (moved : ahead? O x choice = some y)
    (reached : next ∈ (ProtocolState.step setup.program point fun _ => choice).support) :
    ∃ first : (setup.offeredProtocol omits).History, first.state = some next ∧
      O.outline.settle first = y := by
  obtain ⟨legal, _, member, same⟩ := ahead?_eq_some moved
  refine ⟨_, offeredStep_unique current acting member ?_, same⟩
  change _ ∈ (setup.protocolStep x.state (actingJoint setup x.state choice)).support
  rw [current, protocolStep_actingJoint]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩

/-- Where a player acts, moving ahead by an offered choice is what the program does. -/
theorem ahead?_of_offered (current : x.state = some point)
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    (offered : choice ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state)) :
    ∃ y, ahead? O x choice = some y ∧
      O.outline.advance x ((setup.offeredProtocol omits).singletonJoint who choice) =
        PMF.pure y := by
  have others : ∀ other, ProtocolView.actor other setup.program
      (ProtocolState.observe other _ point) = some other → other = who := fun other acts => by
    rw [ProtocolState.actor_observe setup.program point other who, acting] at acts
    exact (Option.some.inj acts).symm
  have joint : actingJoint setup x.state choice =
      (setup.offeredProtocol omits).singletonJoint who choice := by
    rw [current]
    funext other
    change ite _ _ _ = _
    by_cases same : other = who
    · subst same
      exact (ite_eq_left acting).trans
        ((setup.offeredProtocol omits).singletonJoint_self other choice).symm
    · exact (ite_eq_right fun acts => same (others other acts)).trans
        ((setup.offeredProtocol omits).singletonJoint_of_ne who choice same).symm
  have legal : (setup.offeredProtocol omits).Legal x.state
      ((setup.offeredProtocol omits).singletonJoint who choice) := by
    refine (setup.offeredModel omits).legal_singletonJoint (h := x) ?_ ?_
      ⟨choice, setup.offered_info who x.trace ▸ offered⟩
    · rw [current]
      exact ProtocolState.not_terminal_of_actor _ _ _ _ acting
    · rw [current]
      exact others
  obtain ⟨y, moved⟩ := Option.isSome_iff_exists.mp (ahead?_isSome (O := O) (joint ▸ legal))
  refine ⟨y, moved, ?_⟩
  obtain ⟨legal', target, reached, same⟩ := ahead?_eq_some moved
  rw [← joint, Outline.advance, x.follow_map_eq legal' _ (fun _ => y) fun _ other =>
    (congrArg O.outline.settle (History.extend_congr legal'
      (offeredStep_unique current acting other reached))).trans same]
  exact PMF.map_const _ _

/-- A choice that moves the program ahead is offered to the player who acts. -/
theorem offered_of_ahead? (current : x.state = some point)
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    (moved : ahead? O x choice = some y) :
    choice ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state) := by
  obtain ⟨legal, _, _, _⟩ := ahead?_eq_some moved
  have own := (setup.offeredProtocol omits).legalOption_of_legal legal who
  have same : actingJoint setup x.state choice who = choice := by
    rw [current]
    exact ite_eq_left acting
  rw [same] at own
  exact setup.offered_info who x.trace ▸
    ((setup.offeredModel omits).menu_adequate who x.trace choice).mpr own

/-- Nobody leaves by a choice that does something. -/
theorem moves_of_ahead? (sends : ∀ action ∈ choice, action.sent ≠ none)
    (moved : ahead? O x choice = some y) : O.Moves x y := by
  obtain ⟨legal, _, reached, rfl⟩ := ahead?_eq_some moved
  refine ⟨⟨_, x.extend_ne_initHistory legal reached, rfl, rfl⟩, fun who gone => ?_⟩
  rw [O.out_settle] at gone
  refine (O.failed_step legal reached gone).resolve_right ?_
  rintro ⟨action, chosen, fails⟩
  refine sends action ?_ fails
  cases here : x.state with
  | none => rw [here] at chosen; cases chosen
  | some point =>
      rw [here] at chosen
      change ite _ _ _ = _ at chosen
      split_ifs at chosen
      exact chosen

end Program

section Content

variable (setup)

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

variable {setup}

/-- A call never omits an action. -/
theorem sent_of_callContent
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

end Content

section Native

variable {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- The choice in the packet submitted for the open event. The outer `none` says that
no such packet was submitted. -/
def sentChoice? (control : (application setup timeouts leaks).Control) :
    Option (Option (OwnAction Player L)) :=
  (openPacket control.execution.network.inputs control.execution.application.publicView).map
    fun message =>
      callContent setup control.execution.application.bindingResult message.payload.call

/-- The program history after the choice already sent for the open event, if the
program offers that choice. -/
def withSent (x : (setup.offeredProtocol omits).History) :
    (application setup timeouts leaks).ProtocolState → Option (setup.offeredProtocol omits).History
  | none => some x
  | some control => (sentChoice? control).elim (some x) (ahead? O x)

variable (setup timeouts leaks) in
/-- Every packet was sent at a turn of its sender, for the event that was open. -/
def Orderly (state : (application setup timeouts leaks).ProtocolState) : Prop :=
  ∀ r ∈ (deliveryRecord setup timeouts leaks state).service, ∀ who, ∀ turn ∈ r.turns who,
    ∀ message, turn.2 = some message → ∃ event,
      message.payload.call.event? setup.informationGraph = some event ∧
        turn.1.1.ownTurn? who = some event

open Classical in
/-- **Where a state of the one-packet game stands**: the program history it has played, with the
choice already sent for the open event, and its delivery record. -/
def stand (state : (application setup timeouts leaks).ProtocolState) :
    Option ((setup.offeredProtocol omits).History × DeliveryRecord setup timeouts leaks) :=
  if Orderly setup timeouts leaks state then
    (((setup.offeredProtocol omits).historyAt? (nativeDecodedState setup timeouts leaks state)).bind
      fun x => withSent O x state).map fun y => (y, deliveryRecord setup timeouts leaks state)
  else none

variable {O}

/-- The place of a state, given the program history that it has played. -/
theorem stand_of_played {state : (application setup timeouts leaks).ProtocolState}
    (orderly : Orderly setup timeouts leaks state) {x : (setup.offeredProtocol omits).History}
    (played : x.state = nativeDecodedState setup timeouts leaks state) :
    stand O state = (withSent O x state).map fun y =>
      (y, deliveryRecord setup timeouts leaks state) := by
  rw [stand, ite_eq_left orderly, (historyAt?_eq_some setup.offered_state_injective).mpr played,
    Option.bind_some]

/-- Before the start, the program is at its start. -/
theorem stand_none : stand (timeouts := timeouts) (leaks := leaks) O none =
    some ((setup.offeredProtocol omits).initHistory, ⟨none, none⟩) :=
  stand_of_played (by rintro _ ⟨⟩) rfl

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

variable (O) in
/-- **Where a history stands.** It depends on the last state only, as long as nobody broke the rules
before. -/
def place (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History) :
    Option ((setup.offeredProtocol omits).History × DeliveryRecord setup timeouts leaks) :=
  h.readAll (stand O)

/-- The history ends in the control state. -/
structure Ends (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control) : Prop where
  current : h.state = some control

/-- The completed events of a history are those of a program history, every packet was sent at a
turn, and every player that has not failed can open what it committed. -/
structure Replayed (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control)
    (x : (setup.offeredProtocol omits).History) (point : ProtocolState setup.program) : Prop
    extends Ends h control where
  state : x.state = some point
  decoded : decodedPoint setup control.execution.application.config = some point
  sound : ProtocolState.Sound setup.program point
  orderly : Orderly setup timeouts leaks (some control)

variable {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program}

theorem Replayed.played (stands : Replayed h control x point) :
    x.state = nativeDecodedState setup timeouts leaks (some control) :=
  stands.state.trans stands.decoded.symm

/-- The delivery record of a history, given the program point that the contract has reached. -/
theorem Replayed.record (stands : Replayed h control x point) :
    deliveryRecord setup timeouts leaks (some control) =
      ⟨some (serviceRecord setup timeouts leaks control), toOpen setup point⟩ :=
  DeliveryRecord.ext rfl (congrArg (Option.bind · (toOpen setup)) stands.decoded)

include O in
theorem replayed_of_played (current : h.state = some control)
    (orderly : Orderly setup timeouts leaks (some control))
    (played : x.state = nativeDecodedState setup timeouts leaks (some control)) :
    ∃ point, Replayed h control x point := by
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler h.trace control current
  have decoded := decodedPoint_eq residual
  exact ⟨_, ⟨current⟩, played.trans decoded, decoded, O.sound (played.trans decoded), orderly⟩

omit [Fintype Player] in
/-- What a step leaves in place when no event completes and no packet is submitted. -/
structure Undisturbed (before after : (application setup timeouts leaks).Control) : Prop where
  config : after.execution.application.config = before.execution.application.config
  candidates : after.execution.application.candidates = before.execution.application.candidates
  inputs : after.execution.network.inputs = before.execution.network.inputs

omit [Fintype Player] in
theorem Undisturbed.sentChoice?_eq {before after : (application setup timeouts leaks).Control}
    (same : Undisturbed before after) : sentChoice? after = sentChoice? before := by
  unfold sentChoice?
  rw [same.inputs, openPacket_congr (second := before.execution.application.publicView) (by
    change after.execution.application.config.history.map _ = _
    rw [same.config]
    rfl)]
  congr 1
  funext message
  refine congrArg (callContent setup · _) (funext fun handle => funext fun payload => ?_)
  simp only [State.bindingResult, same.candidates]

/-- **An undisturbed step** keeps the program history, and only the service record changes. -/
theorem Replayed.stand_undisturbed (stands : Replayed h control x point)
    {y : (setup.offeredProtocol omits).History} (sent : withSent O x (some control) = some y)
    {after : (application setup timeouts leaks).Control} (same : Undisturbed control after)
    (orderly : Orderly setup timeouts leaks (some after)) :
    stand O (some after) =
      some (y, ⟨some (serviceRecord setup timeouts leaks after), toOpen setup point⟩) := by
  have decoded : nativeDecodedState setup timeouts leaks (some after) = some point :=
    (congrArg (decodedPoint setup) same.config).trans stands.decoded
  rw [stand_of_played orderly (stands.state.trans decoded.symm), withSent, same.sentChoice?_eq]
  rw [withSent] at sent
  rw [sent, Option.map_some]
  exact congrArg (fun point => some (y, DeliveryRecord.mk _ (Option.bind point (toOpen setup))))
    decoded

end Native

end Vegas
