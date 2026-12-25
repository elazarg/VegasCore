module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Protocol.SingleStep
public import Vegas.Game.OnePacket.Delivery.Record

@[expose] public section

/-! # Where a history of the one-packet game stands

A history of the one-packet game stands for a history of the intended game and a
delivery record (`Vegas.place`). The program history is the replay of the completed
events (`Vegas.intendedHistory?`), moved ahead by the choice in the packet for the
event that is open, if one was submitted (`Vegas.withSent`). So the program moves when a
player sends, not when the contract accepts.

A history stands nowhere once somebody has failed, or has sent something that the
intended game does not offer.

A step of the one-packet game changes the place in one of two ways. Most steps leave the
contract and the submitted packets alone (`Vegas.Undisturbed`), and then only the
service record changes. The others complete the open event, and then the completed event
takes the place of the packet (`Vegas.Replayed.advance_eq_ahead`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Program

variable (setup : Setup (Player := Player) (L := L))

open Classical in
/-- The program one choice of its acting player further, if the intended game offers
that choice. -/
def ahead? (x : setup.intendedProtocol.History) (choice : Option (OwnAction Player L)) :
    Option setup.intendedProtocol.History :=
  if legal : setup.intendedProtocol.Legal x.state (actingJoint setup x.state choice) then
    some ⟨_, x.trace.extend _ legal
      (setup.intendedProtocol.step x.state ⟨_, legal⟩).support_nonempty.choose_spec⟩
  else none

variable {setup}

theorem ahead?_eq_some {x y : setup.intendedProtocol.History}
    {choice : Option (OwnAction Player L)} (moved : ahead? setup x choice = some y) :
    ∃ (legal : setup.intendedProtocol.Legal x.state (actingJoint setup x.state choice))
      (reached : y.state ∈ (setup.intendedProtocol.step x.state ⟨_, legal⟩).support),
        y = x.extend legal reached := by
  unfold ahead? at moved
  split at moved
  · rename_i legal
    cases moved
    exact ⟨legal, _, rfl⟩
  · cases moved

theorem ahead?_isSome {x : setup.intendedProtocol.History}
    {choice : Option (OwnAction Player L)}
    (legal : setup.intendedProtocol.Legal x.state (actingJoint setup x.state choice)) :
    (ahead? setup x choice).isSome := by
  unfold ahead?
  rw [dite_eq_left legal]
  rfl

/-- Where a player acts, a choice leads to one state. -/
theorem intendedStep_unique {x : setup.intendedProtocol.History} {point : ProtocolState _}
    (current : x.state = some point) {who : Player}
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    {joint : {joint // setup.intendedProtocol.Legal x.state joint}}
    {first second : setup.ProtocolState}
    (left : first ∈ (setup.intendedProtocol.step x.state joint).support)
    (right : second ∈ (setup.intendedProtocol.step x.state joint).support) : first = second := by
  obtain ⟨state, trace⟩ := x
  change state = some point at current
  subst current
  obtain ⟨target, only⟩ := ProtocolState.step_eq_pure_of_actor who who setup.program point
    joint.1 acting
  have law : setup.intendedProtocol.step (some point) joint = PMF.pure (some target) := by
    change (ProtocolState.step setup.program point joint.1).map some = _
    rw [only, PMF.pure_map]
  have only' : ∀ {state}, state ∈ (setup.intendedProtocol.step (some point) joint).support →
      state = some target := fun member =>
    (PMF.mem_support_pure_iff _ _).mp (law ▸ member)
  exact (only' left).trans (only' right).symm

/-- Where a player acts, moving ahead by an offered choice is what the intended game
does. -/
theorem ahead?_of_offered {x : setup.intendedProtocol.History} {point : ProtocolState _}
    (current : x.state = some point) {who : Player}
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    {choice : Option (OwnAction Player L)}
    (offered : choice ∈ setup.intendedModel.menu who (setup.protocolObserve who x.state)) :
    ∃ y, ahead? setup x choice = some y ∧
      x.follow (setup.intendedProtocol.singletonJoint who choice) = PMF.pure y := by
  have others : ∀ other, ProtocolView.actor other setup.program
      (ProtocolState.observe other _ point) = some other → other = who := fun other acts => by
    rw [ProtocolState.actor_observe setup.program point other who, acting] at acts
    exact (Option.some.inj acts).symm
  have joint : actingJoint setup x.state choice =
      setup.intendedProtocol.singletonJoint who choice := by
    rw [current]
    funext other
    change ite _ _ _ = _
    by_cases same : other = who
    · subst same
      exact (ite_eq_left acting).trans
        (setup.intendedProtocol.singletonJoint_self other choice).symm
    · exact (ite_eq_right fun acts => same (others other acts)).trans
        (setup.intendedProtocol.singletonJoint_of_ne who choice same).symm
  have legal : setup.intendedProtocol.Legal x.state
      (setup.intendedProtocol.singletonJoint who choice) := by
    refine setup.intendedModel.legal_singletonJoint (h := x) ?_ ?_
      ⟨choice, setup.intended_info who x.trace ▸ offered⟩
    · rw [current]
      exact ProtocolState.not_terminal_of_actor _ _ _ _ acting
    · rw [current]
      exact others
  obtain ⟨y, moved⟩ := Option.isSome_iff_exists.mp (ahead?_isSome (joint ▸ legal))
  refine ⟨y, moved, ?_⟩
  obtain ⟨legal', reached, same⟩ := ahead?_eq_some moved
  rw [← joint, ← PMF.map_id (x.follow _), x.follow_map_eq legal' id (fun _ => y) fun _ other =>
    (History.extend_congr legal' (intendedStep_unique current acting other reached)).trans
      same.symm]
  exact PMF.map_const _ _

/-- A choice that moves the program ahead is offered to the player who acts. -/
theorem offered_of_ahead? {x y : setup.intendedProtocol.History} {point : ProtocolState _}
    (current : x.state = some point) {who : Player}
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    {choice : Option (OwnAction Player L)} (moved : ahead? setup x choice = some y) :
    choice ∈ setup.intendedModel.menu who (setup.protocolObserve who x.state) := by
  obtain ⟨legal, _, _⟩ := ahead?_eq_some moved
  have own := setup.intendedProtocol.legalOption_of_legal legal who
  have same : actingJoint setup x.state choice who = choice := by
    rw [current]
    exact ite_eq_left acting
  rw [same] at own
  exact setup.intended_info who x.trace ▸
    (setup.intendedModel.menu_adequate who x.trace choice).mpr own

end Program

section Content

variable (setup : Setup (Player := Player) (L := L))

/-- **The content of a call** at a contract state: at a binding event, the
commitment of the value its handle binds there; at a resolve event, the
disclosure; nothing otherwise. -/
def callContent (state : EventGraphRuntime.State setup.informationGraph)
    (call : Payload setup.informationGraph) : Option (OwnAction Player L) :=
  match call with
  | .commitment event handle =>
      match nodeView setup.informationGraph event with
      | .bind _ payload outputEq _ =>
          decodeEventAction setup.program event
            (cast (congrArg EventGraph.EventField.Action outputEq.symm)
              (some (state.bindingResult handle payload)))
      | _ => none
  | .opening event _ _ =>
      match nodeView setup.informationGraph event with
      | .resolve _ _ _ _ outputEq _ =>
          decodeEventAction setup.program event
            (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      | _ => none
  | .malformed _ => none

end Content

section Native

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

variable {setup timeouts leaks} in
/-- The choice in the packet submitted for the open event. The outer `none` says that
no such packet was submitted. -/
def sentChoice? (control : (application setup timeouts leaks).Control) :
    Option (Option (OwnAction Player L)) :=
  (openPacket control.execution.network.inputs control.execution.application.publicView).map
    fun message => callContent setup control.execution.application message.payload.call

variable {setup} in
/-- The program history after the choice already sent for the open event, if the
intended game offers that choice. -/
def withSent (x : setup.intendedProtocol.History) :
    (application setup timeouts leaks).ProtocolState → Option setup.intendedProtocol.History
  | none => some x
  | some control => (sentChoice? control).elim (some x) (ahead? setup x)

/-- The place of a state of the one-packet game whose completed events replay to a
program history. -/
def stand (replay : Option setup.intendedProtocol.History)
    (state : (application setup timeouts leaks).ProtocolState) :
    Option (setup.intendedProtocol.History × DeliveryRecord setup timeouts leaks) :=
  (replay.bind fun x => withSent timeouts leaks x state).map fun y =>
    (y, .of (state.map (serviceRecord setup timeouts leaks)) y.state)

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

/-- **Where a history stands**: the program history it has played, with the choice
already sent for the open event, and its delivery record. -/
def place (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History) :
    Option (setup.intendedProtocol.History × DeliveryRecord setup timeouts leaks) :=
  stand setup timeouts leaks
    (intendedHistory? setup timeouts leaks bounds horizon scheduler h.trace) h.state

/-- The completed events of a history replay to a program history. -/
structure Replayed (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control) (x : setup.intendedProtocol.History)
    (point : ProtocolState setup.program) : Prop where
  current : h.state = some control
  replay : intendedHistory? setup timeouts leaks bounds horizon scheduler h.trace = some x
  state : x.state = some point
  decoded : decodedPoint setup control.execution.application.config = some point
  intended : ProtocolState.Intended setup.program point

variable {setup timeouts leaks bounds horizon scheduler}

theorem replayed_of_replay (wellFormed : setup.WellFormed)
    {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    {control : (application setup timeouts leaks).Control} {x : setup.intendedProtocol.History}
    (current : h.state = some control)
    (replay : intendedHistory? setup timeouts leaks bounds horizon scheduler h.trace = some x) :
    ∃ point, Replayed setup timeouts leaks bounds horizon scheduler h control x point := by
  have same := intendedHistory?_state h.trace replay
  rw [current] at same
  obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler h.trace control current
  have decoded := decodedPoint_eq residual
  exact ⟨_, current, replay, same.trans decoded, decoded,
    setup.intended_of_history wellFormed x.trace _ (same.trans decoded)⟩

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
  have results : after.execution.application.bindingResult =
      before.execution.application.bindingResult := by
    funext handle payload
    simp only [State.bindingResult, same.candidates]
  unfold callContent
  rw [results]

omit [Fintype Player] in
/-- **An undisturbed step** keeps the program history, and only the service record
changes. -/
theorem stand_undisturbed {before after : (application setup timeouts leaks).Control}
    (same : Undisturbed before after) (replay : Option setup.intendedProtocol.History) :
    stand setup timeouts leaks (replay.bind fun x =>
        advanceIntended? setup timeouts leaks x (some before) (some after)) (some after) =
      (replay.bind fun x => withSent timeouts leaks x (some before)).map fun y =>
        (y, .of (some (serviceRecord setup timeouts leaks after)) y.state) := by
  cases replay with
  | none => rfl
  | some x =>
      have still : advanceIntended? setup timeouts leaks x (some before) (some after) =
          some x := by
        simp only [advanceIntended?, same.config, List.drop_length]
      simp only [stand, Option.bind_some, still, withSent, same.sentChoice?_eq, Option.map_some]

omit [Fintype Player] in
/-- One completion moves the replay by the choice that was made. -/
theorem advanceIntended?_single {x : setup.intendedProtocol.History}
    {before after : (application setup timeouts leaks).Control}
    {completion : setup.informationGraph.Completion}
    (history : after.execution.application.config.history =
      before.execution.application.config.history ++ [completion]) :
    advanceIntended? setup timeouts leaks x (some before) (some after) =
      extendIntended? setup x
        (completion.decision.bind (decodeEventAction setup.program completion.event))
        (decodedPoint setup after.execution.application.config) := by
  simp only [advanceIntended?, history, List.drop_left]

omit [Fintype Player] in
/-- The replay extends a program history as the intended game does. -/
theorem extendIntended?_of_reached {x : setup.intendedProtocol.History}
    {choice : Option (OwnAction Player L)} {joint : Player → Option (OwnAction Player L)}
    (same : actingJoint setup x.state choice = joint)
    (legal : setup.intendedProtocol.Legal x.state joint) {target : setup.ProtocolState}
    (reached : target ∈ (setup.intendedProtocol.step x.state ⟨joint, legal⟩).support) :
    extendIntended? setup x choice target = some (x.extend legal reached) := by
  subst same
  unfold extendIntended?
  rw [dite_eq_left legal, dite_eq_left reached]
  rfl

omit [Fintype Player] in
/-- Extending by a choice to a state that the choice reaches is moving ahead by it. -/
theorem extendIntended?_eq_ahead {x : setup.intendedProtocol.History}
    {choice : Option (OwnAction Player L)} {point next : ProtocolState setup.program}
    (current : x.state = some point) {who : Player}
    (acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) = some who)
    (reached : next ∈ (ProtocolState.step setup.program point fun _ => choice).support) :
    extendIntended? setup x choice (some next) = ahead? setup x choice := by
  have stepped : (some next : setup.ProtocolState) ∈
      (setup.protocolStep (some point) (actingJoint setup (some point) choice)).support := by
    rw [protocolStep_actingJoint]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩
  unfold extendIntended? ahead?
  by_cases legal : setup.intendedProtocol.Legal x.state (actingJoint setup x.state choice)
  · have member : (some next : setup.ProtocolState) ∈
        (setup.intendedProtocol.step x.state ⟨_, legal⟩).support := by
      change _ ∈ (setup.protocolStep x.state (actingJoint setup x.state choice)).support
      rw [current]
      exact stepped
    rw [dite_eq_left legal, dite_eq_left legal, dite_eq_left member]
    exact congrArg some (History.extend_congr legal (intendedStep_unique current acting member
      (setup.intendedProtocol.step x.state ⟨_, legal⟩).support_nonempty.choose_spec))
  · rw [dite_eq_right legal, dite_eq_right legal]

end Native

end Vegas
