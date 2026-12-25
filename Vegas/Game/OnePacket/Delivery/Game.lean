module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Turns

@[expose] public section

/-! # The one-packet game delivers the intended game

The one-packet game of a compiled program is a delivery
(`GameTheory.Protocol.InformationModel.Delivery`) of the intended game of the program
(`Vegas.delivery`). A history stands for a program history and a delivery record
(`Vegas.place`), and a player at its turn keeps silent, or sends a choice of the program.

This file defines the delivery and proves what happens at a player's turn: the effect of
every way to act, and that every other response leaves the regular histories.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

section Definition

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

omit [Fintype Player] in
open Classical in
/-- What the program shows at the states that look like this to the player. At its own
turn a player knows it (`Vegas.shown_eq_of_observe`). -/
def shownTo (who : Player) (view : setup.ProtocolView who) : Option (Shown setup) :=
  if seen : ∃ state, setup.protocolObserve who state = view then
    shown setup False seen.choose else none

omit [Fintype Player] in
/-- The response of a player who sends a choice of the program in one of the ways. -/
def TurnAct.response {count : Nat} (way : TurnAct count) (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView)
    (choice : Option (OwnAction Player L)) : (application setup timeouts leaks).Action :=
  carrying setup timeouts leaks who past view
    (way.number (turnKey setup timeouts leaks who past view none)) choice

open Classical in
/-- **The one-packet game as a delivery of the intended game.** Everything matters of a history of
the program. No player omits its choice, and no player is asked who is out. -/
def delivery : Delivery setup.intendedModel
    (onePacketInformation setup timeouts leaks bounds horizon scheduler) where
  toOutline := .complete setup.intendedModel
  Record := DeliveryRecord setup timeouts leaks
  Key := Option (TurnKey setup timeouts leaks)
  Way := TurnAct bounds.candidateCount
  place := place setup timeouts leaks bounds horizon scheduler
  Fits x d := shown setup (∃ r ∈ d.service, r.Sent) x.state = d.shown
  turn := DeliveryRecord.turn
  late := DeliveryRecord.late
  bystander _ := none
  waited := DeliveryRecord.waited
  passage := DeliveryRecord.passage horizon scheduler
  kept := DeliveryRecord.kept
  sent := DeliveryRecord.sent
  keyOf := DeliveryRecord.key
  before key := key.elim [] TurnKey.before
  prompt key := key.bind fun key => if key.Again then none else some .send
  key who info := info.map fun data => turnKey setup timeouts leaks who data.1 data.2
    (shownTo setup who (projectView setup timeouts leaks who info))
  view := projectView setup timeouts leaks
  omission _ _ := none
  silence who info := responseChoice setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler who info ⟨none⟩
  play who info way choice := responseChoice setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler who info
      (info.elim ⟨none⟩ fun data => way.response setup timeouts leaks who data.1 data.2 choice.1)

instance : Finite (delivery setup timeouts leaks bounds horizon scheduler).Way :=
  inferInstanceAs (Finite (TurnAct bounds.candidateCount))

end Definition

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler
local notation "Past" => control.execution.logs who
local notation "View" => control.execution.observe (application setup timeouts leaks) who
local notation "Knows" => turnKey setup timeouts leaks who Past View
local notation "Menu" => bounds.onePacketActions timeouts leaks who Past View

/-- A history that stands somewhere is empty, or stands with a service record. -/
theorem place_cases (wellFormed : setup.WellFormed)
    (placed : (D).place h = some (y, d)) :
    (h.state = none ∧ y = setup.intendedProtocol.initHistory ∧ d = .of none none) ∨
      ∃ control x point, Stands setup timeouts leaks bounds horizon scheduler h control x point y ∧
        d = .of (some (serviceRecord setup timeouts leaks control)) y.state := by
  cases current : h.state with
  | some control =>
      obtain ⟨same, x, point, stands⟩ := place_eq_some wellFormed current placed
      exact Or.inr ⟨control, x, point, stands, same⟩
  | none =>
      have placed : place setup timeouts leaks bounds horizon scheduler h = some (y, d) := placed
      unfold place stand at placed
      obtain ⟨z, moved, same⟩ := Option.map_eq_some_iff.mp placed
      cases same
      obtain ⟨x, replay, sent⟩ := Option.bind_eq_some_iff.mp moved
      rw [current] at sent ⊢
      obtain rfl := Option.some.inj sent
      have before := intendedHistory?_state h.trace replay
      rw [current] at before
      have before : x.state = none := before
      exact Or.inl ⟨rfl, eq_initHistory_of_state before, by rw [before]; rfl⟩

theorem Stands.placed (stands : Stands setup timeouts leaks bounds horizon scheduler h control x
    point y) : (D).place h =
      some (y, .of (some (serviceRecord setup timeouts leaks control)) y.state) := by
  change stand setup timeouts leaks (intendedHistory? setup timeouts leaks bounds horizon scheduler
    h.trace) h.state = _
  unfold stand
  rw [stands.replay, stands.current, Option.bind_some, stands.sent]
  rfl

/-- **The record shows whose turn it is.** -/
theorem atTurn_of_turn (wellFormed : setup.WellFormed)
    (placed : (D).place h = some (y, d))
    (turn : d.turn = some who) : ∃ control point event,
      AtTurn setup timeouts leaks bounds horizon scheduler h control y point who event ∧
        d = .of (some (serviceRecord setup timeouts leaks control)) y.state := by
  classical
  rcases place_cases wellFormed placed with ⟨_, _, rfl⟩ | ⟨control, x, point, stands, rfl⟩
  · cases turn
  · change (if _ then _ else _) = _ at turn
    split at turn
    · cases turn
    · rename_i unsent
      obtain ⟨acting, own⟩ := Option.filter_eq_some_iff.mp turn
      obtain ⟨event, own⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true own)
      have unsent : openPacket control.execution.network.inputs
        control.execution.application.publicView = none := Option.not_isSome_iff_eq_none.mp unsent
      have at_ : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event :=
        ⟨stands.toReplayed, acting, own, unsent⟩
      obtain rfl : x = y := Option.some.inj (at_.stands.sent.symm.trans stands.sent)
      exact ⟨control, point, event, at_, rfl⟩

namespace Replayed

variable (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
include stands

/-- What a player who is activated sees. -/
theorem info (acting : control.actor = some who) :
    (N).infoOf who h.trace = some (Past, View) := by
  refine ((bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon scheduler
    who h.trace).trans ?_
  rw [stands.current]
  exact ite_eq_left acting

/-- A player who is not activated sees nothing. -/
theorem info_of_idle (idle : control.actor ≠ some who) : (N).infoOf who h.trace = none := by
  refine ((bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon scheduler
    who h.trace).trans ?_
  rw [stands.current]
  exact ite_eq_right idle

theorem terminal_iff : (E).terminal h.state ↔ control.remaining = 0 ∧ control.actor = none := by
  rw [stands.current]
  rfl

theorem active_iff : (E).active h.state who ↔ control.actor = some who := by
  rw [stands.current]
  rfl

/-- While a player is activated, the game is running. -/
theorem running (acting : control.actor = some who) : ¬ (E).terminal h.state := fun over =>
  absurd ((stands.terminal_iff.mp over).2.symm.trans acting) (by simp)

/-- Nobody else can move. -/
theorem alone (acting : control.actor = some who) (other : Player)
    (active : (E).active h.state other) : other = who :=
  Option.some.inj ((stands.active_iff.mp active).symm.trans acting)

/-- The place after an offered response. -/
theorem follow_action (acting : control.actor = some who)
    {action : (application setup timeouts leaks).Action} (member : action ∈ Menu) :
    (h.follow ((E).singletonJoint who (some action))).map (D).place =
      PMF.pure (stand setup timeouts leaks (advanceIntended? setup timeouts leaks x (some control)
          (some (answered setup timeouts leaks control who action)))
        (some (answered setup timeouts leaks control who action))) :=
  stands.follow_response acting ((N).legal_singletonJoint (stands.running acting)
      (stands.alone acting) ⟨some action, stands.info acting ▸ ⟨_, member, rfl⟩⟩)
    ((E).singletonJoint_self who _)

end Replayed

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event)
include turn

theorem turn_eq : (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control))
    x.state).turn = some who := by
  classical
  refine (ite_eq_right ?_).trans (Option.filter_eq_some_iff.mpr ⟨turn.acting, ?_⟩)
  · exact Option.not_isSome_iff_eq_none.mpr turn.unsent
  · exact decide_eq_true (Option.isSome_iff_exists.mpr ⟨event, turn.own⟩)

/-- It sees what the player sees in the program. -/
theorem view_eq : projectView setup timeouts leaks who (some (Past, View)) =
    setup.protocolObserve who x.state :=
  (intendedHistory?_infoOf h (turn.info turn.acting) turn.replay).symm.trans
    (setup.intended_info who x.trace)

/-- The player can see the value that it opens next. -/
theorem own_opens (field : setup.informationGraph.Field) (opens : OpensNext setup point field) :
    setup.informationGraph.fieldVisibleTo who field := by
  obtain ⟨next, position, resolves⟩ := opens
  obtain rfl : next = event := Fin.ext (Nat.add_right_cancel
    (position.trans (position_of_ready turn.ready turn.decoded).symm))
  cases node : nodeView setup.informationGraph next with
  | sample payload law outputEq codeEq | bind owner payload outputEq codeEq =>
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq] at resolves
      cases resolves
  | resolve owner payload binding checks outputEq codeEq =>
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq] at resolves
      obtain rfl := Option.some.inj resolves
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans turn.owned)
      unfold EventGraph.fieldVisibleTo
      rw [binding.layout_eq]
      rfl

/-- **The player knows what the program shows.** -/
theorem shown_of_observe {state : setup.ProtocolState}
    (same : setup.protocolObserve who state = setup.protocolObserve who x.state) :
    shown setup False state = shown setup False x.state := by
  revert same
  rw [turn.state]
  intro same
  cases state with
  | none => cases same
  | some other => exact (shown_eq_of_observe turn.own_opens (Option.some.inj same).symm).symm

theorem shownTo_eq : shownTo setup who (setup.protocolObserve who x.state) =
    shown setup False x.state := by
  have seen : ∃ state, setup.protocolObserve who state = setup.protocolObserve who x.state :=
    ⟨_, rfl⟩
  unfold shownTo
  rw [dite_eq_left seen]
  exact turn.shown_of_observe seen.choose_spec

omit turn in
omit [Fintype Player] in
theorem _root_.Vegas.DeliveryRecord.shown_of_unsent {r : ServiceRecord setup timeouts leaks}
    (unsent : ¬ r.Sent) (state : setup.ProtocolState) :
    (DeliveryRecord.of (some r) state).shown = shown setup False state :=
  (DeliveryRecord.shown_of r state).trans
    (congrArg (shown setup · state) (propext (iff_false_intro unsent)))

theorem not_sent : ¬ (serviceRecord setup timeouts leaks control).Sent :=
  Option.not_isSome_iff_eq_none.mpr turn.unsent

/-- What the record says that the player knows. -/
theorem key_of : (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control))
    x.state).key = some (Knows (shown setup False x.state)) := by
  change control.actor.map _ = _
  rw [turn.acting, DeliveryRecord.shown_of_unsent turn.not_sent]
  rfl

theorem key_eq : (D).key who (some (Past, View)) =
    (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control)) x.state).key := by
  rw [turn.key_of, ← turn.shownTo_eq, ← turn.view_eq]
  rfl

/-- At a first opportunity the player is to send, the way an honest player does. -/
theorem prompt_of_first (first : ¬ (Knows (shown setup False x.state)).Again) :
    (D).prompt ((D).keyOf (.of (some (serviceRecord setup timeouts leaks control)) x.state)) =
      some .send :=
  (congrArg (D).prompt turn.key_of).trans (ite_eq_right first)

theorem prompt_of_again (again : (Knows (shown setup False x.state)).Again) :
    (D).prompt ((D).keyOf (.of (some (serviceRecord setup timeouts leaks control)) x.state)) =
      none :=
  (congrArg (D).prompt turn.key_of).trans (ite_eq_left again)

/-- What a response does to the record. -/
theorem respond_of (packet : TurnKey setup timeouts leaks →
      Option (WitnessedPacket setup.informationGraph)) (y : setup.intendedProtocol.History) :
    (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control)) x.state).respond packet
      y = .of (some ((serviceRecord setup timeouts leaks control).respond who
        (packet (Knows (shown setup False x.state))))) y.state := by
  rw [DeliveryRecord.respond, turn.key_of]
  rfl

/-- The candidate that a number means is within the bounds. -/
theorem slot_lt (capacity : ∀ who, bindingEventCount setup.informationGraph who <
      bounds.candidateCount) {number : Nat}
    (within : number < bounds.candidateCount ∨ number = (Knows none).canonicalSlot) :
    (Knows none).slot number < bounds.candidateCount := by
  have canonical : (Knows none).canonicalSlot < bounds.candidateCount := by
    obtain ⟨serial, selected⟩ := onePacket_canonicalFreshSlot_exists turn.trace who
    rw [turn.canonicalSlot_eq selected]
    exact lt_of_le_of_lt (canonicalFreshSlot_le_bindingEvents bounds turn.trace who selected)
      (capacity who)
  unfold TurnKey.slot
  split
  · exact canonical
  · exact within.elim id fun same => same ▸ canonical

/-- **Sending a choice** moves the program by it, and records the packet. -/
theorem sends (covers : bounds.CoversOutputValues) {choice : Option (OwnAction Player L)}
    (offered : choice ∈ setup.intendedModel.menu who (setup.protocolObserve who x.state))
    {number : Nat} (within : (Knows none).slot number < bounds.candidateCount) :
    (h.follow ((E).singletonJoint who
        (some (carrying setup timeouts leaks who Past View number choice)))).map (D).place =
      (x.follow (setup.intendedProtocol.singletonJoint who choice)).map fun y =>
        some (y, .of (some ((serviceRecord setup timeouts leaks control).respond who
          ((Knows (shown setup False x.state)).packet number))) y.state) := by
  obtain ⟨member, submission, sent, named, content, packet⟩ := turn.carries covers offered within
  obtain ⟨y, moved, law⟩ := ahead?_of_offered turn.state turn.acts offered
  rw [turn.follow_action turn.acting member, sent, turn.submitted named, content, packet, moved,
    law, PMF.pure_map]
  rfl

omit turn in
/-- The choice that sends an offered response is that response. -/
theorem play_eq (way : TurnAct bounds.candidateCount) (choice : setup.intendedModel.Choice who
      (projectView setup timeouts leaks who (some (Past, View))))
    (member : way.response setup timeouts leaks who Past View choice.1 ∈ Menu) :
    ((D).play who (some (Past, View)) way choice).1 =
      some (way.response setup timeouts leaks who Past View choice.1) :=
  congrArg Subtype.val (dite_eq_left member)

/-- **The effect of a way to act.** -/
theorem plays (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (way : TurnAct bounds.candidateCount) (choice : setup.intendedModel.Choice who
      (projectView setup timeouts leaks who ((N).infoOf who h.trace))) :
    (h.follow ((E).singletonJoint who ((D).play who _ way choice).1)).map (D).place =
      (x.follow (setup.intendedProtocol.singletonJoint who choice.1)).map fun y => some (y,
        (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control)) x.state).sent way
          y) := by
  revert choice
  rw [turn.info turn.acting]
  intro choice
  have offered : choice.1 ∈ setup.intendedModel.menu who (setup.protocolObserve who x.state) :=
    turn.view_eq ▸ choice.2
  have within := turn.slot_lt capacity (way.number_within (Knows none))
  have member := (turn.carries covers offered within).1
  rw [play_eq way choice member]
  refine (turn.sends covers offered within).trans (congrArg (PMF.map · _) (funext fun y => ?_))
  rw [DeliveryRecord.sent, turn.respond_of]
  cases way <;> rfl

/-- **Silence leaves the program where it is.** -/
theorem silence : (h.follow ((E).singletonJoint who ((D).silence who
      ((N).infoOf who h.trace)).1)).map (D).place =
    PMF.pure (some (x, (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control))
      x.state).kept x)) := by
  have member := bounds.silence_onePacket timeouts leaks who Past View
  rw [turn.info turn.acting, show ((D).silence who (some (Past, View))).1 = some ⟨none⟩ from
    congrArg Subtype.val (dite_eq_left member)]
  refine (turn.follow_action turn.acting member).trans ?_
  rw [turn.stands.silent rfl, DeliveryRecord.kept, turn.respond_of]

/-- The passages of silence and of sending. -/
theorem act_cases (o : Option (TurnAct bounds.candidateCount)) :
    (o = none ∧ (D).act (.of (some (serviceRecord setup timeouts leaks control)) x.state) o =
        stayAt ((serviceRecord setup timeouts leaks control).respond who none)) ∨
      ∃ number, (number < bounds.candidateCount ∨ number = (Knows none).canonicalSlot) ∧
        (D).act (.of (some (serviceRecord setup timeouts leaks control)) x.state) o =
          moveTo fun _ => (serviceRecord setup timeouts leaks control).respond who
            ((Knows (shown setup False x.state)).packet number) := by
  cases o with
  | none => exact .inl ⟨rfl, congrArg Passage.stays (funext fun y => turn.respond_of _ y)⟩
  | some way =>
      exact .inr ⟨way.number (Knows none), way.number_within _,
        congrArg Passage.moves (funext fun y => (turn.respond_of _ y).trans (by cases way <;> rfl))⟩

/-- The intended game offers the player a choice. -/
theorem exists_offered : ∃ choice,
    choice ∈ setup.intendedModel.menu who (setup.protocolObserve who x.state) := by
  have going : ¬ setup.intendedProtocol.terminal x.state := by
    rw [turn.state]
    exact ProtocolState.not_terminal_of_actor _ _ _ _ turn.acts
  obtain ⟨joint, legal⟩ := setup.intendedProtocol.progress x.state going
  exact ⟨joint who, setup.intended_info who x.trace ▸
    (setup.intendedModel.menu_adequate who x.trace _).mpr
      (setup.intendedProtocol.legalOption_of_legal ⟨going, legal⟩ who)⟩

/-- **Everything else leaves the regular histories.** -/
theorem strays (positive : 0 < bounds.candidateCount)
    (choice : (N).Choice who ((N).infoOf who h.trace)) (stray : (D).Stray who _ choice) :
    ∀ later ∈ (h.follow ((E).singletonJoint who choice.1)).support, (D).place later = none := by
  revert choice
  rw [turn.info turn.acting]
  rintro ⟨_, action, member, rfl⟩ stray
  have played : ∀ (way : TurnAct bounds.candidateCount) (carried : Option (OwnAction Player L)),
      carried ∈ setup.intendedModel.menu who (setup.protocolObserve who x.state) →
        way.response setup timeouts leaks who Past View carried ≠ action := by
    rintro way carried offered rfl
    exact stray.2 ⟨h, x, _, ⟨turn.stands.placed, turn.turn_eq⟩, turn.info turn.acting⟩ way
      ⟨carried, (congrArg (setup.intendedModel.menu who) turn.view_eq).symm ▸ offered⟩ (by simp
        [delivery]) (Subtype.ext (play_eq way _ member))
  suffices after : (h.follow ((E).singletonJoint who (some action))).map (D).place =
      PMF.pure none from fun later reached => (PMF.mem_support_pure_iff _ _).mp
        (after ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨later, reached, rfl⟩)
  rw [turn.follow_action turn.acting member]
  obtain ⟨_ | submission⟩ := action
  · have silent : ((D).silence who (some (Past, View))).1 = some ⟨none⟩ :=
      congrArg Subtype.val (dite_eq_left member)
    exact (stray.1 (Subtype.ext silent.symm)).elim
  · obtain ⟨other, at_, named, _⟩ := turn.atTurn_of_submits turn.acting member rfl
    obtain rfl := Option.some.inj (at_.own.symm.trans turn.own)
    rw [turn.submitted named]
    cases moved : ahead? setup x (callContent setup (answered setup timeouts leaks control who
        ⟨some submission⟩).execution.application submission.call.packet) with
    | none => rfl
    | some y =>
        have offered := offered_of_ahead? turn.state turn.acts moved
        obtain ⟨number, within, sent⟩ := turn.carried positive member named rfl offered
        exact (played (.sendWith ⟨number, within⟩) _ offered sent).elim

end AtTurn

end Vegas
