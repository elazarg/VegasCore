module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Turns

@[expose] public section

/-! # The one-packet game delivers the program

The one-packet game of a compiled program is a delivery
(`GameTheory.Protocol.InformationModel.Delivery`) of the program (`Vegas.delivery`), whether players
may omit actions or not. A history stands for a program history and a delivery record
(`Vegas.place`), and a player at its turn keeps silent, or sends a choice of the program.

This file defines the delivery and proves what a player who is activated can do: the effect of
every way to act at a turn, and that every other response leaves the regular histories.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

section Definition

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} (O : ProgramOutline setup omits)
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

omit [Fintype Player] in
/-- The response of a player who sends a choice of the program in one of the ways. -/
def TurnAct.response {count : Nat} (way : TurnAct count) (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView)
    (choice : Option (OwnAction Player L)) : (application setup timeouts leaks).Action :=
  carrying setup timeouts leaks who past view
    (way.number (turnKey setup timeouts leaks who past view)) choice

open Classical in
/-- **The one-packet game as a delivery of the program.** -/
def delivery : Delivery (setup.offeredModel omits)
    (onePacketInformation setup timeouts leaks bounds horizon scheduler) where
  toOutline := O.outline
  Record := DeliveryRecord setup timeouts leaks
  Key := Option (TurnKey setup timeouts leaks)
  Way := TurnAct bounds.candidateCount
  place := place O
  Fits x d := ∃ reached, ¬ O.outline.skips reached ∧ shown setup reached.state = d.shown ∧
    if d.Sent then O.Moves reached x else reached = x
  turn := DeliveryRecord.turn
  late := DeliveryRecord.late
  waited := DeliveryRecord.waited
  passage := DeliveryRecord.passage O horizon scheduler
  kept d _ := d.kept
  sent d way _ := d.sent way
  keyOf := DeliveryRecord.key
  before key := key.elim [] TurnKey.before
  prompt key := key.bind fun key => if key.Again then none else some .send
  key who info := info.map fun data => turnKey setup timeouts leaks who data.1 data.2
  view := projectView setup timeouts leaks
  omission := O.omission
  silence who info := responseChoice setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler who info ⟨none⟩
  play who info way choice := responseChoice setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler who info
      (info.elim ⟨none⟩ fun data => way.response timeouts leaks who data.1 data.2 choice.1)

instance : Finite (delivery O timeouts leaks bounds horizon scheduler).Way :=
  inferInstanceAs (Finite (TurnAct bounds.candidateCount))

end Definition

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control}
  {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
  {who : Player} {d : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery O timeouts leaks bounds horizon scheduler
local notation "Past" => control.execution.logs who
local notation "View" => control.execution.observe (application setup timeouts leaks) who
local notation "Knows" => turnKey setup timeouts leaks who Past View
local notation "Recorded" => deliveryRecord setup timeouts leaks (some control)
local notation "Menu" => bounds.onePacketActions timeouts leaks who Past View

/-- A history that stands somewhere is empty, or stands with a service record. -/
theorem place_cases (placed : (D).place h = some (y, d)) :
    (h.state = none ∧ y = (setup.offeredProtocol omits).initHistory ∧ d = ⟨none, none⟩) ∨
      ∃ control x point, Stands O h control x point y ∧
        d = deliveryRecord setup timeouts leaks (some control) := by
  cases current : h.state with
  | some control =>
      obtain ⟨same, x, point, stands⟩ := place_eq_some current placed
      exact Or.inr ⟨control, x, point, stands, same⟩
  | none =>
      have found := ExecutionProtocol.History.read_of_readAll placed
      rw [current, stand_none] at found
      cases found
      exact Or.inl ⟨rfl, rfl, rfl⟩

/-- **The record shows whose turn it is.** -/
theorem atTurn_of_turn (placed : (D).place h = some (y, d)) (turn : d.turn = some who) :
    ∃ control point event, AtTurn O h control y point who event ∧
      d = deliveryRecord setup timeouts leaks (some control) := by
  classical
  rcases place_cases placed with ⟨_, _, rfl⟩ | ⟨control, x, point, stands, rfl⟩
  · cases turn
  · change (if _ then _ else _) = _ at turn
    split at turn
    · cases turn
    · rename_i unsent
      obtain ⟨acting, own⟩ := Option.filter_eq_some_iff.mp turn
      obtain ⟨event, own⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true own)
      have unsent : openPacket control.execution.network.inputs
        control.execution.application.publicView = none := Option.not_isSome_iff_eq_none.mp unsent
      obtain rfl := Stands.eq_of_unsent stands.sent unsent
      exact ⟨control, point, event, ⟨stands, acting, own, unsent⟩, rfl⟩

namespace Ends

variable (ends : Ends h control)
include ends

/-- What a player who is activated sees. -/
theorem info (acting : control.actor = some who) :
    (N).infoOf who h.trace = some (Past, View) := by
  refine ((bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon scheduler
    who h.trace).trans ?_
  rw [ends.current]
  exact ite_eq_left acting

/-- A player who is not activated sees nothing. -/
theorem info_of_idle (idle : control.actor ≠ some who) : (N).infoOf who h.trace = none := by
  refine ((bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon scheduler
    who h.trace).trans ?_
  rw [ends.current]
  exact ite_eq_right idle

theorem terminal_iff : (E).terminal h.state ↔ control.remaining = 0 ∧ control.actor = none := by
  rw [ends.current]
  rfl

theorem active_iff : (E).active h.state who ↔ control.actor = some who := by
  rw [ends.current]
  rfl

/-- While a player is activated, the game is running. -/
theorem running (acting : control.actor = some who) : ¬ (E).terminal h.state := fun over =>
  absurd ((ends.terminal_iff.mp over).2.symm.trans acting) (by simp)

/-- Nobody else can move. -/
theorem alone (acting : control.actor = some who) (other : Player)
    (active : (E).active h.state other) : other = who :=
  Option.some.inj ((ends.active_iff.mp active).symm.trans acting)

end Ends

/-- The place after an offered response. -/
theorem Stands.follow_action (stands : Stands O h control x point y)
    (acting : control.actor = some who)
    {action : (application setup timeouts leaks).Action} (member : action ∈ Menu) :
    (h.follow ((E).singletonJoint who (some action))).map (D).place =
      PMF.pure (stand O
        (some (answered setup timeouts leaks control who action))) :=
  stands.follow_response acting ((N).legal_singletonJoint (stands.running acting)
      (stands.alone acting) ⟨some action, stands.info acting ▸ ⟨_, member, rfl⟩⟩)
    ((E).singletonJoint_self who _)

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn O h control x point who event)
include turn

theorem turn_eq : (Recorded).turn = some who := by
  classical
  refine (ite_eq_right ?_).trans (Option.filter_eq_some_iff.mpr ⟨turn.acting, ?_⟩)
  · exact Option.not_isSome_iff_eq_none.mpr turn.unsent
  · exact decide_eq_true (Option.isSome_iff_exists.mpr ⟨event, turn.own⟩)

/-- It sees what the player sees in the program. -/
theorem view_eq : projectView setup timeouts leaks who (some (Past, View)) =
    setup.protocolObserve who x.state :=
  (projectView_of_infoOf h (turn.info turn.acting)).trans
    (congrArg (setup.protocolObserve who) (turn.played.trans (congrArg _ turn.current.symm)).symm)

theorem not_sent : ¬ (serviceRecord setup timeouts leaks control).Sent :=
  Option.not_isSome_iff_eq_none.mpr turn.unsent

/-- What the record says that the player knows. -/
theorem key_of : (Recorded).key = some Knows := by
  rw [turn.record]
  change control.actor.map _ = _
  rw [turn.acting, ← turn.toOpen_eq]
  rfl

theorem key_eq : (D).key who (some (Past, View)) = (Recorded).key := turn.key_of.symm

/-- At a first opportunity the player is to send, the way an honest player does. -/
theorem prompt_of_first (first : ¬ (Knows).Again) :
    (D).prompt ((D).keyOf (Recorded)) = some .send :=
  (congrArg (D).prompt turn.key_of).trans (ite_eq_right first)

theorem prompt_of_again (again : (Knows).Again) :
    (D).prompt ((D).keyOf (Recorded)) =
      none :=
  (congrArg (D).prompt turn.key_of).trans (ite_eq_left again)

/-- What a response does to the record. -/
theorem respond_of (packet : TurnKey setup timeouts leaks →
      Option (WitnessedPacket setup.informationGraph)) :
    (Recorded).respond packet = ⟨some ((serviceRecord setup timeouts leaks control).respond who
      (packet (Knows))), toOpen setup point⟩ := by
  rw [DeliveryRecord.respond, turn.key_of, turn.record]
  rfl

/-- The candidate that a number means is within the bounds. -/
theorem slot_lt (capacity : ∀ who, bindingEventCount setup.informationGraph who <
      bounds.candidateCount) {number : Nat}
    (within : number < bounds.candidateCount ∨ number = (Knows).canonicalSlot) :
    (Knows).slot number < bounds.candidateCount := by
  have canonical : (Knows).canonicalSlot < bounds.candidateCount := by
    obtain ⟨serial, selected⟩ := onePacket_canonicalFreshSlot_exists turn.trace who
    rw [turn.canonicalSlot_eq selected]
    exact lt_of_le_of_lt (canonicalFreshSlot_le_bindingEvents bounds turn.trace who selected)
      (capacity who)
  unfold TurnKey.slot
  split
  · exact canonical
  · exact within.elim id fun same => same ▸ canonical

/-- A choice that is not the omission does something. -/
theorem sends_of_ne {choice : (setup.offeredModel omits).Choice who
      (projectView setup timeouts leaks who (some (Past, View)))}
    (different : (D).omission who _ ≠ some choice) : ∀ action ∈ choice.1, action.sent ≠ none := by
  refine fun action chosen fails => different ((O.omission_iff (x := x) ?_
    ((setup.offered_info who x.trace).trans turn.view_eq.symm) choice).mpr ⟨action, chosen, fails⟩)
  rw [turn.state]
  exact turn.acts

/-- **Sending a choice** moves the program by it, and records the packet. -/
theorem sends (covers : bounds.CoversOutputValues) {choice : Option (OwnAction Player L)}
    (offered : choice ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state))
    (sends : ∀ action ∈ choice, action.sent ≠ none)
    {number : Nat} (within : (Knows).slot number < bounds.candidateCount) :
    (h.follow ((E).singletonJoint who
        (some (carrying setup timeouts leaks who Past View number choice)))).map (D).place =
      (O.outline.advance x ((setup.offeredProtocol omits).singletonJoint who choice)).map
        fun y => some (y, ⟨some ((serviceRecord setup timeouts leaks control).respond who
          ((Knows).packet number)), toOpen setup point⟩) := by
  obtain ⟨member, submission, sent, named, content, -, packet⟩ := turn.carries covers offered
    sends within
  obtain ⟨y, moved, law⟩ := ahead?_of_offered (O := O) turn.state turn.acts offered
  rw [turn.follow_action turn.acting member, sent, turn.submitted named, content, packet, moved,
    law, PMF.pure_map]
  rfl

omit turn in
/-- Keeping silent is an answer without a packet. -/
theorem silence_eq : ((D).silence who (some (Past, View))).1 = some ⟨none⟩ :=
  congrArg Subtype.val (dite_eq_left (bounds.silence_onePacket timeouts leaks who Past View))

omit turn in
/-- The choice that sends an offered response is that response. -/
theorem play_eq (way : TurnAct bounds.candidateCount)
    (choice : (setup.offeredModel omits).Choice who
      (projectView setup timeouts leaks who (some (Past, View))))
    (member : way.response timeouts leaks who Past View choice.1 ∈ Menu) :
    ((D).play who (some (Past, View)) way choice).1 =
      some (way.response timeouts leaks who Past View choice.1) :=
  congrArg Subtype.val (dite_eq_left member)

/-- **The effect of a way to act.** -/
theorem plays (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (way : TurnAct bounds.candidateCount)
    (choice : (setup.offeredModel omits).Choice who
      (projectView setup timeouts leaks who ((N).infoOf who h.trace)))
    (different : (D).omission who _ ≠ some choice) :
    (h.follow ((E).singletonJoint who ((D).play who _ way choice).1)).map (D).place =
      (O.outline.advance x ((setup.offeredProtocol omits).singletonJoint who choice.1)).map
        fun y => some (y, (Recorded).sent way) := by
  revert choice
  rw [turn.info turn.acting]
  intro choice different
  have sends := turn.sends_of_ne different
  have offered : choice.1 ∈ (setup.offeredModel omits).menu who
      (setup.protocolObserve who x.state) := turn.view_eq ▸ choice.2
  have within := turn.slot_lt capacity (way.number_within (Knows))
  have member := (turn.carries covers offered sends within).1
  rw [play_eq way choice member]
  refine (turn.sends covers offered sends within).trans
    (congrArg (PMF.map · _) (funext fun y => ?_))
  rw [DeliveryRecord.sent, turn.respond_of]

/-- **Silence leaves the program where it is.** -/
theorem silence : (h.follow ((E).singletonJoint who ((D).silence who
      ((N).infoOf who h.trace)).1)).map (D).place =
    PMF.pure (some (x, (Recorded).kept)) := by
  rw [turn.info turn.acting, silence_eq]
  refine (turn.follow_action turn.acting
    (bounds.silence_onePacket timeouts leaks who Past View)).trans ?_
  rw [turn.toStands.silent rfl, DeliveryRecord.kept, turn.respond_of]

/-- The passages of silence and of sending. -/
theorem act_cases (o : Option (TurnAct bounds.candidateCount)) :
    (o = none ∧ (D).act (Recorded) o =
        stayAt ((serviceRecord setup timeouts leaks control).respond who none)
          (toOpen setup point)) ∨
      ∃ number, (number < bounds.candidateCount ∨ number = (Knows).canonicalSlot) ∧
        (D).act (Recorded) o = .moves fun _ =>
          ⟨some ((serviceRecord setup timeouts leaks control).respond who
            ((Knows).packet number)), toOpen setup point⟩ := by
  cases o with
  | none => exact .inl ⟨rfl, congrArg Passage.stays (funext fun _ => turn.respond_of _)⟩
  | some way => exact .inr ⟨way.number (Knows), way.number_within _,
      congrArg Passage.moves (funext fun _ => turn.respond_of _)⟩

/-- **Everything else leaves the regular histories.** -/
theorem strays (positive : 0 < bounds.candidateCount)
    (choice : (N).Choice who ((N).infoOf who h.trace)) (stray : (D).Stray who _ choice) :
    ∀ later ∈ (h.follow ((E).singletonJoint who choice.1)).support, (D).place later = none := by
  revert choice
  rw [turn.info turn.acting]
  rintro ⟨_, action, member, rfl⟩ stray
  have played : ∀ (way : TurnAct bounds.candidateCount) (carried : Option (OwnAction Player L)),
      carried ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state) →
        (∀ action ∈ carried, action.sent ≠ none) →
        way.response timeouts leaks who Past View carried ≠ action := by
    rintro way carried offered sends rfl
    refine stray.2 ⟨h, x, _, ⟨turn.placed, turn.turn_eq⟩, turn.info turn.acting⟩ way
      ⟨carried, (congrArg ((setup.offeredModel omits).menu who) turn.view_eq).symm ▸ offered⟩
      (fun same => ?_) (Subtype.ext (play_eq way _ member))
    obtain ⟨action, chosen, fails⟩ := (O.omission_iff (x := x) (by
      rw [turn.state]
      exact turn.acts) ((setup.offered_info who x.trace).trans turn.view_eq.symm) _).mp same
    exact sends action chosen fails
  suffices after : (h.follow ((E).singletonJoint who (some action))).map (D).place =
      PMF.pure none from fun later reached => (PMF.mem_support_pure_iff _ _).mp
        (after ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨later, reached, rfl⟩)
  rw [turn.follow_action turn.acting member]
  obtain ⟨_ | submission⟩ := action
  · exact (stray.1 (Subtype.ext silence_eq.symm)).elim
  · obtain ⟨other, at_, named, _⟩ := turn.atTurn_of_submits
      (turn.active turn.ready turn.owned) turn.acting member rfl
    obtain rfl := Option.some.inj (at_.own.symm.trans turn.own)
    rw [turn.submitted named]
    cases moved : ahead? O x (callContent setup (answered setup timeouts leaks control who
        ⟨some submission⟩).execution.application.bindingResult submission.call.packet) with
    | none => rfl
    | some y =>
        have offered := offered_of_ahead? turn.state turn.acts moved
        obtain ⟨number, within, sent⟩ := turn.carried positive member named rfl offered
        exact (played (.sendWith ⟨number, within⟩) _ offered (fun _ => sent_of_callContent)
          sent).elim

end AtTurn

/-- A player without a turn breaks the rules if it submits something. -/
theorem Stands.stray_of_idle (stands : Stands O h control x point y)
    (acting : control.actor = some who) (idle : (Recorded).turn = none)
    {action : (application setup timeouts leaks).Action} (member : action ∈ Menu)
    (sends : action.transmission ≠ none) :
    stand O (some (answered setup timeouts leaks control who action)) = none := by
  unfold stand
  split
  · rename_i orderly
    obtain ⟨submission, same⟩ := Option.ne_none_iff_exists'.mp sends
    obtain ⟨_, turn, _⟩ := stands.atTurn_of_submits (stands.active_of_orderly orderly sends) acting
      member same
    cases idle.symm.trans turn.turn_eq
  · rfl

end Vegas
