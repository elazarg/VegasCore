module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Knowledge

@[expose] public section

/-! # The chances that a player let pass

The record lists the chances at which the player that is late has kept silent
(`Vegas.DeliveryRecord.waited`). The list starts with a first chance
(`Vegas.delivery_began`), silence at a turn adds to it (`Vegas.delivery_waited_kept`), and it ends
when the program goes on (`Vegas.delivery_waited_moves`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

namespace TurnKey

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {owner : Player} {toOpen : Option (Raw L)} {event : Option setup.informationGraph.EventId}
  {turns : List (TurnRecord setup timeouts leaks)}

theorem chances_eq_nil_iff :
    chances owner toOpen event turns = [] ↔ ∀ turn ∈ turns, turn.1.1.ownTurn? owner ≠ event := by
  induction turns with
  | nil => simp [chances]
  | cons turn earlier ih =>
      rw [chances]
      split_ifs with here
      · simp [here]
      · rw [ih, List.forall_mem_cons]
        exact (and_iff_right here).symm

/-- The oldest chance is a first one. -/
theorem exists_first_chance (some_ : chances owner toOpen event turns ≠ []) :
    ∃ key, some key ∈ chances owner toOpen event turns ∧ ¬ key.Again := by
  induction turns with
  | nil => exact (some_ rfl).elim
  | cons turn earlier ih =>
      by_cases before : chances owner toOpen event earlier = []
      · rw [chances] at some_ ⊢
        split_ifs at some_ ⊢ with here
        · refine ⟨_, List.mem_cons_self, fun ⟨old, member, again⟩ => ?_⟩
          exact chances_eq_nil_iff.mp before old (List.mem_reverse.mp member) (again.trans here)
        · exact (some_ before).elim
      · obtain ⟨key, member, first⟩ := ih before
        refine ⟨key, ?_, first⟩
        rw [chances]
        split_ifs
        · exact List.mem_cons_of_mem _ member
        · exact member

end TurnKey

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}
  {r : ServiceRecord setup timeouts leaks}

local notation "D" => delivery setup timeouts leaks bounds horizon scheduler

omit [Fintype Player] in
open Classical in
/-- No chance has passed after the player has sent something, or before anybody is late. -/
theorem DeliveryRecord.waited_eq_nil (over : d.Sent ∨ d.late = none) : d.waited = [] := by
  obtain ⟨_ | r, _⟩ := d
  · rfl
  · change (if _ then _ else _) = _
    rcases over with ⟨_, same, sent⟩ | punctual
    · exact ite_eq_left (Option.some.inj same ▸ sent)
    · rw [show r.late = none from punctual]
      exact ite_self _

omit [Fintype Player] in
open Classical in
theorem DeliveryRecord.waited_of_sent {toOpen : Option (Raw L)} (sent : r.Sent) :
    (DeliveryRecord.mk (some r) toOpen).waited = [] :=
  ite_eq_left sent

omit [Fintype Player] in
open Classical in
theorem DeliveryRecord.waited_of_punctual {toOpen : Option (Raw L)} (punctual : r.late = none) :
    (DeliveryRecord.mk (some r) toOpen).waited = [] := by
  change (if _ then _ else _) = _
  rw [punctual]
  exact ite_self _

omit [Fintype Player] in
open Classical in
theorem DeliveryRecord.waited_of_late {toOpen : Option (Raw L)} (unsent : ¬ r.Sent)
    (late : r.late = some who) : (DeliveryRecord.mk (some r) toOpen).waited =
      TurnKey.chances who toOpen r.contract.openEvent? (r.turns who).reverse := by
  change (if _ then _ else _) = _
  rw [ite_eq_right unsent, late, Option.elim_some]

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event)
include turn

theorem openEvent_eq : (serviceRecord setup timeouts leaks control).contract.openEvent? =
    some event :=
  have opened := (PublicView.ownTurn?_spec _ _ _ turn.own).1
  PublicView.openEvent?_eq_some opened fun _ ready => PublicView.eventReady_unique ready opened

/-- At its turn a player remembers all its earlier chances. -/
theorem waited_eq (wellFormed : setup.WellFormed) :
    (deliveryRecord setup timeouts leaks (some control)).waited =
      (turnKey setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)).before := by
  have key : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).event? =
        some event := turn.own
  by_cases again : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).Again
  · have late := delivery_overdue (bounds := bounds) wellFormed ⟨turn.stands.placed, turn.turn_eq⟩
      (turn.prompt_of_again again)
    rw [turn.record] at late ⊢
    rw [DeliveryRecord.waited_of_late turn.not_sent late, turn.openEvent_eq, TurnKey.before, key,
      turn.toOpen_eq]
    rfl
  · have none_ : (turnKey setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)).before = [] :=
      TurnKey.chances_eq_nil_iff.mpr fun old member there =>
        again ⟨old, List.mem_reverse.mp member, there⟩
    rw [none_, turn.record]
    refine DeliveryRecord.waited_of_punctual (Option.eq_none_iff_forall_ne_some.mpr ?_)
    intro other late
    obtain ⟨next, old, opened, acts, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    obtain ⟨ready, acts'⟩ := PublicView.ownTurn?_spec _ _ _ turn.own
    obtain rfl := PublicView.eventReady_unique opened ready
    obtain rfl := Option.some.inj (acts.symm.trans acts')
    exact again ⟨old, List.mem_of_find?_eq_some found, (of_decide_eq_true (List.find?_some
      (p := fun turn : TurnRecord setup timeouts leaks =>
        decide (turn.1.1.ownTurn? other = some next)) found)).trans turn.own.symm⟩

end AtTurn

/-- **A player remembers its earlier chances.** -/
theorem delivery_before_eq (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d) :
    (D).before ((D).keyOf d) = d.waited := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  rw [turn.waited_eq wellFormed]
  exact congrArg (Option.elim · [] TurnKey.before) turn.key_of

theorem delivery_first (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    {way : (D).Way} (first : (D).prompt ((D).keyOf d) = some way) : d.waited = [] := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  rw [turn.waited_eq wellFormed]
  refine TurnKey.chances_eq_nil_iff.mpr fun old member there => ?_
  cases (turn.prompt_of_again ⟨old, List.mem_reverse.mp member, there⟩).symm.trans first

/-- **The turn began with a first chance.** -/
theorem delivery_began (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    (again : (D).prompt ((D).keyOf d) = none) :
    ∃ key ∈ d.waited, ((D).prompt key).isSome := by
  classical
  obtain ⟨control, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  have before : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).Again := by
    by_contra first
    cases (turn.prompt_of_first first).symm.trans again
  rw [turn.waited_eq wellFormed]
  obtain ⟨old, member, there⟩ := before
  obtain ⟨key, member, first⟩ := TurnKey.exists_first_chance fun none_ =>
    TurnKey.chances_eq_nil_iff.mp none_ old (List.mem_reverse.mpr member) there
  exact ⟨some key, member, congrArg Option.isSome (ite_eq_right first :
    (if key.Again then none else some TurnAct.send) = some TurnAct.send)⟩

/-- **Silence at a turn lets a chance pass.** -/
theorem delivery_waited_kept (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d) :
    d.kept.waited = (D).keyOf d :: d.waited := by
  obtain ⟨control, _, event, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  have unsent : ¬ ((serviceRecord setup timeouts leaks control).respond who none).Sent :=
    turn.not_sent
  obtain ⟨opened, acts⟩ := PublicView.ownTurn?_spec _ _ _ turn.own
  have turns : ((serviceRecord setup timeouts leaks control).respond who none).turns who =
      (serviceRecord setup timeouts leaks control).turns who ++
        [((serviceRecord setup timeouts leaks control).seen who, none)] := ite_eq_left rfl
  have here : ((serviceRecord setup timeouts leaks control).seen who).1.ownTurn? who =
      some event := turn.own
  have late : ((serviceRecord setup timeouts leaks control).respond who none).late = some who := by
    rw [ServiceRecord.late_eq_some_iff]
    cases old : ((serviceRecord setup timeouts leaks control).turns who).find?
        (fun turn => turn.1.1.ownTurn? who = some event) with
    | none =>
        refine ⟨event, ((serviceRecord setup timeouts leaks control).seen who, none), opened, acts,
          ?_, rfl⟩
        rw [turns, List.find?_append, old, Option.none_or, List.find?_singleton]
        exact ite_eq_left (decide_eq_true here)
    | some first =>
        have before : (turnKey setup timeouts leaks who (control.execution.logs who)
            (control.execution.observe (application setup timeouts leaks) who)).Again :=
          ⟨first, List.mem_of_find?_eq_some old, (of_decide_eq_true (List.find?_some
            (p := fun turn : TurnRecord setup timeouts leaks =>
              decide (turn.1.1.ownTurn? who = some event)) old)).trans turn.own.symm⟩
        obtain ⟨event', first', opened', _, found, silent⟩ := (ServiceRecord.late_eq_some_iff _).mp
          (delivery_overdue wellFormed acting (turn.prompt_of_again before))
        obtain rfl := PublicView.eventReady_unique opened' opened
        obtain rfl := Option.some.inj (found.symm.trans old)
        refine ⟨event', first', opened, acts, ?_, silent⟩
        rw [turns, List.find?_append, old]
        rfl
  have opens : ((serviceRecord setup timeouts leaks control).respond who none).contract.openEvent? =
      some event := turn.openEvent_eq
  rw [DeliveryRecord.kept, turn.respond_of, DeliveryRecord.waited_of_late unsent late, turns,
    opens, List.reverse_append, List.reverse_singleton, List.singleton_append, TurnKey.chances,
    ite_eq_left here, List.reverse_reverse, turn.waited_eq wellFormed, ← turn.toOpen_eq]
  refine congrArg₂ List.cons turn.key_of.symm ?_
  rw [← turn.own]
  rfl

/-- An automatic step that keeps the program lets no chance pass. -/
theorem delivery_waited_stays (wellFormed : setup.WellFormed)
    {next : setup.intendedProtocol.History → DeliveryRecord setup timeouts leaks}
    (idle : d.turn = none) (possible : (D).Possible x d (.stays next)) :
    (next x).waited = d.waited := by
  classical
  rcases possible_cases wellFormed possible with ⟨_, _, same⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨who, event, o, turn, _⟩ | ⟨actor, acting, _, same⟩ | ⟨command, _, _, member⟩⟩
  · cases same
  · cases idle.symm.trans turn.turn_eq
  · obtain rfl := Passage.stays.inj same
    rw [stands.record]
    by_cases sent : (serviceRecord setup timeouts leaks control).Sent
    · rw [DeliveryRecord.waited_of_sent sent]
      exact DeliveryRecord.waited_of_sent sent
    have nothing : (serviceRecord setup timeouts leaks control).contract.ownTurn? actor = none := by
      by_contra own
      have turn : (deliveryRecord setup timeouts leaks (some control)).turn = some actor :=
        (ite_eq_right sent).trans (Option.filter_eq_some_iff.mpr
          ⟨acting, decide_eq_true (Option.isSome_iff_ne_none.mpr own)⟩)
      cases idle.symm.trans turn
    have elsewhere {who : Player} {event}
        (opened : (serviceRecord setup timeouts leaks control).contract.EventReady event)
        (acts : setup.informationGraph.actor? event = some who) :
        ((serviceRecord setup timeouts leaks control).respond actor none).turns who =
          (serviceRecord setup timeouts leaks control).turns who := by
      refine ite_eq_right fun same => ?_
      cases nothing.symm.trans (same ▸ PublicView.ownTurn?_of_ownTurn _ who event ⟨opened, acts,
        fun _ ready _ => PublicView.eventReady_unique ready opened⟩)
    have late : ((serviceRecord setup timeouts leaks control).respond actor none).late =
        (serviceRecord setup timeouts leaks control).late := by
      refine Option.ext fun who => ?_
      rw [ServiceRecord.late_eq_some_iff, ServiceRecord.late_eq_some_iff]
      refine exists_congr fun event => exists_congr fun turn => and_congr_right fun opened =>
        and_congr_right fun acts => ?_
      rw [elsewhere opened acts]
    cases who : (serviceRecord setup timeouts leaks control).late with
    | none =>
        rw [DeliveryRecord.waited_of_punctual who]
        exact DeliveryRecord.waited_of_punctual (late.trans who)
    | some who' =>
        obtain ⟨event, _, opened, acts, _⟩ := (ServiceRecord.late_eq_some_iff _).mp who
        rw [DeliveryRecord.waited_of_late sent who]
        refine (DeliveryRecord.waited_of_late (r := (serviceRecord setup timeouts leaks
          control).respond actor none) sent (late.trans who)).trans ?_
        rw [elsewhere opened acts]
        rfl
  · rcases stands.passage_cases member with ⟨same, _⟩ | ⟨outside, leaked, quiet, same⟩ |
      ⟨r, renews, ⟨sent, same⟩ | ⟨_, same, _⟩⟩
    · cases same
    · obtain rfl := Passage.stays.inj same
      rw [stands.record]
      have order := congrArg EventPublicObservation.completionOrder quiet.observation
      by_cases sent : (serviceRecord setup timeouts leaks control).Sent
      · rw [DeliveryRecord.waited_of_sent sent]
        exact DeliveryRecord.waited_of_sent (quiet.sent_iff.mpr sent)
      have unsent := mt (quiet.sent_iff (command := command) (leaked := leaked)).mp sent
      have opens : outside.application.openEvent? =
          (serviceRecord setup timeouts leaks control).contract.openEvent? := by
        unfold PublicView.openEvent?
        refine congrArg (List.find? · _) (funext fun event => decide_eq_decide.mpr ?_)
        unfold PublicView.EventReady
        rw [order]
      cases who : (serviceRecord setup timeouts leaks control).late with
      | none =>
          rw [DeliveryRecord.waited_of_punctual who]
          exact DeliveryRecord.waited_of_punctual ((ServiceRecord.late_round _ order).trans who)
      | some who' =>
          rw [DeliveryRecord.waited_of_late sent who]
          refine (DeliveryRecord.waited_of_late unsent
            ((ServiceRecord.late_round _ order).trans who)).trans ?_
          exact congrArg (TurnKey.chances who' _ · _) opens
    · obtain rfl := Passage.stays.inj same
      have sent : (deliveryRecord setup timeouts leaks (some control)).Sent := ⟨_, rfl, sent⟩
      rw [DeliveryRecord.waited_eq_nil (Or.inl sent)]
      have here := delivery_fits wellFormed possible.1.choose_spec.1
      obtain ⟨moved, before, _⟩ := Renews.leads here (by rw [ite_eq_left sent]; exact ⟨rfl, rfl⟩ :
        (D).Leads (if (deliveryRecord setup timeouts leaks (some control)).Sent then
          .stays (reaching r) else .moves (reaching r)) x x (reaching r x))
      exact DeliveryRecord.waited_eq_nil (Or.inr (renews.reaching_new moved before).2)
    · cases same

/-- When the program goes on, no chance has passed. -/
theorem delivery_waited_moves (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {next : setup.intendedProtocol.History → DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d (.moves next)) (onward : (D).Onward x y) :
    (next y).waited = [] := by
  classical
  have here := delivery_fits wellFormed possible.1.choose_spec.1
  rcases possible_shape wellFormed covers capacity possible with same | ⟨_, _, _, same⟩ |
    ⟨r, renews, same⟩ | ⟨_, _, sent, _, same⟩
  · cases same
  · cases same
  · obtain ⟨moved, before, arrived⟩ := Renews.leads here (same ▸ ⟨onward, rfl⟩ :
      (D).Leads (if d.Sent then .stays (reaching r) else .moves (reaching r)) x y (next y))
    exact arrived ▸ DeliveryRecord.waited_eq_nil (Or.inr (renews.reaching_new moved before).2)
  · obtain rfl := Passage.moves.inj same
    exact DeliveryRecord.waited_eq_nil (Or.inl sent)

/-- **Until it sends something, the player that is late is the one who acts in the program.** -/
theorem delivery_waiting (wellFormed : setup.WellFormed) (placed : (D).place h = some (x, d))
    (waited : d.waited ≠ []) : ∃ who, d.late = some who ∧
      ¬ setup.intendedProtocol.terminal x.state ∧ setup.intendedProtocol.active x.state who := by
  classical
  rcases place_cases wellFormed placed with ⟨_, _, rfl⟩ | ⟨control, before, point, stands, rfl⟩
  · exact (waited rfl).elim
  have unsent : ¬ (serviceRecord setup timeouts leaks control).Sent :=
    fun sent => waited (DeliveryRecord.waited_of_sent sent)
  cases late : (serviceRecord setup timeouts leaks control).late with
  | none => exact (waited (DeliveryRecord.waited_of_punctual late)).elim
  | some who =>
      obtain ⟨event, _, opened, acts, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
      obtain rfl := Stands.eq_of_unsent stands.sent (Option.not_isSome_iff_eq_none.mp unsent)
      have moves : ProtocolView.actor who setup.program (ProtocolState.observe who setup.program
          point) = some who := by
        rw [decodedPoint_actor who ((control.execution.application.publicView_eventReady event).mp
          opened) stands.decoded, acts, stands.clear]
        exact Option.filter_eq_some_iff.mpr ⟨rfl, by simp⟩
      refine ⟨who, late, ?_⟩
      rw [stands.state]
      exact ⟨ProtocolState.not_terminal_of_actor _ _ _ _ moves, moves⟩

end Vegas
