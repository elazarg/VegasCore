module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Knowledge

@[expose] public section

/-! # The chances that a player let pass

The record lists the chances at which the player that is late has kept silent
(`Vegas.DeliveryRecord.waited`). The list starts with a first chance
(`Vegas.delivery_began`), silence at a turn adds to it (`Vegas.delivery_waited_kept`), and it ends
when the program goes on (`Vegas.delivery_waited_moves`, `Vegas.delivery_waited_drops`).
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
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control}
  {x y : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}
  {r : ServiceRecord setup timeouts leaks}

local notation "D" => delivery O timeouts leaks bounds horizon scheduler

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
  (turn : AtTurn O h control x point who event)
include turn

theorem openEvent_eq : (serviceRecord setup timeouts leaks control).contract.openEvent? =
    some event :=
  have opened := (PublicView.ownTurn?_spec _ _ _ turn.own).1
  PublicView.openEvent?_eq_some opened fun _ ready => PublicView.eventReady_unique ready opened

/-- At its turn a player remembers all its earlier chances. -/
theorem waited_eq :
    (deliveryRecord setup timeouts leaks (some control)).waited =
      (turnKey setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)).before := by
  have key : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).event? =
        some event := turn.own
  by_cases again : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).Again
  · have late := delivery_overdue (bounds := bounds) ⟨turn.placed, turn.turn_eq⟩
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
theorem delivery_before_eq (acting : (D).Acting who h x d) :
    (D).before ((D).keyOf d) = d.waited := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.waited_eq]
  exact congrArg (Option.elim · [] TurnKey.before) turn.key_of

theorem delivery_first (acting : (D).Acting who h x d)
    {way : (D).Way} (first : (D).prompt ((D).keyOf d) = some way) : d.waited = [] := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.waited_eq]
  refine TurnKey.chances_eq_nil_iff.mpr fun old member there => ?_
  cases (turn.prompt_of_again ⟨old, List.mem_reverse.mp member, there⟩).symm.trans first

/-- **The turn began with a first chance.** -/
theorem delivery_began (acting : (D).Acting who h x d)
    (again : (D).prompt ((D).keyOf d) = none) :
    ∃ key ∈ d.waited, ((D).prompt key).isSome := by
  classical
  obtain ⟨control, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  have before : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).Again := by
    by_contra first
    cases (turn.prompt_of_first first).symm.trans again
  rw [turn.waited_eq]
  obtain ⟨old, member, there⟩ := before
  obtain ⟨key, member, first⟩ := TurnKey.exists_first_chance fun none_ =>
    TurnKey.chances_eq_nil_iff.mp none_ old (List.mem_reverse.mpr member) there
  exact ⟨some key, member, congrArg Option.isSome (ite_eq_right first :
    (if key.Again then none else some TurnAct.send) = some TurnAct.send)⟩

/-- **Silence at a turn lets a chance pass.** -/
theorem delivery_waited_kept (acting : (D).Acting who h x d) :
    d.kept.waited = (D).keyOf d :: d.waited := by
  obtain ⟨control, _, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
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
          (delivery_overdue acting (turn.prompt_of_again before))
        obtain rfl := PublicView.eventReady_unique opened' opened
        obtain rfl := Option.some.inj (found.symm.trans old)
        refine ⟨event', first', opened, acts, ?_, silent⟩
        rw [turns, List.find?_append, old]
        rfl
  have opens : ((serviceRecord setup timeouts leaks control).respond who none).contract.openEvent? =
      some event := turn.openEvent_eq
  rw [DeliveryRecord.kept, turn.respond_of, DeliveryRecord.waited_of_late unsent late, turns,
    opens, List.reverse_append, List.reverse_singleton, List.singleton_append, TurnKey.chances,
    ite_eq_left here, List.reverse_reverse, turn.waited_eq, ← turn.toOpen_eq]
  refine congrArg₂ List.cons turn.key_of.symm ?_
  rw [← turn.own]
  rfl

/-- An automatic step that keeps the program lets no chance pass. -/
theorem delivery_waited_stays
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}
    (idle : d.turn = none) (possible : (D).Possible x d (.stays next)) :
    (next x).waited = d.waited := by
  classical
  rcases possible_cases possible with ⟨_, _, same⟩ | ⟨h, control, before, point, stands,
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
  · rcases stands.passage_cases member with ⟨_, _, _, opened, _, acts, same⟩ |
      ⟨outside, leaked, quiet, same⟩ | ⟨r, renews, ⟨sent, same⟩ | ⟨_, same, _⟩⟩
    · rcases stands.expiring_cases opened acts with ⟨_, ends⟩ | ⟨_, _, _, _, ends⟩ <;>
        cases same.trans ends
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
      have here := delivery_fits possible.1.choose_spec.1
      have leads : (D).Leads (if (deliveryRecord setup timeouts leaks (some control)).Sent then
          .stays (reaching r) else .moves (reaching r)) x x (reaching r x) := by
        rw [ite_eq_left sent]
        exact ⟨rfl, rfl⟩
      obtain ⟨_, _, shows, onward, _⟩ := Renews.leads here leads
      exact DeliveryRecord.waited_eq_nil (Or.inr (renews.reaching_new shows onward).2)
    · cases same

/-- When the program goes on, no chance has passed. -/
theorem delivery_waited_moves
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d (.moves next)) (onward : (D).Onward x y) :
    (next y).waited = [] := by
  classical
  rcases possible_shape possible with ⟨_, same⟩ | ⟨_, _, _, same⟩ | ⟨r, renews, _, same⟩ |
    ⟨_, _, sent, _, same⟩ | ⟨_, _, _, _, _, same⟩
  · cases same
  · cases same
  · obtain ⟨_, _, shows, onward, _, arrived⟩ := Renews.leads
      (delivery_fits possible.1.choose_spec.1) (same ▸ ⟨onward, rfl⟩ :
        (D).Leads (if d.Sent then .stays (reaching r) else .moves (reaching r)) x y (next y))
    exact arrived ▸ DeliveryRecord.waited_eq_nil (Or.inr (renews.reaching_new shows onward).2)
  · obtain rfl := Passage.moves.inj same
    exact DeliveryRecord.waited_eq_nil (Or.inl sent)
  · cases same

/-- After a player has omitted its action, no chance has passed. -/
theorem delivery_waited_drops
    {back : (setup.offeredProtocol omits).History → (setup.offeredProtocol omits).History}
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d (.drops back next)) : (next (back x)).waited = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, punctual⟩ := delivery_leaves possible
  exact DeliveryRecord.waited_eq_nil (Or.inr punctual)

/-- **The player that is late is the one who acts** before the delivery is completed. -/
theorem delivery_late_acts (placed : (D).place h = some (x, d)) (late : d.late = some who)
    {state : setup.ProtocolState} (shows : shown setup state = d.shown) :
    (setup.offeredProtocol omits).active state who := by
  rcases place_cases placed with ⟨_, _, rfl⟩ | ⟨control, before, point, stands, rfl⟩
  · cases late
  obtain ⟨event, _, opened, acts, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
  refine Setup.active_shown (admission := .values setup.program)
    (shown_eq_iff.mp (shows.trans stands.shown_eq)).1.symm ?_
  rw [stands.state]
  exact stands.acting ((control.execution.application.publicView_eventReady event).mp opened) acts

/-- **Until it sends something, the player that is late is the one who acts in the program.** -/
theorem delivery_waiting (placed : (D).place h = some (x, d)) (waited : d.waited ≠ []) :
    ∃ who, d.late = some who ∧ ¬ (setup.offeredProtocol omits).terminal x.state ∧
      (setup.offeredProtocol omits).active x.state who := by
  obtain ⟨who, late⟩ := Option.ne_none_iff_exists'.mp fun punctual =>
    waited (DeliveryRecord.waited_eq_nil (Or.inr punctual))
  obtain ⟨_, _, shows, here⟩ := delivery_fits placed
  rw [(ite_eq_right fun sent => waited (DeliveryRecord.waited_eq_nil (Or.inl sent))).mp here]
    at shows
  have acts := delivery_late_acts placed late shows
  exact ⟨who, late, setup.not_terminal_of_active (.values setup.program) acts, acts⟩

end Vegas
