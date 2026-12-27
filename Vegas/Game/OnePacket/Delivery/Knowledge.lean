module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Automatic
public import Vegas.Game.OnePacket.Delivery.Lost
public import Vegas.Game.OnePacket.Delivery.Passing
public import Vegas.Game.OnePacket.History.OwnerInfo

@[expose] public section

/-! # What the players know at their turns

A player knows when it has a turn (`Vegas.delivery_aware`), and what it knows there is what it
knows in the program together with its key (`Vegas.delivery_tells`). The key names it and says
nothing about the program that the player does not know from the program
(`Vegas.delivery_owner`, `Vegas.delivery_knows`). The key also shows whether the player
has had the turn before. If so its delivery is late (`Vegas.delivery_overdue`), and what
it sends at its first opportunity is not (`Vegas.delivery_arrives`). A failure is public,
and no player mistakes a later history for its turn (`Vegas.delivery_visible`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h h' : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control}
  {x x' y : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who other : Player}
  {d d' : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery O timeouts leaks bounds horizon scheduler

/-- What the player sees and what its key says, at its turn. -/
theorem delivery_view_eq (acting : (D).Acting who h x d) :
    (D).view who ((N).infoOf who h.trace) = (setup.offeredModel omits).infoOf who x.trace := by
  obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.info turn.acting, setup.offered_info]
  exact turn.view_eq

theorem delivery_key_eq (acting : (D).Acting who h x d) :
    (D).key who ((N).infoOf who h.trace) = (D).keyOf d := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.info turn.acting]
  exact turn.key_eq

/-- **The key names the player.** -/
theorem delivery_owner (acting : (D).Acting who h x d)
    (acting' : (D).Acting other h' x' d') (same : (D).keyOf d' = (D).keyOf d) : other = who := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  obtain ⟨_, _, _, turn', rfl⟩ := atTurn_of_turn acting'.1 acting'.2
  exact congrArg TurnKey.owner (Option.some.inj (turn'.key_of.symm.trans (same.trans turn.key_of)))

/-- The key contains what the program shows. -/
theorem AtTurn.shown_key {event : setup.informationGraph.EventId}
    (turn : AtTurn O h control x point who event) :
    (deliveryRecord setup timeouts leaks (some control)).shown = some
      ⟨(turnKey setup timeouts leaks who (control.execution.logs who) (control.execution.observe
          (application setup timeouts leaks) who)).seen.1.observation,
        (turnKey setup timeouts leaks who (control.execution.logs who) (control.execution.observe
          (application setup timeouts leaks) who)).toOpen⟩ := by
  rw [turn.record, turn.toOpen_eq]
  rfl

open Classical in
/-- **The key says nothing about the program that the player does not know.** -/
theorem delivery_knows (acting : (D).Acting who h x d)
    (acting' : (D).Acting who h' x' d') (same : (D).keyOf d' = (D).keyOf d)
    (seen : (setup.offeredModel omits).infoOf who y.trace =
      (setup.offeredModel omits).infoOf who x.trace) :
    (D).Fits y d' := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  obtain ⟨_, _, _, turn', rfl⟩ := atTurn_of_turn acting'.1 acting'.2
  have key := Option.some.inj (turn'.key_of.symm.trans (same.trans turn.key_of))
  rw [setup.offered_info, setup.offered_info] at seen
  have shows : shown setup y.state = shown setup x.state :=
    shown_of_active (omits := omits) (turn.state ▸ turn.acts) seen
  refine ⟨y, ?_, shows.trans (turn.shown_eq.symm.trans ?_),
    (ite_eq_right fun ⟨_, same, sent⟩ => turn'.not_sent (Option.some.inj same ▸ sent)).mpr rfl⟩
  · rw [O.skips_iff, (shown_eq_iff.mp shows).1, ← O.skips_iff]
    exact turn.rests
  · rw [turn.shown_key, turn'.shown_key, key]

/-- **A player knows when it has a turn.** -/
theorem delivery_aware (acting : (D).Acting who h x d)
    (placed : (D).place h' = some (x', d'))
    (same : (N).infoOf who h'.trace = (N).infoOf who h.trace) : d'.turn = some who := by
  classical
  obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.info turn.acting] at same
  rcases place_cases placed with ⟨before, _, _⟩ | ⟨control', _, _, stands, rfl⟩
  · have unseen : (N).infoOf who h'.trace = none := by
      refine ((bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon
        scheduler who h'.trace).trans ?_
      rw [before]
      rfl
    cases unseen.symm.trans same
  · by_cases acting' : control'.actor = some who
    · rw [stands.info acting'] at same
      obtain ⟨logs, view⟩ := Prod.mk.inj (Option.some.inj same)
      have contract : control'.execution.application.publicView =
          control.execution.application.publicView :=
        congrArg (fun view => view.application.publicView) view
      have own : control'.execution.application.publicView.ownTurn? who = some event := by
        rw [contract]
        exact turn.own
      have unsent : ¬ (serviceRecord setup timeouts leaks control').Sent := by
        refine Option.not_isSome_iff_eq_none.mpr (openPacket_eq_none.mpr ?_)
        intro message input name named opened
        have opened : control'.execution.application.publicView.EventReady name := opened
        obtain ⟨entry, member, emitted, there⟩ := stands.exists_turn_of_input input named
        obtain ⟨ready, acts⟩ := PublicView.ownTurn?_spec _ _ _ own
        obtain rfl := PublicView.eventReady_unique opened ready
        obtain rfl : message.sender = who := Option.some.inj
          ((PublicView.ownTurn?_spec _ _ _ there).2.symm.trans acts)
        rw [logs] at member
        exact openPacket_eq_none.mp turn.unsent message (turn.emitted_at_turn member emitted).1 name
          named (contract ▸ opened)
      change (if _ then _ else _) = _
      rw [ite_eq_right unsent]
      exact Option.filter_eq_some_iff.mpr
        ⟨acting', decide_eq_true (Option.isSome_iff_exists.mpr ⟨event, own⟩)⟩
    · cases (stands.info_of_idle acting').symm.trans same

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn O h control x point who event)
include turn

/-- At its turn the player has followed the rules. -/
theorem kept : ProtocolState.IntendedFor who setup.program point :=
  turn.sound who fun gone => turn.active turn.ready turn.owned
    ((mem_disqualified_of_decoded turn.decoded).mp gone)

theorem pending : ∃ event, control.execution.application.config.cut.Ready event ∧
    ∀ message ∈ (application setup timeouts leaks).outputs (control.execution.logs who),
      message.payload.call.event? setup.informationGraph ≠ some event :=
  ⟨event, turn.ready, fun _ output => turn.unnamed output⟩

/-- **The values and candidates of a player** at its turns are those of the program, given
the packets it has sent. -/
theorem agree {control' : (application setup timeouts leaks).Control}
    {point' : ProtocolState setup.program} {event' : setup.informationGraph.EventId}
    (turn' : AtTurn O h' control' x' point' who event')
    (seen : ProtocolState.observe who setup.program point' =
      ProtocolState.observe who setup.program point)
    (outputs : (application setup timeouts leaks).outputs (control'.execution.logs who) =
      (application setup timeouts leaks).outputs (control.execution.logs who)) :
    (∀ field, setup.informationGraph.fieldVisibleTo who field →
      control'.execution.application.config.store field =
        control.execution.application.config.store field) ∧
      ∀ slot, control'.execution.application.candidates.lookup (who, slot) =
        control.execution.application.candidates.lookup (who, slot) := by
  classical
  have store : ∀ field, setup.informationGraph.fieldVisibleTo who field →
      control'.execution.application.config.store field =
        control.execution.application.config.store field := fun field visible => by
    rw [decodedPoint_store turn'.decoded, decodedPoint_store turn.decoded]
    refine pointStore_eq_of_cell?_eq (visibleCellsAgree_of_observe seen _ ?_)
    rw [← layout_fieldCell]
    exact visible
  refine ⟨store, fun slot => ?_⟩
  have now := OwnerEarlier.now turn.trace who
  have now' := OwnerEarlier.now turn'.trace who
  rw [outputs] at now'
  cases slot with
  | prepared serial =>
      by_cases named : NamedSlot who ((application setup timeouts leaks).outputs
          (control.execution.logs who)) serial
      · obtain ⟨message, output, event, call⟩ := named
        obtain ⟨payload, layoutEq, value, stored, holds⟩ := stored_of_named turn.trace
          turn.decoded turn.kept turn.pending output call
        obtain ⟨payload', layoutEq', value', stored', holds'⟩ := stored_of_named turn'.trace
          turn'.decoded turn'.kept turn'.pending (outputs ▸ output) call
        obtain rfl : payload = payload' := by
          cases layoutEq.symm.trans layoutEq'
          rfl
        unfold EventGraph.FieldRef.get? at stored stored'
        rw [store (.inr event) (privateTo_of_binding (field := .inr event) layoutEq).1,
          stored] at stored'
        cases stored'
        exact holds'.trans holds.symm
      · exact ((now'.fresh serial).mpr named).trans ((now.fresh serial).mpr named).symm
  | initial input =>
      rw [now.initial, now'.initial]
      exact candidateOfValue_congr who _ _ _ fun visible =>
        Option.some.inj (store (.inl input) visible)

end AtTurn

/-- **At a turn a player knows what it knows in the program, and its key.** -/
theorem delivery_tells (acting : (D).Acting who h x d)
    (acting' : (D).Acting who h' x' d')
    (seen : (setup.offeredModel omits).infoOf who x'.trace =
      (setup.offeredModel omits).infoOf who x.trace)
    (same : (D).keyOf d' = (D).keyOf d) :
    (N).infoOf who h'.trace = (N).infoOf who h.trace := by
  obtain ⟨control, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  obtain ⟨control', _, _, turn', rfl⟩ := atTurn_of_turn acting'.1 acting'.2
  have key := Option.some.inj (turn'.key_of.symm.trans (same.trans turn.key_of))
  rw [setup.offered_info, setup.offered_info, turn.state, turn'.state] at seen
  have outputs : (application setup timeouts leaks).outputs (control'.execution.logs who) =
      (application setup timeouts leaks).outputs (control.execution.logs who) :=
    (turnKey_outputs ..).symm.trans ((congrArg TurnKey.outputs key).trans (turnKey_outputs ..))
  obtain ⟨store, candidates⟩ := turn.agree turn' (Option.some.inj seen) outputs
  rw [turn'.info turn'.acting, turn.info turn.acting]
  exact congrArg some (ownerInfo_eq_of_traces turn'.trace turn.trace turn'.decoded turn.decoded
    turn'.kept turn.kept (congrArg TurnKey.seen key) (congrArg TurnKey.turns key) store candidates)

/-- **After its first opportunity a delivery is late.** -/
theorem delivery_overdue (acting : (D).Acting who h x d)
    (again : (D).prompt ((D).keyOf d) = none) : d.late = some who := by
  classical
  obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  by_cases before : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).Again
  · obtain ⟨earlier, member, there⟩ := before
    have there : earlier.1.1.ownTurn? who = some event := there.trans turn.own
    cases found : ((serviceRecord setup timeouts leaks control).turns who).find?
        (fun turn => turn.1.1.ownTurn? who = some event) with
    | none => exact (List.find?_eq_none.mp found earlier member (decide_eq_true there)).elim
    | some first =>
        refine (ServiceRecord.late_eq_some_iff _).mpr ⟨event, first,
          (PublicView.ownTurn?_spec _ _ _ turn.own).1, turn.owned, found, ?_⟩
        have here := of_decide_eq_true (List.find?_some (p := fun turn : TurnRecord setup timeouts
          leaks => decide (turn.1.1.ownTurn? who = some event)) found)
        obtain ⟨entry, recorded, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
        cases emitted : entry.emitted with
        | none => rfl
        | some message =>
            obtain ⟨input, _, name, named, own⟩ := turn.emitted_at_turn recorded emitted
            obtain rfl := Option.some.inj (own.symm.trans here)
            exact (openPacket_eq_none.mp turn.unsent message input name named
              (PublicView.ownTurn?_spec _ _ _ turn.own).1).elim
  · cases (turn.prompt_of_first before).symm.trans again

/-- **What is sent at the first opportunity is not late.** -/
theorem delivery_arrives {way : TurnAct bounds.candidateCount} (acting : (D).Acting who h x d)
    (first : (D).prompt ((D).keyOf d) = some way) : (d.sent way).late = none := by
  obtain ⟨control, _, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
  have again : ¬ (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).Again := fun again => by
    cases (turn.prompt_of_again again).symm.trans first
  obtain ⟨_, packet, _⟩ := turn.packet_names (way.number (turnKey setup timeouts leaks who
    (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)))
  rw [DeliveryRecord.sent, turn.respond_of]
  refine Option.eq_none_iff_forall_ne_some.mpr fun other late => ?_
  rcases ServiceRecord.late_respond _ late with before | ⟨_, unsent, _⟩
  · obtain ⟨next, earlier, opened, acts, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp before
    obtain ⟨ready, acts'⟩ := PublicView.ownTurn?_spec _ _ _ turn.own
    obtain rfl := PublicView.eventReady_unique opened ready
    obtain rfl := Option.some.inj (acts.symm.trans acts')
    have there := of_decide_eq_true (List.find?_some (p := fun turn : TurnRecord setup
      timeouts leaks => decide (turn.1.1.ownTurn? other = some next)) found)
    exact again ⟨earlier, List.mem_of_find?_eq_some found, there.trans turn.own.symm⟩
  · cases packet.symm.trans unsent

/-- If a scheduler round leaves the regular histories, then players may not omit actions, and the
owner of the open event has failed. -/
theorem Stands.disqualified_of_lost {remaining : Nat}
    {execution next : (application setup timeouts leaks).Execution}
    (stands : Stands O h ⟨remaining + 1, none, execution⟩ x point y)
    {command : (application setup timeouts leaks).Command}
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support) (lost : roundPlace O remaining command next = none) :
    omits = false ∧ ∃ event who, execution.application.publicView.EventReady event ∧
      setup.informationGraph.actor? event = some who ∧
        who ∈ next.application.config.disqualified := by
  have member : (none : Option ((setup.offeredProtocol omits).History ×
      DeliveryRecord setup timeouts leaks)) ∈ ((execution.environmentStep
        (application setup timeouts leaks) command).map
          (roundPlace O remaining command)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, lost⟩
  rw [stands.round_law command, PMF.mem_support_bind_iff] at member
  obtain ⟨p, chosen, arrives⟩ := member
  obtain rfl := Passage.eq_fails_of_none_mem_arrive arrives
  rcases stands.passage_cases chosen with ⟨event, who, rfl, opened, due, acts, same⟩ |
    ⟨_, _, _, same⟩ | ⟨_, _, ⟨_, same⟩ | ⟨_, same, _⟩⟩
  · refine ⟨?_, event, who, opened, acts, expired_disqualified opened due acts reached⟩
    rcases stands.expiring_cases opened acts with ⟨never, _⟩ | ⟨_, _, _, _, drops⟩
    · exact never
    · cases same.trans drops
  · cases same
  · cases same
  · cases same

/-- Nobody is asked anything where the delivery fails. -/
theorem actor_of_fails
    (possible : (D).Possible x (deliveryRecord setup timeouts leaks (some control)) .fails) :
    control.actor = none := by
  rcases possible.2 with ⟨_, member⟩ | ⟨_, same | ⟨_, same⟩⟩
  · have member : Passage.fails ∈ (DeliveryRecord.passage O horizon scheduler
      (deliveryRecord setup timeouts leaks (some control))).support := member
    change _ ∈ (match control.actor with
      | some who => PMF.pure _
      | none => _ : PMF (Passage _ _)).support at member
    cases acting : control.actor with
    | none => rfl
    | some who =>
        rw [acting] at member
        cases (PMF.mem_support_pure_iff _ _).mp member
  · cases same
  · cases same

/-- A failure lasts. -/
theorem disqualified_of_reaches {n : Nat} (reaches : (E).ReachesWithin n h h')
    (current : h.state = some control)
    (failed : control.execution.application.config.disqualified ≠ ∅) :
    ∃ later : (application setup timeouts leaks).Control, h'.state = some later ∧
      later.execution.application.config.disqualified ≠ ∅ := by
  induction reaches generalizing control with
  | refl _ _ => exact ⟨control, current, failed⟩
  | @step _ h _ joint legal after realized _ ih =>
      have realized : after ∈ ((application setup timeouts leaks).transition
        (initialDistribution setup) horizon scheduler (some control) joint).support := by
          rw [← current]
          exact realized
      cases after with
      | none =>
          obtain ⟨remaining, actor, execution⟩ := control
          rcases actor with _ | actor
          · rcases remaining with _ | remaining
            · cases (PMF.mem_support_pure_iff _ _).mp realized
            · obtain ⟨_, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp realized
              obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
              cases same
          · cases (PMF.mem_support_pure_iff _ _).mp realized
      | some next =>
          refine ih rfl fun clear => failed (Finset.subset_empty.mp ?_)
          rw [← clear]
          exact reactive_protocol_disqualified_mono timeouts leaks (initialDistribution setup)
            horizon
            scheduler control next joint realized

/-- **Everyone sees a failure.** -/
theorem delivery_visible {n : Nat}
    {later final : (E).History} (placed : (D).place h = some (x, d))
    (possible : (D).Possible x d .fails) (prior : later.prior = h) (lost : (D).place later = none)
    (reaches : (E).ReachesWithin n later final) :
    ¬ (D).Own who ((N).infoOf who final.trace) := by
  obtain ⟨control, current, failed⟩ : ∃ control : (application setup timeouts leaks).Control,
      later.state = some control ∧ control.execution.application.config.disqualified ≠ ∅ := by
    have moved : later ≠ (E).initHistory := by
      rintro rfl
      cases stand_none.symm.trans lost
    rcases place_cases placed with ⟨before, rfl, rfl⟩ | ⟨control, _, _, stands, rfl⟩
    · obtain ⟨after, trace⟩ := later
      cases trace with
      | start => exact (moved rfl).elim
      | @extend source _ earlier joint legal reached =>
      subst prior
      have before : source = none := before
      have placed : (D).place ⟨source, earlier⟩ = some (_, ⟨none, none⟩) := placed
      have still : joint = (E).noop := (E).eq_noop_of_legal_of_inactive legal fun who active => by
        rw [before] at active
        cases active
      subst still
      have member := (PMF.mem_support_map_iff (D).place _ _).mpr
        ⟨_, (ExecutionProtocol.History.mem_follow_support (h := ⟨source, earlier⟩) legal).mpr
          ⟨_, reached, rfl⟩, rfl⟩
      rw [follow_start (h := ⟨source, earlier⟩) placed before] at member
      obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      cases same.trans lost
    · rcases stands.later_cases moved prior with ⟨actor, _, acting, _, _⟩ |
        ⟨remaining, execution, command, next, rfl, reached, state⟩
      · cases acting.symm.trans (actor_of_fails possible)
      · obtain ⟨_, _, _, _, _, failed⟩ := stands.disqualified_of_lost reached
          ((congrArg (stand O) state).symm.trans ((stands.place_later moved prior).symm.trans lost))
        exact ⟨_, state, Finset.ne_empty_of_mem failed⟩
  have never : omits = false := by
    rcases possible_shape possible with ⟨never, _⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ |
      ⟨_, _, _, _, same⟩ | ⟨_, _, _, _, _, same⟩
    · exact never
    · cases same
    · split_ifs at same
    · cases same
    · cases same
  obtain ⟨last, current, failed⟩ := disqualified_of_reaches reaches current failed
  rintro ⟨h', x', d', acting, same⟩
  obtain ⟨control', _, _, turn, _⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.info turn.acting] at same
  have info := (bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon
    scheduler who final.trace
  by_cases active : last.actor = some who
  · have info : (N).infoOf who final.trace = some (last.execution.logs who,
        last.execution.observe (application setup timeouts leaks) who) :=
      info.trans (by rw [current]; exact ite_eq_left active)
    have view := congrArg Prod.snd (Option.some.inj (same.trans info))
    have contract : control'.execution.application.publicView =
        last.execution.application.publicView := congrArg (fun view => view.application.publicView)
          view
    refine failed (Eq.trans ?_ (turn.clear (O := O) never))
    exact (congrArg (fun view => view.observation.disqualifications.disqualified) contract).symm
  · have info : (N).infoOf who final.trace = none :=
      info.trans (by rw [current]; exact ite_eq_right active)
    cases same.trans info

end Vegas
