module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Automatic
public import Vegas.Game.OnePacket.Delivery.Lost
public import Vegas.Game.OnePacket.Delivery.Passing
public import Vegas.Game.OnePacket.Incentives.OwnerInfoSite
public import Vegas.Source.FailedBindingDeviation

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
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h h' : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x x' y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who other : Player}
  {d d' : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler

/-- What the player sees and what its key says, at its turn. -/
theorem delivery_view_eq (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d) :
    (D).view who ((N).infoOf who h.trace) = setup.intendedModel.infoOf who x.trace := by
  obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  rw [turn.info turn.acting, setup.intended_info]
  exact turn.view_eq

theorem delivery_key_eq (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d) :
    (D).key who ((N).infoOf who h.trace) = (D).keyOf d := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  rw [turn.info turn.acting]
  exact turn.key_eq

/-- **The key names the player.** -/
theorem delivery_owner (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    (acting' : (D).Acting other h' x' d') (same : (D).keyOf d' = (D).keyOf d) : other = who := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  obtain ⟨_, _, _, turn', rfl⟩ := atTurn_of_turn wellFormed acting'.1 acting'.2
  exact congrArg TurnKey.owner (Option.some.inj (turn'.key_of.symm.trans (same.trans turn.key_of)))

/-- **The key says nothing about the program that the player does not know.** -/
theorem delivery_knows (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    (acting' : (D).Acting who h' x' d') (same : (D).keyOf d' = (D).keyOf d)
    (seen : setup.intendedModel.infoOf who y.trace = setup.intendedModel.infoOf who x.trace) :
    (D).Fits y d' := by
  obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  obtain ⟨_, _, _, turn', rfl⟩ := atTurn_of_turn wellFormed acting'.1 acting'.2
  have shown_ := congrArg TurnKey.shown
    (Option.some.inj (turn'.key_of.symm.trans (same.trans turn.key_of)))
  rw [setup.intended_info, setup.intended_info] at seen
  have here := (turn.shown_of_observe seen).trans shown_.symm
  exact (DeliveryRecord.shown_of_unsent turn'.not_sent _).trans
    (here.trans (DeliveryRecord.shown_of_unsent turn'.not_sent _).symm)

/-- **A player knows when it has a turn.** -/
theorem delivery_aware (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    (placed : (D).place h' = some (x', d'))
    (same : (N).infoOf who h'.trace = (N).infoOf who h.trace) : d'.turn = some who := by
  classical
  obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  rw [turn.info turn.acting] at same
  rcases place_cases wellFormed placed with ⟨before, _, _⟩ | ⟨control', _, _, stands, rfl⟩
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
  (turn : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event)
include turn

theorem notOwed {point' : ProtocolState setup.program}
    (decoded : nativeDecodedState setup timeouts leaks (some control) = some point') :
    ¬ ProtocolState.OwesFailure who setup.program point' :=
  Option.some.inj (turn.decoded.symm.trans decoded) ▸
    ProtocolState.Intended.not_owesFailure who _ _ turn.intended

theorem pending : ∃ event, control.execution.application.config.cut.Ready event ∧
    ∀ message ∈ (application setup timeouts leaks).outputs (control.execution.logs who),
      message.payload.call.event? setup.informationGraph ≠ some event :=
  ⟨event, turn.ready, fun _ output => turn.unnamed output⟩

/-- **The values and candidates of a player** at its turns are those of the program, given
the packets it has sent. -/
theorem agree {control' : (application setup timeouts leaks).Control}
    {point' : ProtocolState setup.program} {event' : setup.informationGraph.EventId}
    (turn' : AtTurn setup timeouts leaks bounds horizon scheduler h' control' x' point' who event')
    (seen : ProtocolState.observe who setup.program point' =
      ProtocolState.observe who setup.program point)
    (outputs : (application setup timeouts leaks).outputs (control'.execution.logs who) =
      (application setup timeouts leaks).outputs (control.execution.logs who)) :
    setup.informationGraph.playerStore who control'.execution.application.config.store =
        setup.informationGraph.playerStore who control.execution.application.config.store ∧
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
  refine ⟨funext fun field => ?_, fun slot => ?_⟩
  · unfold EventGraph.playerStore
    split
    · rename_i visible
      exact store field visible
    · rfl
  · have settled := ownerSettled_of_trace turn.trace (fun _ => turn.notOwed) turn.pending
    have settled' := ownerSettled_of_trace turn'.trace (fun _ => turn'.notOwed) turn'.pending
    rw [outputs] at settled'
    cases slot with
    | prepared serial =>
        by_cases named : NamedSlot who ((application setup timeouts leaks).outputs
            (control.execution.logs who)) serial
        · obtain ⟨message, output, event, call⟩ := named
          obtain ⟨payload, layoutEq, value, stored, holds⟩ := stored_of_named turn.trace
            (fun _ => turn.notOwed) turn.pending output call
          obtain ⟨payload', layoutEq', value', stored', holds'⟩ := stored_of_named turn'.trace
            (fun _ => turn'.notOwed) turn'.pending (outputs ▸ output) call
          obtain rfl : payload = payload' := by
            cases layoutEq.symm.trans layoutEq'
            rfl
          unfold EventGraph.FieldRef.get? at stored stored'
          have visible := (privateTo_of_binding (field := .inr event) layoutEq).1
          rw [store (.inr event) visible, stored] at stored'
          cases stored'
          exact holds'.trans holds.symm
        · exact ((settled'.fresh serial).mpr named).trans ((settled.fresh serial).mpr named).symm
    | initial input =>
        rw [settled.initial, settled'.initial]
        have inputs : setup.informationGraph.fieldVisibleTo who (.inl input) →
            control'.execution.application.config.inputs input =
              control.execution.application.config.inputs input :=
          fun visible => Option.some.inj (store (.inl input) visible)
        have general : ∀ (kind : EventGraph.EventField Player L) (left right : kind.Value),
            (kind.VisibleTo who → left = right) →
              State.candidateOfValue who kind left = State.candidateOfValue who kind right := by
          intro kind left right same
          cases kind with
          | publicData | publication | privateInput => rfl
          | binding owner payload =>
              by_cases owned : owner = who
              · rw [same owned]
              · simp only [State.candidateOfValue, owned, ↓reduceIte]
        exact general _ _ _ inputs

end AtTurn

/-- **At a turn a player knows what it knows in the program, and its key.** -/
theorem delivery_tells (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    (acting' : (D).Acting who h' x' d')
    (seen : setup.intendedModel.infoOf who x'.trace = setup.intendedModel.infoOf who x.trace)
    (same : (D).keyOf d' = (D).keyOf d) :
    (N).infoOf who h'.trace = (N).infoOf who h.trace := by
  obtain ⟨control, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  obtain ⟨control', _, _, turn', rfl⟩ := atTurn_of_turn wellFormed acting'.1 acting'.2
  have key := Option.some.inj (turn'.key_of.symm.trans (same.trans turn.key_of))
  rw [setup.intended_info, setup.intended_info, turn.state, turn'.state] at seen
  have outputs : (application setup timeouts leaks).outputs (control'.execution.logs who) =
      (application setup timeouts leaks).outputs (control.execution.logs who) :=
    (turnKey_outputs ..).symm.trans ((congrArg TurnKey.outputs key).trans (turnKey_outputs ..))
  obtain ⟨store, candidates⟩ := turn.agree turn' (Option.some.inj seen) outputs
  have moved := ownerSwap_info_of_traces turn'.trace turn.trace (congrArg TurnKey.seen key)
    (congrArg TurnKey.turns key) (fun _ => turn'.notOwed) (fun _ => turn.notOwed) turn'.pending
    turn.pending
  rw [ownerSwap_info_of_agree store (funext candidates)] at moved
  rw [turn'.info turn'.acting, turn.info turn.acting]
  exact moved

/-- **After its first opportunity a delivery is late.** -/
theorem delivery_overdue (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d)
    (again : (D).prompt ((D).keyOf d) = none) : d.late = some who := by
  classical
  obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  by_cases before : (turnKey setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)
        (shown setup False x.state)).Again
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
theorem delivery_arrives (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {way : TurnAct bounds.candidateCount} (possible : (D).Possible x d ((D).act d way))
    (some_ : d.turn ≠ none) (first : (D).prompt ((D).keyOf d) = some way) :
    (∃ next, (D).act d way = .moves next) ∧
      (((D).act d way).Leads x y d' → d'.late = none) := by
  rcases possible_cases wellFormed possible with ⟨_, rfl, _⟩ | ⟨h, control, _, point, _, rfl,
    ⟨who, event, _, turn, _⟩ | ⟨_, _, idle, _⟩ | ⟨_, _, idle, _⟩⟩
  · exact (some_ rfl).elim
  · by_cases again : (turnKey setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)
          (shown setup False x.state)).Again
    · cases (turn.prompt_of_again again).symm.trans first
    · obtain rfl := Option.some.inj ((turn.prompt_of_first again).symm.trans first)
      rcases turn.act_cases .send with ⟨same, _⟩ | ⟨number, within, act⟩
      · cases same
      · obtain ⟨_, offered⟩ := turn.exists_offered
        obtain ⟨_, _, _, _, _, packet⟩ := turn.carries covers offered
          (turn.slot_lt capacity within)
        refine ⟨⟨_, act⟩, fun leads => ?_⟩
        have leads : ((DeliveryRecord.of (some (serviceRecord setup timeouts leaks control))
          x.state).act (.send : TurnAct bounds.candidateCount)).Leads x y d' := leads
        rw [act] at leads
        obtain ⟨_, _, rfl⟩ := leads
        refine Option.eq_none_iff_forall_ne_some.mpr fun other late => ?_
        rcases ServiceRecord.late_respond _ late with before | ⟨_, unsent, _⟩
        · obtain ⟨next, earlier, opened, acts, found, _⟩ :=
            (ServiceRecord.late_eq_some_iff _).mp before
          obtain ⟨ready, acts'⟩ := PublicView.ownTurn?_spec _ _ _ turn.own
          obtain rfl := PublicView.eventReady_unique opened ready
          obtain rfl := Option.some.inj (acts.symm.trans acts')
          have there := of_decide_eq_true (List.find?_some (p := fun turn : TurnRecord setup
            timeouts leaks => decide (turn.1.1.ownTurn? other = some next)) found)
          exact again ⟨earlier, List.mem_of_find?_eq_some found, there.trans turn.own.symm⟩
        · cases packet.trans unsent
  · exact (some_ idle).elim
  · exact (some_ idle).elim

/-- If a scheduler round leaves the regular histories, the owner of the open event has
failed. -/
theorem Stands.defaulted_of_lost (wellFormed : setup.WellFormed) {remaining : Nat}
    {execution next : (application setup timeouts leaks).Execution}
    (stands : Stands setup timeouts leaks bounds horizon scheduler h
      ⟨remaining + 1, none, execution⟩ x point y)
    {command : (application setup timeouts leaks).Command}
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support)
    (lost : roundPlace timeouts leaks x remaining execution command next = none) :
    ∃ event who, execution.application.publicView.EventReady event ∧
      setup.informationGraph.actor? event = some who ∧
        who ∈ next.application.config.defaulted := by
  by_contra none_
  have law := stands.round_law wellFormed command (by
    rintro event who rfl opened due acts _ _
    exact (none_ ⟨event, who, opened, acts, expired_defaulted opened due acts reached⟩).elim)
  have member : (none : Option (setup.intendedProtocol.History × DeliveryRecord setup timeouts
      leaks)) ∈ ((execution.environmentStep (application setup timeouts leaks) command).map
        (roundPlace timeouts leaks x remaining execution command)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, lost⟩
  rw [law, PMF.mem_support_bind_iff] at member
  obtain ⟨p, chosen, arrives⟩ := member
  rcases stands.passage_cases chosen with ⟨_, event, who, rfl, opened, due, acts⟩ |
    ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact none_ ⟨event, who, opened, acts, expired_defaulted opened due acts reached⟩
  · cases (PMF.mem_support_pure_iff _ _).mp arrives
  · obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp arrives
    cases same

/-- A failure lasts. -/
theorem defaulted_of_reaches {n : Nat} (reaches : (E).ReachesWithin n h h')
    (current : h.state = some control)
    (failed : control.execution.application.config.defaulted ≠ ∅) :
    ∃ later : (application setup timeouts leaks).Control, h'.state = some later ∧
      later.execution.application.config.defaulted ≠ ∅ := by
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
          exact reactive_protocol_defaulted_mono timeouts leaks (initialDistribution setup) horizon
            scheduler control next joint realized

/-- **Everyone sees a failure.** -/
theorem delivery_visible (wellFormed : setup.WellFormed) {n : Nat}
    {later final : (E).History} (placed : (D).place h = some (x, d)) (idle : d.turn = none)
    (prior : later.prior = h) (lost : (D).place later = none)
    (reaches : (E).ReachesWithin n later final) : ¬ (D).Own who ((N).infoOf who final.trace) := by
  obtain ⟨control, current, failed⟩ : ∃ control : (application setup timeouts leaks).Control,
      later.state = some control ∧ control.execution.application.config.defaulted ≠ ∅ := by
    have moved : later ≠ (E).initHistory := by
      rintro rfl
      cases lost
    rcases place_cases wellFormed placed with ⟨before, rfl, rfl⟩ | ⟨control, _, _, stands, rfl⟩
    · obtain ⟨after, trace⟩ := later
      cases trace with
      | start => exact (moved rfl).elim
      | @extend source _ earlier joint legal reached =>
      subst prior
      have before : source = none := before
      have placed : (D).place ⟨source, earlier⟩ = some (_, .of none none) := placed
      have still : joint = (E).noop := (E).eq_noop_of_legal_of_inactive legal fun who active => by
        rw [before] at active
        cases active
      subst still
      have member := (PMF.mem_support_map_iff (D).place _ _).mpr
        ⟨_, (ExecutionProtocol.History.mem_follow_support (h := ⟨source, earlier⟩) legal).mpr
          ⟨_, reached, rfl⟩, rfl⟩
      rw [follow_start (h := ⟨source, earlier⟩) before placed] at member
      obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      cases same.trans lost
    · rcases stands.later_cases moved prior with ⟨actor, action, acting, member, _, there⟩ |
        ⟨remaining, execution, command, next, rfl, reached, state, there⟩
      · obtain rfl := stands.silent_of_idle acting idle member
        cases lost.symm.trans (there.trans (stands.silent rfl))
      · obtain ⟨_, _, _, _, failed⟩ := stands.defaulted_of_lost wellFormed reached
          (there.symm.trans lost)
        exact ⟨_, state, Finset.ne_empty_of_mem failed⟩
  obtain ⟨last, current, failed⟩ := defaulted_of_reaches reaches current failed
  rintro ⟨h', x', d', acting, same⟩
  obtain ⟨control', _, _, turn, _⟩ := atTurn_of_turn wellFormed acting.1 acting.2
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
    refine failed (Eq.trans ?_ turn.clear)
    exact (congrArg (fun view => view.observation.defaults.defaulted) contract).symm
  · have info : (N).infoOf who final.trace = none :=
      info.trans (by rw [current]; exact ite_eq_right active)
    cases same.trans info

end Vegas
