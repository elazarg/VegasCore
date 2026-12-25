module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Late

@[expose] public section

/-! # Where passages lead

The passages that can happen at a place have few shapes (`Vegas.possible_cases`,
`Vegas.Stands.passage_cases`): the delivery fails, or the program stays and the service
record changes, or the program moves and the service record changes. From this follow the
laws about passages:

* a record determines what the program showed before (`Vegas.delivery_recalls`);
* only the player at its turn can make a delivery late (`Vegas.delivery_punctual`);
* while something is late, the next record does not depend on the hidden values
  (`Vegas.delivery_steady`).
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
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}
  {p : Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks)}

local notation "D" => delivery setup timeouts leaks bounds horizon scheduler

variable (setup timeouts leaks) in
/-- A round that keeps the program where it is. The submitted packets stay, and an event
is completed only by a packet that was submitted for it. -/
structure QuietRound (r : ServiceRecord setup timeouts leaks)
    (outside : (application setup timeouts leaks).EnvironmentView) : Prop where
  inputs : outside.network.inputs = r.outside.network.inputs
  order : outside.application.observation.completionOrder =
      r.contract.observation.completionOrder ∨
    ∃ event, r.contract.EventReady event ∧ r.Sent ∧
      outside.application.observation.completionOrder =
        r.contract.observation.completionOrder ++ [event]

/-- **The passages of a scheduler round.** -/
theorem Stands.passage_cases
    (stands : Stands setup timeouts leaks bounds horizon scheduler h control x point y)
    {shown : Option (Shown setup)} {command : (application setup timeouts leaks).Command}
    (member : p ∈ ((serviceRecord setup timeouts leaks control).passage shown command).support) :
    (p = .fails ∧ ∃ event who, command = .application (.expire event) ∧
        control.execution.application.publicView.EventReady event ∧
        control.execution.application.publicView.Due timeouts event ∧
          setup.informationGraph.actor? event = some who) ∨
      (∃ outside leaked, QuietRound setup timeouts leaks (serviceRecord setup timeouts leaks
          control) outside ∧
        p = stayAt ((serviceRecord setup timeouts leaks control).round command outside leaked)) ∨
      ∃ event, control.execution.application.publicView.EventReady event ∧
        setup.informationGraph.actor? event = none ∧
          p = moveTo fun shown => (serviceRecord setup timeouts leaks control).round command
            { control.execution.observeEnvironment (application setup timeouts leaks) with
              application := control.execution.application.publicView.complete event none
                (shownStore shown) } control.execution.network.leaked := by
  classical
  cases command with
  | wait =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
      exact Or.inr (Or.inl ⟨_, _, ⟨rfl, Or.inl rfl⟩, rfl⟩)
  | activate who =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact Or.inr (Or.inl ⟨_, _, ⟨rfl, Or.inl rfl⟩, rfl⟩)
  | «include» id =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
      refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
      have inputs : (control.execution.network.includePending id).2.inputs =
          control.execution.network.inputs := by
        unfold MessageNetwork.includePending
        split <;> rfl
      unfold ServiceRecord.included
      rw [serviceRecord_network]
      split
      · exact ⟨rfl, Or.inl rfl⟩
      · rename_i message found
        split
        · rename_i event chosen
          obtain ⟨named, conditions⟩ := Option.filter_eq_some_iff.mp chosen
          have opened := (of_decide_eq_true conditions).1
          refine ⟨inputs, Or.inr ⟨event, opened, ?_, rfl⟩⟩
          exact Option.isSome_iff_exists.mpr ⟨_, stands.openPacket_eq
            (stands.input_of_pending (List.mem_of_find?_eq_some found)) named
              ((control.execution.application.publicView_eventReady event).mp opened)⟩
        · exact ⟨inputs, Or.inl rfl⟩
  | application command =>
      cases command with
      | advanceClock =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
          exact ⟨rfl, Or.inl rfl⟩
      | expire event =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          split
          · rename_i failing
            obtain ⟨who, acts⟩ := Option.isSome_iff_exists.mp failing.2.2
            exact Or.inl ⟨rfl, event, who, rfl, failing.1, failing.2.1, acts⟩
          · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, Or.inl rfl⟩, rfl⟩)
      | executeSample event =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          split
          · rename_i samples
            exact Or.inr (Or.inr ⟨event, samples.1, samples.2, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, Or.inl rfl⟩, rfl⟩)

/-- **What can happen next**: the initial draw, or an act at a turn, or silence of a player
who has nothing to send, or a scheduler round. -/
theorem possible_cases (wellFormed : setup.WellFormed) (possible : (D).Possible x d p) :
    (x = setup.intendedProtocol.initHistory ∧ d = .of none none ∧
        p = moveTo (ServiceRecord.start horizon)) ∨
      ∃ h control before point, Stands setup timeouts leaks bounds horizon scheduler h control
          before point x ∧
        d = .of (some (serviceRecord setup timeouts leaks control)) x.state ∧
          ((∃ who event o, AtTurn setup timeouts leaks bounds horizon scheduler h control x
              point who event ∧ p = (D).act d o) ∨
            (∃ who, control.actor = some who ∧ d.turn = none ∧
              p = stayAt ((serviceRecord setup timeouts leaks control).respond who none)) ∨
            ∃ command, control.actor = none ∧ d.turn = none ∧
              p ∈ ((serviceRecord setup timeouts leaks control).passage d.shown command).support)
      := by
  obtain ⟨⟨h, placed, running⟩, next⟩ := possible
  rcases place_cases wellFormed placed with ⟨_, first, rfl⟩ | ⟨control, before, point, stands, rfl⟩
  · refine Or.inl ⟨first, rfl, ?_⟩
    rcases next with ⟨_, member⟩ | ⟨⟨_, turn⟩, _⟩
    · exact (PMF.mem_support_pure_iff _ _).mp member
    · cases turn
  · refine Or.inr ⟨h, control, before, point, stands, rfl, ?_⟩
    rcases next with ⟨idle, member⟩ | ⟨⟨who, turn⟩, same⟩
    · refine Or.inr ?_
      have member : p ∈ (match control.actor with
        | some who => PMF.pure (stayAt ((serviceRecord setup timeouts leaks control).respond who
            none))
        | none => (scheduler control.execution.environmentRecall
            (control.execution.observeEnvironment (application setup timeouts leaks))).bind
              ((serviceRecord setup timeouts leaks control).passage (DeliveryRecord.of
                (some (serviceRecord setup timeouts leaks control)) x.state).shown)).support :=
        member
      cases acting : control.actor with
      | some who =>
          rw [acting] at member
          exact Or.inl ⟨who, rfl, idle, (PMF.mem_support_pure_iff _ _).mp member⟩
      | none =>
          rw [acting] at member
          obtain ⟨command, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
          exact Or.inr ⟨command, rfl, idle, member⟩
    · obtain ⟨other, point', event, here, _⟩ := atTurn_of_turn wellFormed placed turn
      obtain rfl := Option.some.inj (stands.current.symm.trans here.current)
      obtain rfl := Option.some.inj (stands.decoded.symm.trans here.decoded)
      rcases same with same | ⟨way, same⟩
      · exact Or.inl ⟨who, event, none, here, same⟩
      · exact Or.inl ⟨who, event, some way, here, same⟩

omit [Fintype Player] in
/-- A round that completes nothing does not change what was sent for the open event. -/
theorem QuietRound.sent_iff {r : ServiceRecord setup timeouts leaks}
    {outside : (application setup timeouts leaks).EnvironmentView}
    (quiet : QuietRound setup timeouts leaks r outside)
    (same : outside.application.observation.completionOrder =
      r.contract.observation.completionOrder)
    {command : (application setup timeouts leaks).Command}
    {leaked : Player → List (Message Player (WitnessedPacket setup.informationGraph))} :
    (r.round command outside leaked).Sent ↔ r.Sent := by
  unfold ServiceRecord.Sent
  change (openPacket outside.network.inputs outside.application).isSome ↔ _
  rw [quiet.inputs, openPacket_congr (second := r.contract) same]

/-- A record after a passage that keeps the program. -/
theorem recalls_stayAt {r : ServiceRecord setup timeouts leaks}
    {y' : setup.intendedProtocol.History} {d' : DeliveryRecord setup timeouts leaks}
    (sent : r.Sent → ∃ s ∈ d.service, s.Sent)
    (here : shown setup (∃ r ∈ d.service, r.Sent) x.state = d.shown)
    (leads : (D).Leads (stayAt r) x y d')
    (fits : shown setup (∃ r ∈ d'.service, r.Sent) y'.state = d'.shown) :
    shown setup (∃ r ∈ d.service, r.Sent) y'.state = d.shown ∧
      (D).Leads (stayAt r) y' y' d' := by
  obtain ⟨rfl, rfl⟩ := leads
  exact ⟨(shown_mono (fun ⟨s, member, after⟩ => sent (Option.some.inj member ▸ after)) fits).trans
    here, rfl, DeliveryRecord.ext rfl fits.symm⟩

/-- A record after a passage that moves the program. -/
theorem recalls_moveTo (wellFormed : setup.WellFormed)
    {r : Option (Shown setup) → ServiceRecord setup timeouts leaks}
    {y' : setup.intendedProtocol.History} {d' : DeliveryRecord setup timeouts leaks}
    (here : shown setup (∃ r ∈ d.service, r.Sent) x.state = d.shown)
    (leads : (D).Leads (moveTo r) x y d')
    (fits : shown setup (∃ r ∈ d'.service, r.Sent) y'.state = d'.shown) :
    shown setup (∃ r ∈ d.service, r.Sent) y'.prior.state = d.shown ∧
      (D).Leads (moveTo r) y'.prior y' d' := by
  obtain ⟨onward, rfl⟩ := leads
  obtain ⟨moved, rfl⟩ := (Outline.complete_onward _).mp onward
  obtain ⟨moved', before⟩ := shown_prior wellFormed moved fits.symm
  refine ⟨(shown_mono False.elim before.symm).trans here,
    (Outline.complete_onward _).mpr ⟨moved', rfl⟩, ?_⟩
  have open_ := shown_mono (late := True) (fun _ => trivial) fits
  refine DeliveryRecord.ext (congrArg (fun shown => some (r shown)) open_.symm) ?_
  refine fits.symm.trans ?_
  change shown setup (∃ s ∈ some (r (shown setup True y.state)), s.Sent) y'.state =
    shown setup (∃ s ∈ some (r (shown setup True y'.state)), s.Sent) y'.state
  rw [open_]

theorem delivery_fits (wellFormed : setup.WellFormed) (placed : (D).place h = some (x, d)) :
    (D).Fits x d := by
  rcases place_cases wellFormed placed with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

/-- **The shapes of the passages that can happen.** -/
theorem possible_shape (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (possible : (D).Possible x d p) :
    p = .fails ∨ (∃ s, (s.Sent → ∃ r ∈ d.service, r.Sent) ∧
          ((∃ r ∈ d.service, r.Sent) → s.Sent ∨ s.late = none) ∧ p = stayAt s) ∨
      (∃ s, (∀ shown, (s shown).late = none) ∧ p = moveTo s) ∨
      ∃ s, s.Sent ∧ (∃ h control point who event, AtTurn setup timeouts leaks bounds horizon
        scheduler h control x point who event ∧
          d = .of (some (serviceRecord setup timeouts leaks control)) x.state) ∧
            p = moveTo fun _ => s := by
  have never : ∀ {r : ServiceRecord setup timeouts leaks}, (∀ who, r.late = some who → False) →
      r.late = none := fun none_ => Option.eq_none_iff_forall_ne_some.mpr none_
  have silent : ∀ {r : ServiceRecord setup timeouts leaks} {x : setup.ProtocolState} {who p},
      p = stayAt (r.respond who none) → ∃ s : ServiceRecord setup timeouts leaks,
        (s.Sent → ∃ t ∈ (DeliveryRecord.of (some r) x).service, t.Sent) ∧
          ((∃ t ∈ (DeliveryRecord.of (some r) x).service, t.Sent) → s.Sent ∨ s.late = none) ∧
            p = stayAt s := by
    intro r x who p same
    refine ⟨_, ?_, ?_, same⟩
    · exact fun after => ⟨_, rfl, after⟩
    · rintro ⟨_, same, before⟩
      obtain rfl := Option.some.inj same
      exact Or.inl before
  rcases possible_cases wellFormed possible with ⟨_, _, rfl⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨who, event, way, turn, rfl⟩ | ⟨who, _, _, rfl⟩ | ⟨command, _, _, member⟩⟩
  · refine Or.inr (Or.inr (Or.inl ⟨_, fun shown => never fun who late => ?_, rfl⟩))
    obtain ⟨_, _, _, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    cases found
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨number, within, act⟩
    · exact Or.inr (Or.inl (silent act))
    · refine Or.inr (Or.inr (Or.inr ⟨_, ?_, ⟨_, _, _, _, _, turn, rfl⟩, act⟩))
      obtain ⟨_, offered⟩ := turn.exists_offered
      obtain ⟨_, _, _, named, _, packet⟩ := turn.carries covers offered
        (turn.slot_lt capacity within)
      rw [← packet]
      exact turn.sent_submitted named
  · exact Or.inr (Or.inl (silent rfl))
  · rcases stands.passage_cases member with ⟨rfl, _⟩ | ⟨_, _, quiet, rfl⟩ | ⟨event, ready, _, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩)
      · rcases quiet.order with same | ⟨_, _, sent, _⟩
        · exact fun after => ⟨_, rfl, (quiet.sent_iff same).mp after⟩
        · exact fun _ => ⟨_, rfl, sent⟩
      · rintro ⟨_, same, before⟩
        obtain rfl := Option.some.inj same
        rcases quiet.order with same | ⟨event, ready, _, order⟩
        · exact Or.inl ((quiet.sent_iff same).mpr before)
        · exact Or.inr (never fun who late => stands.late_completed late ready rfl order)
    · refine Or.inr (Or.inr (Or.inl ⟨_, ?_, rfl⟩))
      exact fun shown => never fun who late => stands.late_completed late ready rfl rfl

/-- **What a record recalls.** -/
theorem delivery_recalls (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {y' : setup.intendedProtocol.History} {d' : DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d p) (leads : (D).Leads p x y d') (fits : (D).Fits y' d') :
    ∃ x' z, (D).Fits x' d ∧ (D).Leads p x' z d' ∧ (D).spot z = (D).spot y' := by
  have here := delivery_fits wellFormed possible.1.choose_spec.1
  rcases possible_shape wellFormed covers capacity possible with rfl | ⟨s, sent, _, rfl⟩ |
    ⟨s, _, rfl⟩ | ⟨s, _, _, rfl⟩
  · exact leads.elim
  · obtain ⟨fits, leads⟩ := recalls_stayAt sent here leads fits
    exact ⟨y', y', fits, leads, rfl⟩
  · obtain ⟨fits, leads⟩ := recalls_moveTo wellFormed here leads fits
    exact ⟨y'.prior, y', fits, leads, rfl⟩
  · obtain ⟨fits, leads⟩ := recalls_moveTo wellFormed here leads fits
    exact ⟨y'.prior, y', fits, leads, rfl⟩

/-- **While something is late, the next record does not depend on the hidden values.** -/
theorem delivery_steady (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {x' y' : setup.intendedProtocol.History} {r r' : DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d p) (possible' : (D).Possible x' d p)
    (leads : (D).Leads p x y r) (leads' : (D).Leads p x' y' r') :
    r = r' ∨ (r.late = none ∧ r'.late = none) := by
  have same : shown setup (∃ r ∈ d.service, r.Sent) x.state =
      shown setup (∃ r ∈ d.service, r.Sent) x'.state :=
    (delivery_fits wellFormed possible.1.choose_spec.1).trans
      (delivery_fits wellFormed possible'.1.choose_spec.1).symm
  rcases possible_shape wellFormed covers capacity possible with rfl | ⟨s, _, sent, rfl⟩ |
    ⟨s, prompt, rfl⟩ | ⟨s, sent, ⟨h, control, point, who, event, turn, service⟩, rfl⟩
  · exact leads.elim
  · obtain ⟨rfl, rfl⟩ := leads
    obtain ⟨rfl, rfl⟩ := leads'
    by_cases late : s.late = none
    · exact Or.inr ⟨late, late⟩
    · exact Or.inl (DeliveryRecord.ext rfl (shown_mono (fun before =>
        ⟨s, rfl, (sent before).resolve_right late⟩) same))
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨_, rfl⟩ := leads'
    exact Or.inr ⟨prompt _, prompt _⟩
  · obtain ⟨onward, rfl⟩ := leads
    obtain ⟨onward', rfl⟩ := leads'
    obtain ⟨moved, rfl⟩ := (Outline.complete_onward _).mp onward
    obtain ⟨moved', rfl⟩ := (Outline.complete_onward _).mp onward'
    refine Or.inl (DeliveryRecord.ext rfl (shown_mono (fun _ => ⟨s, rfl, sent⟩)
      (shown_after wellFormed moved moved' turn.state (position_of_ready turn.ready turn.decoded)
        (by rw [turn.owned]; simp) (shown_mono ?_ same))))
    rintro ⟨t, member, before⟩
    rw [service] at member
    exact turn.not_sent (Option.some.inj member ▸ before)

/-- A player who has sent the packet for the open event did so at an earlier turn. -/
theorem Replayed.earlier_turn
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {event : setup.informationGraph.EventId}
    (own : control.execution.application.publicView.ownTurn? who = some event)
    (sent : (serviceRecord setup timeouts leaks control).Sent) :
    ∃ turn ∈ (serviceRecord setup timeouts leaks control).turns who,
      turn.1.1.ownTurn? who = some event := by
  obtain ⟨message, first⟩ := Option.isSome_iff_exists.mp sent
  obtain ⟨input, other, named, opened⟩ := openPacket_names first
  obtain ⟨ready, acts⟩ := PublicView.ownTurn?_spec _ who event own
  obtain rfl := PublicView.eventReady_unique opened ready
  obtain ⟨entry, member, _, turn⟩ := stands.exists_turn_of_input input named
  obtain rfl : message.sender = who := Option.some.inj
    ((PublicView.ownTurn?_spec _ _ _ turn).2.symm.trans acts)
  exact ⟨_, List.mem_map.mpr ⟨entry, member, rfl⟩, turn⟩

/-- **Only the player at its turn can make a delivery late.** -/
theorem delivery_punctual (wellFormed : setup.WellFormed)
    {d' : DeliveryRecord setup timeouts leaks} (possible : (D).Possible x d p)
    (leads : (D).Leads p x y d') (late : d'.late = some who) :
    d.late = some who ∨ d.turn = some who := by
  classical
  have respond : ∀ {r : ServiceRecord setup timeouts leaks} {actor packet},
      d.service = some r → (r.respond actor packet).late = some who →
        ((r.contract.ownTurn? actor).isSome → (∀ event, r.contract.ownTurn? actor = some event →
          ∀ turn ∈ r.turns actor, turn.1.1.ownTurn? actor ≠ some event) →
            d.turn = some actor) → d.late = some who ∨ d.turn = some who := by
    intro r actor packet service late here
    rcases r.late_respond late with before | ⟨rfl, _, own, first⟩
    · left
      unfold DeliveryRecord.late
      rw [service]
      exact before
    · exact Or.inr (here own first)
  rcases possible_cases wellFormed possible with ⟨_, _, rfl⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨actor, event, way, turn, same⟩ | ⟨actor, acting, idle, rfl⟩ | ⟨command, _, _, member⟩⟩
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨_, _, _, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    cases found
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨_, _, act⟩
    · rw [same.trans act] at leads
      obtain ⟨_, rfl⟩ := leads
      exact respond rfl late fun _ _ => turn.turn_eq
    · rw [same.trans act] at leads
      obtain ⟨_, rfl⟩ := leads
      exact respond rfl late fun _ _ => turn.turn_eq
  · obtain ⟨_, rfl⟩ := leads
    refine respond rfl late fun own first => ?_
    obtain ⟨event, own'⟩ := Option.isSome_iff_exists.mp own
    by_cases sent : (serviceRecord setup timeouts leaks control).Sent
    · obtain ⟨turn, member, again⟩ := stands.earlier_turn own' sent
      exact (first event own' turn member again).elim
    · change (if _ then _ else _) = _
      rw [ite_eq_right sent]
      exact Option.filter_eq_some_iff.mpr ⟨acting, decide_eq_true own⟩
  · rcases stands.passage_cases member with ⟨rfl, _⟩ | ⟨_, _, quiet, rfl⟩ | ⟨event, ready, _, rfl⟩
    · exact leads.elim
    · obtain ⟨_, rfl⟩ := leads
      rcases quiet.order with order | ⟨event, ready, _, order⟩
      · exact Or.inl ((ServiceRecord.late_round _ order).symm.trans late)
      · exact (stands.late_completed late ready rfl order).elim
    · obtain ⟨_, rfl⟩ := leads
      exact (stands.late_completed late ready rfl rfl).elim

end Vegas
