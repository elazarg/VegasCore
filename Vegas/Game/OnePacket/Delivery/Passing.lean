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

/-- What the contract shows is what the program shows at the point that it has reached. -/
theorem Replayed.shown_eq
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point) :
    (deliveryRecord setup timeouts leaks (some control)).shown = shown setup x.state := by
  obtain ⟨_, invariant⟩ := invariant_of_trace stands.rawTrace
  rw [stands.record, stands.state]
  exact congrArg (fun observation => some (Shown.mk observation _))
    (publicObserve_eq_of_decoded invariant.reachable stands.decoded)

/-- **A record fits the program history where it is.** -/
theorem delivery_fits (wellFormed : setup.WellFormed) (placed : (D).place h = some (x, d)) :
    (D).Fits x d := by
  classical
  rcases place_cases wellFormed placed with ⟨_, rfl, rfl⟩ | ⟨control, before, _, stands, rfl⟩
  · exact ⟨_, rfl, (ite_eq_right (by rintro ⟨_, none_, _⟩; cases none_)).mpr rfl⟩
  · refine ⟨before, stands.shown_eq.symm, ?_⟩
    have moved := stands.sent
    cases sent : openPacket control.execution.network.inputs
        control.execution.application.publicView with
    | none =>
        refine (ite_eq_right ?_).mpr (Stands.eq_of_unsent moved sent)
        rintro ⟨_, same, sent'⟩
        obtain rfl := Option.some.inj same
        exact Option.not_isSome_iff_eq_none.mpr sent sent'
    | some message =>
        refine (ite_eq_left ⟨_, rfl, Option.isSome_iff_exists.mpr ⟨_, sent⟩⟩).mpr ?_
        simp only [withSent, sentChoice?, sent, Option.map_some, Option.elim_some] at moved
        obtain ⟨legal, reached, same⟩ := ahead?_eq_some moved
        rw [Outline.complete_onward, same]
        exact ⟨ExecutionProtocol.History.extend_ne_initHistory _ legal reached, rfl⟩

omit [Fintype Player] in
variable (d) in
/-- The service record that a completed event leaves shows what the public observes then, and
everything is new: nothing is sent, and nothing is late. -/
structure Renews
    (r : setup.informationGraph.PublicObservation → ServiceRecord setup timeouts leaks) : Prop where
  observes : ∀ observation, (r observation).contract.observation = observation
  new : ∀ {y : setup.intendedProtocol.History} {after}, y ≠ setup.intendedProtocol.initHistory →
    shown setup y.prior.state = d.shown → shown setup y.state = some after →
      ¬ (r after.observation).Sent ∧ (r after.observation).late = none

namespace Renews

variable {r : setup.informationGraph.PublicObservation → ServiceRecord setup timeouts leaks}
  {d' : DeliveryRecord setup timeouts leaks}

omit [Fintype Player] in
theorem shown_reaching (renews : Renews d r) (x : setup.intendedProtocol.History) :
    (reaching r x).shown = shown setup x.state := by
  unfold DeliveryRecord.shown reaching
  cases shown setup x.state with
  | none => rfl
  | some after => exact congrArg some (Shown.ext (renews.observes _) rfl)

omit [Fintype Player] in
theorem reaching_new (renews : Renews d r) (moved : x ≠ setup.intendedProtocol.initHistory)
    (before : shown setup x.prior.state = d.shown) :
    ¬ (reaching r x).Sent ∧ (reaching r x).late = none := by
  cases after : shown setup x.state with
  | none => simp [reaching, after, DeliveryRecord.Sent, DeliveryRecord.late]
  | some after' =>
      simpa [reaching, after, DeliveryRecord.Sent, DeliveryRecord.late] using
        renews.new moved before after

open Classical in
/-- Where the passage leads in which the contract completes the open event. The program has
moved before, if a player sent its choice, and otherwise it moves now. -/
theorem leads (fits : (D).Fits x d) (leads : (D).Leads
      (if d.Sent then .stays (reaching r) else .moves (reaching r)) x y d') :
    y ≠ setup.intendedProtocol.initHistory ∧ shown setup y.prior.state = d.shown ∧
      d' = reaching r y := by
  obtain ⟨reached, shows, here⟩ := fits
  split at leads
  · rename_i sent
    obtain ⟨rfl, rfl⟩ := leads
    obtain ⟨moved, rfl⟩ := (Outline.complete_onward _).mp ((ite_eq_left sent).mp here)
    exact ⟨moved, shows, rfl⟩
  · rename_i unsent
    obtain ⟨onward, rfl⟩ := leads
    obtain ⟨moved, rfl⟩ := (Outline.complete_onward _).mp onward
    obtain rfl := (ite_eq_right unsent).mp here
    exact ⟨moved, shows, rfl⟩

end Renews

variable (setup timeouts leaks) in
/-- A round in which nothing is submitted and nothing is completed. -/
structure QuietRound (r : ServiceRecord setup timeouts leaks)
    (outside : (application setup timeouts leaks).EnvironmentView) : Prop where
  inputs : outside.network.inputs = r.outside.network.inputs
  observation : outside.application.observation = r.contract.observation

/-- **A round that completes the open event renews the record.** -/
theorem Replayed.renews
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {command : (application setup timeouts leaks).Command}
    {network : MessageNetwork.PublicView Player (WitnessedPacket setup.informationGraph)}
    (inputs : network.inputs = control.execution.network.inputs)
    {accepted : AcceptedHandles setup.informationGraph}
    {receipts : List (MessageId Player × Bool)} :
    Renews (deliveryRecord setup timeouts leaks (some control))
      ((serviceRecord setup timeouts leaks control).completing command network accepted
        receipts) where
  observes _ := rfl
  new := by
    intro y after moved before shows
    have view := stands.shown_eq
    rw [view, stands.state] at before
    cases prior : y.prior.state with
    | none => rw [prior] at before; cases before
    | some p =>
        refine stands.completed_new inputs rfl fun event old => mem_order_next moved prior shows ?_
          old
        rw [prior] at before
        rw [stands.record, stands.state, ← before] at view
        exact congrArg (fun shown => shown.observation.completionOrder) (Option.some.inj view)

open Classical in
/-- **The passages of a scheduler round.** -/
theorem Stands.passage_cases
    (stands : Stands setup timeouts leaks bounds horizon scheduler h control x point y)
    {toOpen : Option (Raw L)} {command : (application setup timeouts leaks).Command}
    (member : p ∈ ((serviceRecord setup timeouts leaks control).passage toOpen command).support) :
    (p = .fails ∧ ∃ event who, command = .application (.expire event) ∧
        control.execution.application.publicView.EventReady event ∧
        control.execution.application.publicView.Due timeouts event ∧
          setup.informationGraph.actor? event = some who) ∨
      (∃ outside leaked, QuietRound setup timeouts leaks (serviceRecord setup timeouts leaks
          control) outside ∧ p = stayAt ((serviceRecord setup timeouts leaks control).round command
            outside leaked) toOpen) ∨
      ∃ r, Renews (deliveryRecord setup timeouts leaks (some control)) r ∧
        (((serviceRecord setup timeouts leaks control).Sent ∧ p = .stays (reaching r)) ∨
          ¬ (serviceRecord setup timeouts leaks control).Sent ∧ p = .moves (reaching r) ∧
            ∃ event, control.execution.application.publicView.EventReady event ∧
              setup.informationGraph.actor? event = none) := by
  cases command with
  | wait =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
      exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
  | activate who =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
  | «include» id =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
      have inputs : (control.execution.network.includePending id).2.inputs =
          control.execution.network.inputs := by
        unfold MessageNetwork.includePending
        split <;> rfl
      unfold ServiceRecord.including
      rw [serviceRecord_network]
      split
      · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
      · rename_i message found
        split
        · rename_i event chosen
          obtain ⟨named, conditions⟩ := Option.filter_eq_some_iff.mp chosen
          have opened := (of_decide_eq_true conditions).1
          refine Or.inr (Or.inr ⟨_, stands.renews inputs, Or.inl ⟨?_, rfl⟩⟩)
          exact Option.isSome_iff_exists.mpr ⟨_, stands.openPacket_eq
            (stands.input_of_pending (List.mem_of_find?_eq_some found)) named
              ((control.execution.application.publicView_eventReady event).mp opened)⟩
        · refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
          exact ⟨inputs, rfl⟩
  | application command =>
      cases command with
      | advanceClock =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
          exact ⟨rfl, rfl⟩
      | expire event =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          split
          · rename_i failing
            obtain ⟨who, acts⟩ := Option.isSome_iff_exists.mp failing.2.2
            exact Or.inl ⟨rfl, event, who, rfl, failing.1, failing.2.1, acts⟩
          · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
      | executeSample event =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          split
          · rename_i samples
            refine Or.inr (Or.inr ⟨_, stands.renews rfl, Or.inr ⟨?_, rfl, event, samples⟩⟩)
            exact Option.not_isSome_iff_eq_none.mpr (stands.openPacket_sample
              ((control.execution.application.publicView_eventReady event).mp samples.1) samples.2)
          · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)

/-- **What can happen next**: the initial draw, or an act at a turn, or silence of a player
who has nothing to send, or a scheduler round. -/
theorem possible_cases (wellFormed : setup.WellFormed) (possible : (D).Possible x d p) :
    (x = setup.intendedProtocol.initHistory ∧ d = ⟨none, none⟩ ∧
        p = .moves (reaching (ServiceRecord.start horizon))) ∨
      ∃ h control before point, Stands setup timeouts leaks bounds horizon scheduler h control
          before point x ∧
        d = deliveryRecord setup timeouts leaks (some control) ∧
          ((∃ who event o, AtTurn setup timeouts leaks bounds horizon scheduler h control x
              point who event ∧ p = (D).act d o) ∨
            (∃ who, control.actor = some who ∧ d.turn = none ∧
              p = stayAt ((serviceRecord setup timeouts leaks control).respond who none)
                d.toOpen) ∨
            ∃ command, control.actor = none ∧ d.turn = none ∧
              p ∈ ((serviceRecord setup timeouts leaks control).passage d.toOpen command).support)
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
            none) (deliveryRecord setup timeouts leaks (some control)).toOpen)
        | none => (scheduler control.execution.environmentRecall
            (control.execution.observeEnvironment (application setup timeouts leaks))).bind
              ((serviceRecord setup timeouts leaks control).passage
                (deliveryRecord setup timeouts leaks (some control)).toOpen)).support :=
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
/-- A quiet round does not change what was sent for the open event. -/
theorem QuietRound.sent_iff {r : ServiceRecord setup timeouts leaks}
    {outside : (application setup timeouts leaks).EnvironmentView}
    (quiet : QuietRound setup timeouts leaks r outside)
    {command : (application setup timeouts leaks).Command}
    {leaked : Player → List (Message Player (WitnessedPacket setup.informationGraph))} :
    (r.round command outside leaked).Sent ↔ r.Sent := by
  unfold ServiceRecord.Sent
  change (openPacket outside.network.inputs outside.application).isSome ↔ _
  rw [quiet.inputs, openPacket_congr (second := r.contract)
    (congrArg EventPublicObservation.completionOrder quiet.observation)]

open Classical in
/-- **The shapes of the passages that can happen.** -/
theorem possible_shape (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (possible : (D).Possible x d p) :
    p = .fails ∨
      (∃ d', d'.shown = d.shown ∧ (d'.Sent ↔ d.Sent) ∧ p = .stays fun _ => d') ∨
      (∃ r, Renews d r ∧
        p = if d.Sent then .stays (reaching r) else .moves (reaching r)) ∨
      ∃ d', d'.shown = d.shown ∧ d'.Sent ∧ ¬ d.Sent ∧ p = .moves fun _ => d' := by
  have sent_iff {r : ServiceRecord setup timeouts leaks} {toOpen} :
      (DeliveryRecord.mk (some r) toOpen).Sent ↔ r.Sent :=
    ⟨fun ⟨_, same, sent⟩ => Option.some.inj same ▸ sent, fun sent => ⟨r, rfl, sent⟩⟩
  have silent {r : ServiceRecord setup timeouts leaks} {who : Player} {toOpen} :
      (DeliveryRecord.mk (some (r.respond who none)) toOpen).Sent ↔
        (DeliveryRecord.mk (some r) toOpen).Sent :=
    sent_iff.trans (show (r.respond who none).Sent ↔ _ from (sent_iff (r := r)).symm)
  rcases possible_cases wellFormed possible with ⟨_, rfl, rfl⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨who, event, way, turn, rfl⟩ | ⟨who, _, _, rfl⟩ | ⟨command, _, _, member⟩⟩
  · refine Or.inr (Or.inr (Or.inl ⟨_, ⟨fun _ => rfl, fun _ _ _ => ⟨?_, ?_⟩⟩,
      (ite_eq_right ?_).symm⟩))
    · exact fun sent => by cases sent
    · refine Option.eq_none_iff_forall_ne_some.mpr fun who late => ?_
      obtain ⟨_, _, _, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
      cases found
    · rintro ⟨_, none_, _⟩
      cases none_
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨number, within, act⟩
    · exact Or.inr (Or.inl ⟨_, by rw [turn.record]; rfl,
        by rw [turn.record]; exact silent, act⟩)
    · refine Or.inr (Or.inr (Or.inr ⟨_, by rw [turn.record]; rfl, sent_iff.mpr ?_,
        by rw [turn.record, sent_iff]; exact turn.not_sent, act⟩))
      obtain ⟨_, offered⟩ := turn.exists_offered
      obtain ⟨_, _, _, named, _, packet⟩ := turn.carries covers offered
        (turn.slot_lt capacity within)
      rw [← packet]
      exact turn.sent_submitted named
  · refine Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩)
    · rfl
    · exact silent
  · rcases stands.passage_cases member with ⟨rfl, _⟩ | ⟨_, _, quiet, rfl⟩ |
      ⟨r, renews, ⟨sent, rfl⟩ | ⟨unsent, rfl, _⟩⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨_, ?_, by rw [stands.record, sent_iff, sent_iff, quiet.sent_iff], rfl⟩)
      exact congrArg (fun observation => some (Shown.mk observation _)) quiet.observation
    · exact Or.inr (Or.inr (Or.inl ⟨r, renews, (ite_eq_left ⟨_, rfl, sent⟩).symm⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨r, renews, (ite_eq_right ?_).symm⟩))
      exact fun sent => unsent (sent_iff.mp (stands.record ▸ sent))

/-- **What a record recalls.** -/
theorem delivery_recalls (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {y' : setup.intendedProtocol.History} {d' : DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d p) (leads : (D).Leads p x y d') (fits : (D).Fits y' d') :
    ∃ x' z, (D).Fits x' d ∧ (D).Leads p x' z d' ∧ (D).spot z = (D).spot y' := by
  classical
  have here := delivery_fits wellFormed possible.1.choose_spec.1
  rcases possible_shape wellFormed covers capacity possible with rfl | ⟨_, shows, sent, rfl⟩ |
    ⟨r, renews, rfl⟩ | ⟨_, shows, sent, unsent, rfl⟩
  · exact leads.elim
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨reached, before, after⟩ := fits
    refine ⟨y', y', ⟨reached, before.trans shows, ?_⟩, ⟨rfl, rfl⟩, rfl⟩
    simpa only [sent] using after
  · obtain ⟨moved, before, rfl⟩ := Renews.leads here leads
    obtain ⟨reached, shows, after⟩ := fits
    obtain rfl := (ite_eq_right (renews.reaching_new moved before).1).mp after
    rw [renews.shown_reaching] at shows
    obtain ⟨moved', prior⟩ := shown_prior wellFormed moved shows.symm
    have onward := (Outline.complete_onward setup.intendedModel).mpr ⟨moved', rfl⟩
    have same : reaching r y = reaching r reached := by simp only [reaching, shows]
    by_cases sent : d.Sent
    · refine ⟨reached, reached, ⟨_, prior.symm.trans before, (ite_eq_left sent).mpr onward⟩,
        ?_, rfl⟩
      rw [ite_eq_left sent]
      exact ⟨rfl, same⟩
    · refine ⟨reached.prior, reached, ⟨_, prior.symm.trans before,
        (ite_eq_right sent).mpr rfl⟩, ?_, rfl⟩
      rw [ite_eq_right sent]
      exact ⟨onward, same⟩
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨reached, before, after⟩ := fits
    exact ⟨reached, y', ⟨reached, before.trans shows, (ite_eq_right unsent).mpr rfl⟩,
      ⟨(ite_eq_left sent).mp after, rfl⟩, rfl⟩

/-- **While something is late, the next record does not depend on the hidden values.** -/
theorem delivery_steady (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {x' y' : setup.intendedProtocol.History} {r r' : DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d p) (possible' : (D).Possible x' d p)
    (leads : (D).Leads p x y r) (leads' : (D).Leads p x' y' r') :
    r = r' ∨ (r.late = none ∧ r'.late = none) := by
  classical
  have here := delivery_fits wellFormed possible.1.choose_spec.1
  have here' := delivery_fits wellFormed possible'.1.choose_spec.1
  rcases possible_shape wellFormed covers capacity possible with rfl | ⟨_, _, _, rfl⟩ |
    ⟨r, renews, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact leads.elim
  · exact Or.inl (leads.2.trans leads'.2.symm)
  · obtain ⟨moved, before, rfl⟩ := Renews.leads here leads
    obtain ⟨moved', before', rfl⟩ := Renews.leads here' leads'
    exact Or.inr ⟨(renews.reaching_new moved before).2, (renews.reaching_new moved' before').2⟩
  · exact Or.inl (leads.2.trans leads'.2.symm)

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
    obtain ⟨_, _, late⟩ := Option.bind_eq_some_iff.mp late
    obtain ⟨_, shows, rfl⟩ := Option.map_eq_some_iff.mp ‹_ = some _›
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
  · have here := delivery_fits wellFormed possible.1.choose_spec.1
    have none_ {r} (renews : Renews (deliveryRecord setup timeouts leaks (some control)) r)
        (leads : (D).Leads (if (deliveryRecord setup timeouts leaks (some control)).Sent then
          .stays (reaching r) else .moves (reaching r)) x y d') : False := by
      obtain ⟨moved, before, rfl⟩ := Renews.leads here leads
      cases (renews.reaching_new moved before).2.symm.trans late
    rcases stands.passage_cases member with ⟨rfl, _⟩ | ⟨_, _, quiet, rfl⟩ |
      ⟨r, renews, ⟨sent, rfl⟩ | ⟨unsent, rfl, _⟩⟩
    · exact leads.elim
    · obtain ⟨_, rfl⟩ := leads
      exact Or.inl ((ServiceRecord.late_round _
        (congrArg EventPublicObservation.completionOrder quiet.observation)).symm.trans late)
    · exact (none_ renews (by rw [ite_eq_left ⟨_, rfl, sent⟩]; exact leads)).elim
    · refine (none_ renews ?_).elim
      rw [ite_eq_right fun ⟨_, same, sent⟩ => unsent (Option.some.inj same ▸ sent)]
      exact leads

end Vegas
