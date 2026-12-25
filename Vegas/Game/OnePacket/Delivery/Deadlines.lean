module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Lost
public import Vegas.Game.OnePacket.Delivery.Passing
public import Vegas.Game.OnePacket.History.Settlement

@[expose] public section

/-! # Only a late player fails

An event expires at its deadline. By then its owner has had a turn, by the opportunity
condition. If the owner sent its packet at the first turn, the packet was acceptable
(`Vegas.Replayed.acceptable`) and early enough, so protected inclusion delivered it before
the deadline (`Vegas.Replayed.withinDeadline`). Hence an expiry fails only an owner who let
its first turn pass (`Vegas.delivery_fails`).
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
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup timeouts leaks} {delay bound : setup.informationGraph.EventId → Nat}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler

/-- **Where a response was made.** Every entry of a player's log was written at an earlier
regular history, at which the player was activated and its log ended just before. -/
theorem Replayed.exists_response (wellFormed : setup.WellFormed)
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {earlier later : List (application setup timeouts leaks).PlayerEntry}
    {entry : (application setup timeouts leaks).PlayerEntry}
    (split : control.execution.logs who = earlier ++ entry :: later) :
    ∃ h₀ before x₀ point₀ h₁ x₁ point₁,
      Replayed setup timeouts leaks bounds horizon scheduler h₀ before x₀ point₀ ∧
      Replayed setup timeouts leaks bounds horizon scheduler h₁
        (answered setup timeouts leaks before who entry.action) x₁ point₁ ∧
      before.actor = some who ∧ before.execution.logs who = earlier ∧
      entry = respondEntry timeouts leaks before.execution who entry.action := by
  obtain ⟨state, trace⟩ := h
  induction trace generalizing control x point later with
  | start => cases stands.current
  | @extend source target prior joint legal reached ih =>
      cases source with
      | none =>
          obtain ⟨draw, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain rfl := Option.some.inj (same.trans stands.current)
          cases earlier <;> cases split
      | some before =>
          obtain ⟨x₀, replay⟩ := exists_intendedHistory_before wellFormed prior joint
            (stands.current ▸ reached) stands.replay
          obtain ⟨point₀, there⟩ := replayed_of_replay (h := ⟨some before, prior⟩) wellFormed rfl
            replay
          rcases there.later_cases (later := ⟨target, prior.extend joint legal reached⟩)
              (ExecutionProtocol.History.extend_ne_initHistory ⟨_, prior⟩ legal reached) rfl with
            ⟨actor, action, acting, _, state, _⟩ |
              ⟨remaining, execution, command, next, rfl, moved, state, _⟩
          · obtain rfl := Option.some.inj (stands.current.symm.trans state)
            have split := (respond_recall timeouts leaks before.execution actor who
              action).symm.trans split
            split at split
            · rename_i same
              subst same
              rcases List.eq_nil_or_concat later with rfl | ⟨later, last, rfl⟩
              · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
                obtain rfl := (List.cons.inj same).1.symm
                exact ⟨_, _, _, _, _, _, _, there, stands, acting, rfl, rfl⟩
              · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
                exact ih (List.append_inj' split rfl).1 there
            · exact ih split there
          · obtain rfl := Option.some.inj (stands.current.symm.trans state)
            exact ih ((application setup timeouts leaks).environmentStep_recall execution next
              command moved ▸ split) there

namespace Replayed

variable (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
include stands

/-- A packet for the open event is acceptable until the deadline. -/
theorem acceptable {message : Message Player (WitnessedPacket setup.informationGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.informationGraph.EventId}
    (named : message.payload.call.event? setup.informationGraph = some event)
    (ready : control.execution.application.config.cut.Ready event)
    (timely : control.execution.application.WithinDeadline timeouts event) :
    freshServiceAcceptable timeouts control.execution.application.publicView message := by
  obtain ⟨native, handled⟩ := stands.handle_isSome input named ready timely
  obtain ⟨valid, correct, _⟩ := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  obtain ⟨other, named', token⟩ := (WitnessedPacket.tokenValid_iff _).mp valid
  obtain rfl := Option.some.inj (named'.symm.trans named)
  obtain ⟨id, ⟨call, evidence, _⟩⟩ := message
  cases token
  cases call with
  | malformed raw => cases named
  | commitment event candidate =>
      cases named
      exact ⟨(State.publicView_bindingIncludable timeouts _ id _ candidate).mpr
        (Option.isSome_iff_exists.mpr ⟨native, handled⟩), rfl⟩
  | opening event candidate raw =>
      cases named
      obtain ⟨_, _, _, owner, payload, binding, checks, outputEq, codeEq, value, _, node, sender,
        handleOwner, accepted, rfl, _⟩ := (handle_opening_iff timeouts _ _ id _ candidate _).mp
          handled
      exact (freshServiceAcceptable_opening_iff timeouts _ id _ owner payload binding checks
        outputEq codeEq node candidate _ evidence _).mpr
          ⟨(State.publicView_eventReady _ _).mpr ready, timely, correct.1, sender, handleOwner,
            accepted, rfl, rfl⟩

end Replayed

/-- **What is sent at the first turn arrives in time.** While the event is open, its
deadline has not passed. -/
theorem Replayed.withinDeadline (wellFormed : setup.WellFormed)
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (E).Trace (some control) → control.execution.application.config.defaulted = ∅ →
        OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      (E).Trace (some control) → control.execution.application.config.defaulted = ∅ →
        ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : AsyncTimely timeouts delay bound)
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {event : setup.informationGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    {earlier later : List (application setup timeouts leaks).PlayerEntry}
    {entry : (application setup timeouts leaks).PlayerEntry}
    (split : control.execution.logs who = earlier ++ entry :: later)
    (turn : entry.beforeView.application.publicView.ownTurn? who = some event)
    (first : ∀ entry ∈ earlier, entry.beforeView.application.publicView.ownTurn? who ≠ some event)
    {message : Message Player (WitnessedPacket setup.informationGraph)}
    (emitted : entry.emitted = some message) :
    control.execution.application.WithinDeadline timeouts event := by
  have owned := (PublicView.ownTurn?_spec _ _ _ turn).2
  have opened := (PublicView.ownTurn?_spec _ _ _ turn).1
  have recorded : entry ∈ control.execution.logs who := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨input, sender, _, named, own⟩ := stands.emitted_at_turn recorded emitted
  obtain rfl := Option.some.inj (turn.symm.trans own)
  have call : FreshCall timeouts leaks who event bound entry message := by
    obtain ⟨h₀, ⟨remaining, actor, before⟩, x₀, point₀, h₁, x₁, point₁, there, after, acting, log,
      same⟩ := stands.exists_response wellFormed split
    cases acting
    have view : entry.beforeView.application.publicView = before.application.publicView :=
      congrArg (fun entry => entry.beforeView.application.publicView) same
    have fits : before.application.publicView.InclusionFitsDeadline timeouts bound event :=
      firstActivation_inclusionFits_of_counted_opportunity setup timeouts leaks bounds horizon
        scheduler delay bound opportunity timely there.trace rfl there.clear event (view ▸ turn)
        (fun entry member => first entry (log ▸ member))
    have contract := (reactive_respond_application timeouts leaks before who entry.action).2
    have member : entry ∈ (answered setup timeouts leaks ⟨remaining, some who, before⟩ who
        entry.action).execution.logs who := by
      change entry ∈ (before.respond (application setup timeouts leaks) who entry.action).logs who
      rw [respond_recall, ite_eq_left rfl]
      exact List.mem_append_right _ (List.mem_singleton.mpr same)
    have within : (before.respond (application setup timeouts leaks) who
        entry.action).application.WithinDeadline timeouts event := by
      have fits := fits.withinDeadline
      rw [← contract] at fits
      exact fits
    have accepted := after.acceptable (after.emitted_at_turn member emitted).1 named
      ((State.publicView_eventReady _ _).mp (contract ▸ view ▸ opened)) within
    exact
      { fresh := (stands.signed.emissions who entry recorded message emitted).2.imp
          fun _ => And.left
        emitted, authored := sender, addressed := named, ready := opened
        fits := view ▸ fits
        conforming := by
          change freshServiceAcceptable timeouts entry.beforeView.application.publicView message
          exact (view.trans contract.symm) ▸ accepted }
  have sole : ∀ other ∈ earlier ++ later,
      ¬ EmitsOtherFor timeouts leaks other event message.id := by
    rintro other member ⟨packet, emitted', _, named', different⟩
    have member : other ∈ control.execution.logs who := by
      rw [split]
      rcases List.mem_append.mp member with before | after
      · exact List.mem_append_left _ before
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
    exact different (congrArg Message.id (stands.input_unique
      (stands.emitted_at_turn member emitted').1 input named' named))
  have settled := settlesFreshCalls_counted_clear_history setup timeouts leaks bounds horizon
    scheduler bound inclusion who event owned stands.trace
      (by rintro _ ⟨⟩; exact stands.clear) earlier entry later message split call sole
  have trace := stands.rawTrace
  rw [initialDistribution, serviceInitialDistribution_eq_inputs setup] at trace
  exact EventGraphRuntime.FreshCall.withinDeadline timeouts leaks who event owned trace
    (inclusion control stands.trace stands.clear) earlier entry later message split call sole
    settled ready.1

/-- **A failure is due to a late player.** -/
theorem delivery_fails (wellFormed : setup.WellFormed)
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (E).Trace (some control) → control.execution.application.config.defaulted = ∅ →
        OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      (E).Trace (some control) → control.execution.application.config.defaulted = ∅ →
        ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : AsyncTimely timeouts delay bound) (possible : (D).Possible x d .fails) :
    d.turn = none ∧ (∃ i, d.late = some i) ∧ ∀ i info, (D).omission i info = none := by
  rcases possible_cases wellFormed possible with ⟨_, _, absurd⟩ | ⟨h, control, before, point,
    stands, rfl, ⟨who, event, way, turn, same⟩ | ⟨_, _, _, absurd⟩ |
      ⟨command, waiting, idle, member⟩⟩
  · cases absurd
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨_, _, act⟩ <;> cases same.trans act
  · cases absurd
  · refine ⟨idle, ?_, fun _ _ => rfl⟩
    rcases stands.passage_cases member with ⟨_, event, who, _, opened, ⟨entered, activated, due⟩,
      acts⟩ | ⟨_, _, _, absurd⟩ | ⟨_, _, ⟨_, absurd⟩ | ⟨_, absurd, _⟩⟩
    · have ready := (State.publicView_eventReady _ _).mp opened
      have margin := timely event (Option.isSome_iff_exists.mpr ⟨who, acts⟩)
      obtain ⟨entry, recorded, own⟩ := recalled_turn_of_ownerActivatedSince timeouts leaks
        (initialDistribution setup) horizon scheduler control stands.rawTrace waiting event
        (setup.informationGraph.sequentialize_solitary event).ownerSolitary who entered acts
        (opportunity control stands.trace stands.clear event who entered acts opened activated (by
          change timeouts.duration event ≤ control.execution.application.clock - entered at due
          omega))
      let there := fun turn : TurnRecord setup timeouts leaks =>
        decide (turn.1.1.ownTurn? who = some event)
      let read := fun entry : (application setup timeouts leaks).PlayerEntry =>
        (operationalView setup timeouts leaks entry.beforeView, entry.emitted)
      obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome
        (p := there ∘ read) |>.mpr ⟨entry, recorded, decide_eq_true own⟩)
      obtain ⟨own, earlier, later, split, before⟩ := List.find?_eq_some_iff_append.mp found
      refine ⟨who, (ServiceRecord.late_eq_some_iff _).mpr ⟨event, _, opened, acts,
        List.find?_map.trans (congrArg (Option.map read) found), ?_⟩⟩
      cases emitted : first.emitted with
      | none => exact emitted
      | some message =>
          have within := stands.withinDeadline wellFormed opportunity inclusion timely ready split
            (of_decide_eq_true own) (fun entry member => of_decide_eq_false
              (Bool.not_eq_eq_eq_not.mp (before entry member))) emitted
          obtain ⟨_, activated', early⟩ := (State.timely_iff timeouts _ _).mpr within
          obtain rfl := Option.some.inj (activated'.symm.trans activated)
          omega
    · cases absurd
    · cases absurd
    · cases absurd

end Vegas
