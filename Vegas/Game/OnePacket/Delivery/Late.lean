module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Game

@[expose] public section

/-! # Late deliveries

A delivery is late if the owner of the open event kept silent at its first opportunity
(`Vegas.ServiceRecord.late`). Only the player at its turn can make a delivery late
(`Vegas.ServiceRecord.late_respond`), and once the event is completed nothing is late
(`Vegas.Replayed.completed_new`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- At most one event is open. -/
theorem PublicView.eventReady_unique {view : PublicView setup.informationGraph}
    {first second : setup.informationGraph.EventId} (left : view.EventReady first)
    (right : view.EventReady second) : first = second := by
  rcases lt_trichotomy first second with earlier | same | later
  · exact (left.1 (right.2 first ((EventOrder.sequential.mem_predecessors _ _).mpr earlier))).elim
  · exact same
  · exact (right.1 (left.2 second ((EventOrder.sequential.mem_predecessors _ _).mpr later))).elim

namespace ServiceRecord

variable (r : ServiceRecord setup timeouts leaks) {who other : Player}

theorem late_eq_some_iff : r.late = some who ↔ ∃ event turn, r.contract.EventReady event ∧
    setup.informationGraph.actor? event = some who ∧
      (r.turns who).find? (fun turn => turn.1.1.ownTurn? who = some event) = some turn ∧
        turn.2 = none := by
  unfold late
  constructor
  · intro same
    obtain ⟨event, opened, chosen⟩ := Option.bind_eq_some_iff.mp same
    obtain ⟨acts, first⟩ := Option.filter_eq_some_iff.mp chosen
    obtain ⟨turn, found, silent⟩ := (Option.any_eq_true _ _).mp first
    exact ⟨event, turn, PublicView.openEvent?_ready opened, acts, found,
      Option.isNone_iff_eq_none.mp silent⟩
  · rintro ⟨event, turn, opened, acts, found, silent⟩
    refine Option.bind_eq_some_iff.mpr ⟨event, PublicView.openEvent?_eq_some opened
      fun _ ready => PublicView.eventReady_unique ready opened, ?_⟩
    refine Option.filter_eq_some_iff.mpr ⟨acts, ?_⟩
    rw [found]
    exact Option.isNone_iff_eq_none.mpr silent

/-- A round that completes no event makes nothing late. -/
theorem late_round {command : (application setup timeouts leaks).Command}
    {outside : (application setup timeouts leaks).EnvironmentView}
    {leaked : Player → List (Message Player (WitnessedPacket setup.informationGraph))}
    (order : outside.application.observation.completionOrder =
      r.contract.observation.completionOrder) :
    (r.round command outside leaked).late = r.late := by
  have same : PublicView.EventReady (graph := setup.informationGraph) outside.application =
      r.contract.EventReady := by
    funext event
    unfold PublicView.EventReady
    rw [order]
  refine Option.ext fun who => ?_
  rw [late_eq_some_iff, late_eq_some_iff, ← same]
  rfl

/-- **Only the player at its turn can make a delivery late.** -/
theorem late_respond {packet : Option (WitnessedPacket setup.informationGraph)}
    (late : (r.respond who packet).late = some other) :
    r.late = some other ∨ (other = who ∧ packet = none ∧ (r.contract.ownTurn? who).isSome ∧
      ∀ event, r.contract.ownTurn? who = some event → ∀ turn ∈ r.turns who,
        turn.1.1.ownTurn? who ≠ some event) := by
  obtain ⟨event, turn, opened, acts, found, silent⟩ := (late_eq_some_iff _).mp late
  have turns : (r.respond who packet).turns other = if other = who then
        r.turns who ++ [(r.seen who, packet.map fun packet => (r.network.submit who packet).1)]
      else r.turns other := rfl
  rw [turns] at found
  split at found
  · rename_i same
    subst same
    rw [List.find?_append] at found
    cases old : (r.turns other).find? (fun turn => turn.1.1.ownTurn? other = some event) with
    | some first =>
        rw [old] at found
        obtain rfl : first = turn := Option.some.inj found
        exact Or.inl ((late_eq_some_iff _).mpr ⟨event, first, opened, acts, old, silent⟩)
    | none =>
        rw [old, Option.none_or] at found
        have here := List.mem_of_find?_eq_some found
        rw [List.mem_singleton] at here
        subst here
        have own : r.contract.ownTurn? other = some event :=
          PublicView.ownTurn?_of_ownTurn _ other event ⟨opened, acts,
            fun _ ready _ => PublicView.eventReady_unique ready opened⟩
        refine Or.inr ⟨rfl, Option.map_eq_none_iff.mp silent, by rw [own]; rfl, ?_⟩
        intro event' own' turn member again
        obtain rfl := Option.some.inj (own.symm.trans own')
        exact List.find?_eq_none.mp old turn member (decide_eq_true again)
  · exact Or.inl ((late_eq_some_iff _).mpr ⟨event, turn, opened, acts, found, silent⟩)

end ServiceRecord

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x : setup.intendedProtocol.History}
  {point : ProtocolState setup.program}

/-- **Once the open event is completed, everything is new**: nothing has been sent for the next
event, and nobody has had an opportunity to act at it. -/
theorem Replayed.completed_new
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {r : ServiceRecord setup timeouts leaks}
    (inputs : r.outside.network.inputs = control.execution.network.inputs)
    (turns : r.turns = (serviceRecord setup timeouts leaks control).turns)
    (done : ∀ event, event ∈
        control.execution.application.publicView.observation.completionOrder ∨
          control.execution.application.publicView.EventReady event →
      event ∈ r.contract.observation.completionOrder) :
    ¬ r.Sent ∧ r.late = none := by
  constructor
  · refine Option.not_isSome_iff_eq_none.mpr (openPacket_eq_none.mpr ?_)
    intro message input event named opened
    rw [inputs] at input
    refine opened.1 (done event ((stands.input_open input named).imp ?_
      (control.execution.application.publicView_eventReady event).mpr))
    rw [← control.execution.application.config.history_exact]
    exact id
  · refine Option.eq_none_iff_forall_ne_some.mpr fun who late => ?_
    obtain ⟨next, turn, opened, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    have member := List.mem_of_find?_eq_some found
    have own := of_decide_eq_true (List.find?_some (p := fun turn : TurnRecord setup timeouts
      leaks => decide (turn.1.1.ownTurn? who = some next)) found)
    rw [turns] at member
    obtain ⟨entry, recorded, rfl⟩ := List.mem_map.mp member
    have earlier := (PublicView.ownTurn?_spec _ who next own).1
    have known := (stands.facts.stable who entry recorded).1.subset
    refine opened.1 (done next (or_iff_not_imp_left.mpr fun new => ⟨new, fun other before =>
      known (earlier.2 other before)⟩))

end Vegas
