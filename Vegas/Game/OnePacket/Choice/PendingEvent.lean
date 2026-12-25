module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveDecisionPredecessor
public import Vegas.Game.OnePacket.Choice.HonestResponse
public import Vegas.Pending.ReactiveFirstOpportunity

@[expose] public section

/-! # First and later opportunities

The pending event of a decision is the player's event that is open, if the player has not
submitted for it (`Vegas.pendingEvent`). The decision is a *first activation* if the player never
had a turn at this event before (`Vegas.FirstActivation`), and a *late delivery* if it had
(`Vegas.LateDelivery`). Every decision with a pending event is one of the two
(`Vegas.firstActivation_or_lateDelivery`). At a first activation, the packet can still be included
before the deadline (`Vegas.firstActivation_inclusionFits_of_counted_opportunity`).

At a state that decodes, as-if-honest play is the intended strategy at the player's view of the
decoded point (`Vegas.asIfHonestProfile_observe`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Entries

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable (setup timeouts leaks) in
/-- The owner's turn was `event` at the view a recall entry was taken at. -/
def ActivatedAt (who : Player) (event : setup.informationGraph.EventId)
    (entry : (application setup timeouts leaks).PlayerEntry) : Prop :=
  entry.beforeView.application.publicView.ownTurn? who = some event

section Opportunity

variable [Fintype Player] (setup timeouts leaks) (bounds : MessageBounds setup.informationGraph)

local notation "N" => application setup timeouts leaks
local notation "nativeMenu" => MessageBounds.onePacketMenu timeouts leaks bounds

/-- Every first actual native counted callback fits the original inclusion deadline
under pointwise counted opportunity, including arbitrary prior source counterfactuals. -/
theorem firstActivation_inclusionFits_of_counted_opportunity
    (horizon : Nat) (scheduler : (N).Scheduler) (delay bound : setup.informationGraph.EventId → Nat)
    (opportunity : ∀ control : (N).Control,
      ((nativeMenu).protocol (initialDistribution setup) horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (timely : (AsyncTimely timeouts) delay bound)
    {state : (N).ProtocolState}
    (trace : ((nativeMenu).protocol (initialDistribution setup) horizon scheduler).Trace state)
    {remaining : Nat} {who : Player} {execution : (N).Execution}
    (current : state = some ⟨remaining, some who, execution⟩)
    (clear : execution.application.config.defaulted = ∅)
    (event : setup.informationGraph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (never : ∀ entry ∈ execution.logs who,
      ¬ ActivatedAt setup timeouts leaks who event entry) :
    execution.application.publicView.InclusionFitsDeadline timeouts bound event := by
  let service := scheduler
  obtain ⟨previous, ⟨countedTrace⟩, applicationEq, recallEq⟩ :=
    (nativeMenu).decision_predecessor (initialDistribution setup) horizon service trace current
  have spec := PublicView.ownTurn?_spec _ who event turn
  have ready := (execution.application.publicView_eventReady event).mp spec.1
  have strategic : (setup.informationGraph.actor? event).isSome = true := by rw [spec.2]; rfl
  have previousTrace := (nativeMenu).toRawTrace (initialDistribution setup) horizon service
    countedTrace
  have inputTrace := previousTrace
  change (((reactiveApplication timeouts) leaks).protocol
    (initialDistribution setup) horizon service).Trace _ at inputTrace
  rw [initialDistribution, serviceInitialDistribution_eq_inputs
    (deps := setup.informationDependencies) setup]
    at inputTrace
  have valid := (reactive_history_invariant timeouts) leaks
    (setup.initialDistribution.map setup.eventInputs) horizon service inputTrace
  change ∃ draw ∈ (setup.initialDistribution.map setup.eventInputs).support,
    State.Invariant (graph := setup.informationGraph) draw previous.application at valid
  obtain ⟨draw, _, invariant⟩ := valid
  rw [applicationEq] at invariant
  obtain ⟨entered, activated⟩ := invariant.activatedAt_eq_some_of_ready_actor event ready strategic
  have previousClear : previous.application.config.defaulted = ∅ := by
    rw [applicationEq]
    exact clear
  have actual := opportunity ⟨remaining + 1, none, previous⟩ countedTrace previousClear
  have fits := inclusionFitsDeadline_of_unrecalled_turn timeouts leaks
    (initialDistribution setup) horizon service
    ⟨remaining + 1, none, previous⟩ previousTrace rfl delay bound timely actual event
    (setup.informationGraph.sequentialize_solitary event).ownerSolitary who spec.2
    (by rw [applicationEq]; exact spec.1) entered (by rw [applicationEq]; exact activated)
    (fun entry remembered => never entry (recallEq ▸ remembered))
  change previous.application.publicView.InclusionFitsDeadline timeouts bound event at fits
  rwa [applicationEq] at fits

end Opportunity

end Entries

section

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section AsIfHonest

/-- **As-if-honest play at a decoded state.** At an execution whose
configuration decodes at its completed prefix to a source point, as-if-honest
play of `who`, whatever its recall, is the intended strategy at `who`'s view of
that point. -/
theorem asIfHonestProfile_observe (assessment : setup.intendedModel.BehavioralAssessment)
    (who : Player) (execution : (application setup timeouts leaks).Execution) (rank : Nat)
    (ordered : execution.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank execution.application.config = some point)
    (past : List (application setup timeouts leaks).PlayerEntry) :
    asIfHonestProfile setup timeouts leaks assessment who
        (some (past, execution.observe (application setup timeouts leaks) who)) =
      (assessment.strategy who (setup.protocolObserve who (some point))).map Subtype.val := by
  unfold asIfHonestProfile
  rw [projectView_observe setup timeouts leaks who execution rank ordered point decoded past]

end AsIfHonest

section Classification

/-- The pending event of a decision input: the owner's turn event, provided its
recall has not submitted for it. -/
def pendingEvent (who : Player) : (application setup timeouts leaks).Info → Option
  setup.informationGraph.EventId
  | none => none
  | some (past, view) => (view.application.publicView.ownTurn? who).filter fun event =>
      !(eventRecorded timeouts leaks past event)

/-- **First activation.** A decision input with a pending event that was the
owner's turn at none of its recalled views. -/
def FirstActivation (who : Player) (info : (application setup timeouts leaks).Info) : Prop :=
  ∃ past view event, info = some (past, view) ∧ pendingEvent setup timeouts leaks who info = some
    event ∧
    ∀ entry ∈ past, ¬ ActivatedAt setup timeouts leaks who event entry

/-- **Late delivery.** A decision input with a pending event that was the
owner's turn at some recalled view, at which it did not submit for it. -/
def LateDelivery (who : Player) (info : (application setup timeouts leaks).Info) : Prop :=
  ∃ past view event, info = some (past, view) ∧ pendingEvent setup timeouts leaks who info = some
    event ∧
    ∃ entry ∈ past, ActivatedAt setup timeouts leaks who event entry

variable {setup timeouts leaks}

/-- A pending event is the owner's ready turn event, and the recall has not
submitted for it. -/
theorem pendingEvent_spec {who : Player} {past : List (application setup timeouts
  leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who (some (past, view)) = some event) :
    view.application.publicView.ownTurn? who = some event ∧
      view.application.publicView.EventReady event ∧ setup.informationGraph.actor? event = some who
        ∧
      (eventRecorded timeouts) leaks past event = false := by
  simp only [pendingEvent, Option.filter_eq_some_iff, Bool.not_eq_eq_eq_not, Bool.not_true]
    at pending
  have spec := view.application.publicView.ownTurn?_spec who event pending.1
  exact ⟨pending.1, spec.1, spec.2, pending.2⟩

theorem pendingEvent_of_spec {who : Player} {past : List (application setup timeouts
  leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    (turn : view.application.publicView.ownTurn? who = some event)
    (unsent : (eventRecorded timeouts) leaks past event = false) :
    pendingEvent setup timeouts leaks who (some (past, view)) = some event := by
  simp only [pendingEvent, Option.filter_eq_some_iff, turn, unsent, Bool.not_false, and_self]

/-- Every decision input with a pending event is a first activation or a late
delivery. -/
theorem firstActivation_or_lateDelivery {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who (some (past, view)) = some event) :
    FirstActivation setup timeouts leaks who (some (past, view)) ∨
      LateDelivery setup timeouts leaks who (some (past, view)) := by
  by_cases earlier : ∃ entry ∈ past, ActivatedAt setup timeouts leaks who event entry
  · exact Or.inr ⟨past, view, event, rfl, pending, earlier⟩
  · push Not at earlier
    exact Or.inl ⟨past, view, event, rfl, pending, earlier⟩

end Classification

end

end Vegas
