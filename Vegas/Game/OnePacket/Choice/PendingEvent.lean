module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.DecisionPredecessor
public import Vegas.Game.OnePacket.Choice.Response
public import Vegas.Ledger.Response.OwnerActivation

@[expose] public section

/-! # First turns

The pending event of a decision is the player's event that is open, if the player has not
submitted for it (`Vegas.pendingEvent`). The decision is a *first activation* if the player never
had a turn at this event before (`Vegas.FirstActivation`). At a first activation, the packet can
still be included before the deadline (`Vegas.firstActivation_inclusionFits`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Entries

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

variable (setup deadlines leaks) in
/-- The owner's turn was `event` at the view a recall entry was taken at. -/
def ActivatedAt (who : Player) (event : setup.programOrderGraph.EventId)
    (entry : (application setup deadlines leaks).PlayerEntry) : Prop :=
  entry.beforeView.application.publicView.ownTurn? who = some event

section ReactionBound

variable [Fintype Player] (setup deadlines leaks) (bounds : MessageBounds setup.programOrderGraph)

local notation "N" => application setup deadlines leaks
local notation "ledgerMenu" => MessageBounds.onePacketMenu deadlines leaks bounds

/-- At a player's first turn at an event, enough time is left to include its packet. -/
theorem firstActivation_inclusionFits
    (horizon : Nat) (builder : (N).Builder) (delay bound : setup.programOrderGraph.EventId → Nat)
    (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
    (meets : (MeetsDeadlines deadlines) delay bound)
    {state : (N).ProtocolState}
    (trace : ((ledgerMenu).protocol (initialDistribution setup) horizon builder).Trace state)
    {remaining : Nat} {who : Player} {execution : (N).Execution}
    (current : state = some ⟨remaining, some who, execution⟩)
    (event : setup.programOrderGraph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (never : ∀ entry ∈ execution.logs who,
      ¬ ActivatedAt setup deadlines leaks who event entry) :
    execution.application.publicView.InclusionFitsDeadline deadlines bound event := by
  obtain ⟨previous, ⟨countedTrace⟩, applicationEq, recallEq⟩ :=
    (ledgerMenu).decision_predecessor (initialDistribution setup) horizon builder trace current
  have spec := PublicView.ownTurn?_spec _ who event turn
  have ready := (execution.application.publicView_eventReady event).mp spec.1
  have strategic : (setup.programOrderGraph.actor? event).isSome = true := by rw [spec.2]; rfl
  have previousTrace := (ledgerMenu).toRawTrace (initialDistribution setup) horizon builder
    countedTrace
  have inputTrace := previousTrace
  change ((reactiveApplication deadlines leaks).protocol
    (initialDistribution setup) horizon builder).Trace _ at inputTrace
  have valid := reactive_history_invariant deadlines leaks
    (setup.initialDistribution.map setup.eventInputs) horizon builder inputTrace
  change ∃ draw ∈ (setup.initialDistribution.map setup.eventInputs).support,
    State.Invariant (graph := setup.programOrderGraph) draw previous.application at valid
  obtain ⟨draw, _, invariant⟩ := valid
  rw [applicationEq] at invariant
  obtain ⟨entered, activated⟩ := invariant.readySince_eq_some_of_ready_actor event ready strategic
  have actual := reaction ⟨remaining + 1, none, previous⟩ previousTrace
  have fits := inclusionFitsDeadline_of_unrecalled_turn deadlines leaks
    (initialDistribution setup) horizon builder
    ⟨remaining + 1, none, previous⟩ previousTrace rfl delay bound meets actual event
    (setup.programOrderGraph.sequentialize_solitary event).ownerSolitary who spec.2
    (by rw [applicationEq]; exact spec.1) entered (by rw [applicationEq]; exact activated)
    (fun entry remembered => never entry (recallEq ▸ remembered))
  change previous.application.publicView.InclusionFitsDeadline deadlines bound event at fits
  rwa [applicationEq] at fits

end ReactionBound

end Entries

section

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

section Classification

/-- The pending event of a decision input: the owner's turn event, provided its
recall has not submitted for it. -/
def pendingEvent (who : Player) : (application setup deadlines leaks).Info → Option
  setup.programOrderGraph.EventId
  | none => none
  | some (past, view) => (view.application.publicView.ownTurn? who).filter fun event =>
      !(eventRecorded deadlines leaks past event)

/-- **First activation.** A decision input with a pending event that was the
owner's turn at none of its recalled views. -/
def FirstActivation (who : Player) (info : (application setup deadlines leaks).Info) : Prop :=
  ∃ past view event, info = some (past, view) ∧ pendingEvent setup deadlines leaks who info = some
    event ∧
    ∀ entry ∈ past, ¬ ActivatedAt setup deadlines leaks who event entry

variable {setup deadlines leaks}

/-- A pending event is the owner's ready turn event, and the recall has not
submitted for it. -/
theorem pendingEvent_spec {who : Player} {past : List (application setup deadlines
  leaks).PlayerEntry}
    {view : (application setup deadlines leaks).PlayerView}
    {event : setup.programOrderGraph.EventId} (pending : pendingEvent setup deadlines leaks who
      (some (past, view)) = some event) :
    view.application.publicView.ownTurn? who = some event ∧
      view.application.publicView.EventReady event ∧ setup.programOrderGraph.actor? event = some who
        ∧
      eventRecorded deadlines leaks past event = false := by
  simp only [pendingEvent, Option.filter_eq_some_iff, Bool.not_eq_eq_eq_not, Bool.not_true]
    at pending
  have spec := view.application.publicView.ownTurn?_spec who event pending.1
  exact ⟨pending.1, spec.1, spec.2, pending.2⟩

theorem pendingEvent_of_spec {who : Player} {past : List (application setup deadlines
  leaks).PlayerEntry}
    {view : (application setup deadlines leaks).PlayerView}
    {event : setup.programOrderGraph.EventId} (turn : view.application.publicView.ownTurn? who =
      some event)
    (unsent : eventRecorded deadlines leaks past event = false) :
    pendingEvent setup deadlines leaks who (some (past, view)) = some event := by
  simp only [pendingEvent, Option.filter_eq_some_iff, turn, unsent, Bool.not_false, and_self]

end Classification

end

end Vegas
