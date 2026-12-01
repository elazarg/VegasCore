module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.CanonicalAcceptance
public import Vegas.Game.SourceServiceFacts
public import Vegas.Pending.RecordedCall
public import Vegas.Pending.ReactiveFirstOpportunity
public import Interaction.ReactiveDecisionPredecessor

@[expose] public section

/-! # Recorded response entries

A response appends one entry to its author's recall
(`Vegas.EventGraphRuntime.respondEntry`), and every later transition keeps that entry in place
(`Vegas.recordsEntry_transition`): at every later history the author's recall
splits around it (`Vegas.RecordsEntry`). A decision state is reached from an
idle state by activating its actor, which changes neither the application state
nor any recall (`Interaction.ReactiveApplication.decision_predecessor`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable (setup timeouts leaks) in
/-- The owner's turn was `event` at the view a recall entry was taken at. -/
def ActivatedAt (who : Player) (event : setup.informationGraph.EventId)
    (entry : (application setup timeouts leaks).PlayerEntry) : Prop :=
  entry.beforeView.application.publicView.ownTurn? who = some event

variable (setup timeouts leaks) in
/-- The recall of `who` at the protocol state splits around `entry`. -/
def RecordsEntry (who : Player) (entry : (application setup timeouts leaks).PlayerEntry) :
    (application setup timeouts leaks).ProtocolState → Prop
  | none => False
  | some control => ∃ earlier later, control.execution.logs who = earlier ++ entry :: later

/-- A response records its own entry. -/
theorem recordsEntry_respond (execution : (application setup timeouts leaks).Execution) (who :
  Player)
    (response : (application setup timeouts leaks).Action) (remaining : Nat)
    (actor : Option Player) :
    RecordsEntry setup timeouts leaks who (respondEntry timeouts leaks execution who response)
      (some ⟨remaining, actor, execution.respond (application setup timeouts leaks) who response⟩)
        := by
  refine ⟨execution.logs who, [], ?_⟩
  rw [respond_recall, ite_eq_left rfl]
  rfl

/-- **Recorded entries stay recorded.** Every protocol transition, under
arbitrary responses and scheduler choices, keeps a recorded entry in place. -/
theorem recordsEntry_transition (who : Player) (entry : (application setup timeouts
  leaks).PlayerEntry)
    (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler)
    (before after : (application setup timeouts leaks).ProtocolState)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (holds : RecordsEntry setup timeouts leaks who entry before)
    (reached : after ∈ ((application setup timeouts leaks).transition initial horizon scheduler
      before
      joint).support) :
    RecordsEntry setup timeouts leaks who entry after := by
  cases before with
  | none => exact holds.elim
  | some control =>
      obtain ⟨next, rfl, recalls⟩ := (application setup timeouts leaks).transition_recall_prefix
        initial horizon scheduler control after joint reached
      obtain ⟨earlier, later, split⟩ := holds
      obtain ⟨tail, retained⟩ := recalls who
      refine ⟨earlier, later ++ tail, ?_⟩
      rw [← retained, split]
      simp only [List.append_assoc, List.cons_append]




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

end Vegas
