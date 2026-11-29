module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.RetainedQueueBackend
public import VegasExperiments.TimedInformation
public import VegasExperiments.LocalCountSettlement
public import GameTheoryExtensions.Math.Probability.Uniform
public import Vegas.Pending.CallSettlement

@[expose] public section

/-! # Clocked retained queues

Addressed submissions use the retained queue's protected builder lane.
Pending reception is clocked and may vary across callbacks. Open gossip
and recipient-gated delivery use the same service and recall proofs.
-/

noncomputable section

namespace VegasExperiments.TimedRetainedQueue

open Vegas Vegas.EventGraphRuntime Interaction
  GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (graph : EventGraph Player L)

local notation "compiled" => graph.sequentialize

/-- All subsets of pending IDs are admissible for reachability proofs.
This distribution supplies the support used by the reference service proof. -/
def observationEnvelope : RetainedQueueBackend.Observation graph :=
  fun _ view => uniformOn ((view.pending.map Message.id).toFinset.powerset)
    ⟨∅, Finset.empty_mem_powerset _⟩

instance : (observationEnvelope graph).FiniteSupport where
  support_finite _ view := by
    apply ((view.pending.map Message.id).toFinset.powerset).finite_toSet.subset
    exact fun selected h => (mem_support_uniformOn_iff _ selected).mp h

local notation "physical" => RetainedQueueBackend.app graph (observationEnvelope graph)

/-- A packet can propagate as soon as it is emitted. The recipient's route
determines when it reaches a callback. -/
def openDelivery (delay : Player → (physical).TrafficRecord → Nat) :
    TimedRuntime.Delivery (physical) :=
  ⟨PublicView.clock, delay, fun _ _ _ => some 0⟩

theorem open_mem_sample_iff (delay : Player → (physical).TrafficRecord → Nat)
    (execution : (physical).Execution) (who : Player) (id : MessageId Player) :
    id ∈ (openDelivery graph delay).sample (physical) execution who ↔
      (∃ record ∈ (physical).executionTraffic execution, record.envelope.id = id ∧
        record.observation.clock + delay who record ≤ execution.application.clock) ∧
      id ∈ (execution.network.pending.map Message.id).toFinset := by
  simpa only [openDelivery, Nat.max_zero,
    show (physical).observePublic execution.application = execution.application.publicView from rfl,
    show execution.application.publicView.clock = execution.application.clock from rfl] using
    (openDelivery graph delay).mem_sample_iff (physical) execution who id 0 rfl

open Classical in
/-- Before this barrier the recipient's own bindings can still be open.
The public ledger continues to be visible. -/
def bindingsResolved (who : Player) (view : PublicView (compiled)) : Bool :=
  decide (∀ event, bindingOwnedBy (compiled) who event = true →
    event ∈ view.observation.completionOrder)

/-- The first public snapshot that resolves the recipient's last binding
sets the release clock. Late admissions start transit at their own clock. -/
def bindingReleaseClock (who : Player) (past : List (PublicView (compiled)))
    (current : PublicView (compiled)) : Option Nat :=
  if bindingsResolved graph who current then
    some ((past.find? (bindingsResolved graph who)).getD current).clock
  else none

/-- A realization with trusted recipient-specific release after binding. -/
def sealedDelivery (delay : Player → (physical).TrafficRecord → Nat) :
    TimedRuntime.Delivery (physical) :=
  ⟨PublicView.clock, delay, bindingReleaseClock graph⟩

/-- No pending item is received while one of the observer's bindings is open. -/
theorem no_pending_before_binding (delay : Player → (physical).TrafficRecord → Nat)
    (execution : (physical).Execution) (who : Player) (event : (compiled).EventId)
    (owned : bindingOwnedBy (compiled) who event = true)
    (unresolved : event ∉ execution.application.publicView.observation.completionOrder) :
    (sealedDelivery graph delay).sample (physical) execution who = ∅ := by
  have blocked : bindingsResolved graph who execution.application.publicView = false :=
    decide_eq_false (fun ready => unresolved (ready event owned))
  simp only [TimedRuntime.Delivery.sample, TimedRuntime.Delivery.arrived,
    TimedRuntime.Delivery.releaseAt, sealedDelivery,
    bindingReleaseClock, show (physical).observePublic execution.application =
      execution.application.publicView from rfl, blocked, Bool.false_eq_true, ↓reduceIte,
    List.map_nil, List.toFinset_nil, Finset.empty_inter]

variable (calendar : RetainedQueueBackend.Calendar graph)
  (initial : PMF (RetainedQueueBackend.app graph (observationEnvelope graph)).State)
  (network : TimedRuntime.Delivery (RetainedQueueBackend.app graph (observationEnvelope graph)))

local notation "horizon" => RetainedQueueBackend.horizon graph calendar
local notation "builder" => RetainedQueueBackend.scheduler graph calendar
  (observationEnvelope graph)
local notation "driver" => TimedRuntime.drive (physical) (builder)
  (TimedRuntime.environmentStep (physical) network)
local notation "baseKernel" => ReactiveApplication.transition (physical) initial horizon (builder)
local notation "timedKernel" => TimedRuntime.transition (physical) (driver)
  initial horizon (builder)

/-- Realized timed transitions lie in the support of the existing scheduler
with arbitrary pending samples. -/
theorem transition_support (state : (physical).ProtocolState)
    (joint : Player → Option (physical).Action) :
    ((timedKernel) state joint).support ⊆ ((baseKernel) state joint).support := by
  cases state with
  | none => exact subset_rfl
  | some control =>
    rcases control with ⟨remaining, actor, execution⟩
    cases actor with
    | some who => exact subset_rfl
    | none =>
      cases remaining with
      | zero => exact subset_rfl
      | succ remaining =>
        intro next reached
        simp only [TimedRuntime.transition, TimedRuntime.drive, PMF.map_bind, PMF.map_comp,
          Function.comp_def] at reached
        obtain ⟨command, picked, moved⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
        obtain ⟨movement, arrived, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
        apply (PMF.mem_support_bind_iff _ _ _).mpr
        refine ⟨command, picked, (PMF.mem_support_map_iff _ _ _).mpr ⟨movement, ?_, rfl⟩⟩
        cases command with
        | wait | «include» _ | application _ => exact arrived
        | activate who =>
          have equal := (PMF.mem_support_pure_iff _ _).mp arrived
          subst movement
          rw [Execution.activation_samples]
          apply (PMF.mem_support_map_iff _ _ _).mpr
          refine ⟨network.sample (physical) execution who, ?_, rfl⟩
          change _ ∈ (observationEnvelope graph who (execution.observationContext _)).support
          unfold observationEnvelope
          rw [mem_support_uniformOn_iff, Finset.mem_powerset]
          exact Finset.inter_subset_right

abbrev protocol := TimedRuntime.protocol (physical) (driver) initial horizon (builder)

abbrev information (menu : (physical).ResponseMenu) :=
  TimedRuntime.information (physical) (driver) initial horizon (builder) menu

/-- Every timed raw prefix is legal in the service's support envelope,
with the same execution and actions. -/
def referenceTrace : ∀ {state}, (protocol graph calendar initial network).Trace state →
    ((physical).protocol initial horizon (builder)).Trace state
  | _, .start => .start
  | _, .extend prior joint legal realized =>
    .extend (referenceTrace prior) joint legal
      (transition_support graph calendar initial network _ joint realized)

theorem decisionRecall (menu : (physical).ResponseMenu) :
    (information graph calendar initial network menu).DecisionRecall :=
  TimedRuntime.decisionRecall (physical) (driver) initial horizon (builder) menu
    (fun {_} _ joint => transition_support graph calendar initial network _ joint)

theorem bounded (menu : (physical).ResponseMenu) :
    (TimedRuntime.menuProtocol (physical) (driver) initial horizon (builder) menu).BoundedHorizon
      (2 * horizon + 1) :=
  TimedRuntime.bounded (physical) (driver) initial horizon (builder) menu
    (fun {_} _ joint => transition_support graph calendar initial network _ joint)

theorem finiteHistory (menu : (physical).ResponseMenu)
    [Finite (menu.protocol initial horizon (builder)).History] :
    Finite (TimedRuntime.menuProtocol (physical) (driver) initial horizon (builder) menu).History :=
  TimedRuntime.finiteHistory (physical) (driver) initial horizon (builder) menu
    (fun {_} _ joint => transition_support graph calendar initial network _ joint)

theorem protected_service (controls : AsyncContract (rosterTimeouts graph)
    (observationEnvelope graph) initial horizon (builder) (fun event => event.val) (fun _ => 0))
    (control : (physical).Control)
    (trace : (protocol graph calendar initial network).Trace (some control)) :
    OpportunityAt (rosterTimeouts graph) (observationEnvelope graph) control.execution
        (fun event => event.val) ∧
      ProtectedInclusionAt (rosterTimeouts graph) (observationEnvelope graph) control.execution
        (fun _ => 0) ∧
      (control.remaining = 0 ∧ control.actor = none →
        control.execution.application.config.cut.Terminal) := by
  let legal := referenceTrace graph calendar initial network trace
  exact ⟨controls.opportunity control legal, controls.inclusion control legal,
    controls.completes control legal⟩

/-- Instantiating the service certificate uses just a covered roster and its
typed input law. Clocked player reception can change the history law. -/
theorem roster_service (inputs : PMF graph.Inputs)
    (control : (physical).Control)
    (trace : (protocol graph calendar (rosterInitialDistribution graph inputs) network).Trace
      (some control)) :
    OpportunityAt (rosterTimeouts graph) (observationEnvelope graph) control.execution
        (fun event => event.val) ∧
      ProtectedInclusionAt (rosterTimeouts graph) (observationEnvelope graph) control.execution
        (fun _ => 0) ∧
      (control.remaining = 0 ∧ control.actor = none →
        control.execution.application.config.cut.Terminal) :=
  protected_service graph calendar (rosterInitialDistribution graph inputs) network
    (rosterScheduler_asyncContract graph inputs (observationEnvelope graph) calendar.poll
      (idleNetwork (rosterTimeouts graph) (observationEnvelope graph)) calendar.covers)
    control trace

theorem localAudit (window : LocalCountSettlement.Window (compiled))
    (control : (physical).Control)
    (trace : (protocol graph calendar initial network).Trace (some control)) [Fintype Player] :
    PMF.pure (LocalCountSettlement.audit (rosterTimeouts graph) (observationEnvelope graph)
      window control.execution.application.clock
      ((physical).executionTraffic control.execution)) =
      countAudit (rosterTimeouts graph) (observationEnvelope graph)
        LocalCountSettlement.referenceService.sample
        ((physical).executionTraffic control.execution) :=
  LocalCountSettlement.audit_eq_reference (rosterTimeouts graph) (observationEnvelope graph)
    window initial horizon (builder) control (referenceTrace graph calendar initial network trace)

/-- A conforming sole call that fits the protected deadline is settled on
every timed history. Completing its event requires an accepting receipt
for this call, even when the opening was seen pending. -/
theorem freshCall_settled (inputs : PMF graph.Inputs)
    {owner : Player} {event : (compiled).EventId}
    (owned : (compiled).actor? event = some owner)
    {control : (physical).Control}
    (trace : (protocol graph calendar (rosterInitialDistribution graph inputs) network).Trace
      (some control)) :
    SettlesFreshCalls (rosterTimeouts graph) (observationEnvelope graph) owner event (fun _ => 0)
      control.execution := by
  have service := rosterScheduler_asyncContract graph inputs (observationEnvelope graph)
    calendar.poll (idleNetwork (rosterTimeouts graph) (observationEnvelope graph)) calendar.covers
  exact settlesFreshCalls_history (rosterTimeouts graph) (observationEnvelope graph)
    (inputs := inputs) (scheduler := builder) service.inclusion owner event
    (graph.sequentialize_solitary event).ownerSolitary owned
    (referenceTrace graph calendar (rosterInitialDistribution graph inputs) network trace)

end VegasExperiments.TimedRetainedQueue
