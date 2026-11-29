module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicServiceDelivery
public import Interaction.ReactiveMessageIdentity
public import VegasExperiments.TimedRuntime
public import Interaction.ReactiveInputOrder

@[expose] public section

/-! # Packet ages at callbacks in the block calendar -/

noncomputable section

namespace VegasExperiments.BlockPendingAge

open Vegas.EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  ReactiveApplication
open PeriodicService

variable {Player : Type} [DecidableEq Player] {L : Vegas.IExpr} [Vegas.IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "nativeApp" => reactiveApplication (timeouts graph) leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks
local notation "delayed" => delayedScheduler graph roster leaks
local notation "calendarProtocol" =>
  ReactiveApplication.protocol (nativeApp) startLaw horizon schedule
local notation "delayedProtocol" =>
  ReactiveApplication.protocol (nativeApp) startLaw horizon delayed

private def periodicTrace :
    ∀ {state}, (delayedProtocol).Trace state → (calendarProtocol).Trace state
  | _, .start => .start
  | _, .extend (source := state) prior joint legal realized => by
      have earlier := periodicTrace prior
      refine .extend earlier joint legal ?_
      change _ ∈ ((nativeApp).transition startLaw horizon schedule state joint).support
      change _ ∈ ((nativeApp).transition startLaw horizon delayed state joint).support
        at realized
      cases state with
      | none => exact realized
      | some control =>
          have equal := delayedScheduler_eq_on_trace startLaw horizon control earlier
          simpa only [ReactiveApplication.transition, equal] using realized

private def QueuePhase (control : (nativeApp).Control) : Prop :=
  let slot := control.execution.environmentRecall.length % width
  (slot ≤ packetBudget →
    control.actor = none ∧ control.execution.network.pending.length + slot ≤ packetBudget) ∧
  (packetBudget ≤ slot →
    ∀ record ∈ (nativeApp).stateTraffic (some control),
      record.envelope ∈ control.execution.network.pending →
      record.observation.clock = control.execution.application.clock)

private theorem processing_step (execution next : (nativeApp).Execution)
    (moved : next ∈ (execution.environmentStep (nativeApp)
      ((nativeApp).pendingHeadCommand (execution.observeEnvironment (nativeApp)))).support) :
    next.network.pending = execution.network.pending.tail := by
  have dispatch := (nativeApp).processPendingHead_dispatch
    (fun _ => (nativeApp).silentPolicy) execution
  have idle : ((nativeApp).pendingHeadCommand
      (execution.observeEnvironment (nativeApp))).actor? (nativeApp) = none := by
    unfold pendingHeadCommand
    split <;> rfl
  have same : (nativeApp).dispatch (fun _ => (nativeApp).silentPolicy)
      ((nativeApp).pendingHeadCommand (execution.observeEnvironment (nativeApp))) execution =
        execution.environmentStep (nativeApp)
          ((nativeApp).pendingHeadCommand (execution.observeEnvironment (nativeApp))) := by
    simp only [ReactiveApplication.dispatch, idle]
    exact PMF.bind_pure _
  rw [← same, dispatch, PMF.mem_support_pure_iff] at moved
  rw [moved, (nativeApp).processPendingHead_pending]

private theorem environment_pending_subset (execution next : (nativeApp).Execution)
    (command : (nativeApp).Command)
    (moved : next ∈ (execution.environmentStep (nativeApp) command).support) :
    next.network.pending ⊆ execution.network.pending := by
  apply (nativeApp).environmentStep_cases execution next command moved
    (predicate := fun _ result => result.network.pending ⊆ execution.network.pending)
  · exact List.Subset.refl _
  · intro who selected sampled
    exact List.Subset.refl _
  · intro identifier
    change (execution.includePending (nativeApp) identifier).network.pending ⊆ _
    rw [(nativeApp).includePending_network]
    unfold MessageNetwork.includePending
    split
    · exact List.Subset.refl _
    · exact fun message present => MessagePool.mem_of_mem_removeFirst _ message _ present
  · intro operation state supported
    exact List.Subset.refl _

private theorem queuePhase_response
    (before : (nativeApp).Execution) (remaining : Nat) (who : Player)
    (prior : (calendarProtocol).Trace (some ⟨remaining, some who, before⟩))
    (valid : QueuePhase ⟨remaining, some who, before⟩)
    (joint : Player → Option (nativeApp).Action)
    (legal : (calendarProtocol).Legal (some ⟨remaining, some who, before⟩) joint) :
    let response := (joint who).getD ⟨none⟩
    QueuePhase ⟨remaining, none, before.respond (nativeApp) who response⟩ := by
  intro response
  let after := before.respond (nativeApp) who response
  have recorded := (nativeApp).respond_environmentRecall before who response
  have clock := reactive_respond_clock (timeouts graph) leaks before who response
  have moved : some ⟨remaining, none, after⟩ ∈
      ((calendarProtocol).step (some ⟨remaining, some who, before⟩) ⟨joint, legal⟩).support :=
    (PMF.mem_support_pure_iff _ _).mpr rfl
  have traffic := (nativeApp).trafficAudit_eq_stateTraffic startLaw horizon schedule
    (prior.extend joint legal moved)
  rw [ReactiveApplication.trafficAudit,
    (nativeApp).trafficAudit_eq_stateTraffic startLaw horizon schedule prior] at traffic
  constructor
  · intro inside
    rw [recorded] at inside
    have impossible : some who = none := (valid.1 inside).1
    cases impossible
  · intro inside entry member pending
    rw [recorded] at inside
    rw [← traffic, List.mem_append] at member
    rcases response with ⟨transmission⟩
    cases transmission with
    | none =>
        rcases member with old | new
        · exact (valid.2 inside entry old pending).trans clock.symm
        · exfalso
          simp [ReactiveApplication.trafficStep, after, Execution.respond] at new
    | some material =>
        let packet : Message Player (nativeApp).Payload := ⟨(who, before.network.nextSerial who),
          (nativeApp).packet ((nativeApp).submit before.application who material) who
            (before.network.known who) material⟩
        have queue : after.network.pending = before.network.pending ++ [packet] := rfl
        have suffix : (nativeApp).trafficStep (some ⟨remaining, some who, before⟩)
            (some ⟨remaining, none, after⟩) =
            [⟨before.application.publicView, before.network.ledger, packet⟩] := by
          simp [ReactiveApplication.trafficStep, after, Execution.respond, MessageNetwork.submit,
            packet, reactiveApplication]
        rcases member with old | new
        · have priorPending : entry.envelope ∈ before.network.pending := by
            rw [queue, List.mem_append, List.mem_singleton] at pending
            refine pending.resolve_right ?_
            intro named
            have inputs := (nativeApp).stateTraffic_inputs startLaw horizon schedule prior
            have wasInput : entry.envelope ∈ before.network.inputs := by
              change ((nativeApp).stateTraffic (some ⟨remaining, some who, before⟩)).map
                TrafficRecord.envelope = before.network.inputs at inputs
              rw [← inputs]
              exact List.mem_map.mpr ⟨entry, old, rfl⟩
            have order := (nativeApp).inputSerialsInOrder_history schedule startLaw horizon prior
            have earlier := Execution.InputSerialsInOrder.serial_lt order wasInput
            rw [named] at earlier
            exact (Nat.lt_irrefl _ earlier)
          exact (valid.2 inside entry old priorPending).trans clock.symm
        · rw [suffix, List.mem_singleton] at new
          rw [new]
          exact clock.symm

private theorem queuePhase_environment (before next : (nativeApp).Execution)
    (remaining : Nat) (prior : (calendarProtocol).Trace (some ⟨remaining + 1, none, before⟩))
    (valid : QueuePhase ⟨remaining + 1, none, before⟩)
    (command : (nativeApp).Command)
    (chosen : command = PeriodicService.command graph roster leaks
      before.environmentRecall.length (before.observeEnvironment (nativeApp)))
    (moved : next ∈ (before.environmentStep (nativeApp) command).support)
    (joint : Player → Option (nativeApp).Action)
    (legal : (calendarProtocol).Legal (some ⟨remaining + 1, none, before⟩) joint) :
    QueuePhase ⟨remaining, command.actor? (nativeApp), next⟩ := by
  let priorCursor := before.environmentRecall.length
  let slot := priorCursor % width
  have record := (nativeApp).environmentStep_environmentRecall before next command moved
  have advance : next.environmentRecall.length = priorCursor + 1 := by simp [record, priorCursor]
  have chosenSupport :
      command ∈
        (schedule before.environmentRecall (before.observeEnvironment (nativeApp))).support :=
    (PMF.mem_support_pure_iff _ _).mpr chosen
  have realized : some ⟨remaining, command.actor? (nativeApp), next⟩ ∈
      ((calendarProtocol).step (some ⟨remaining + 1, none, before⟩) ⟨joint, legal⟩).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨command, chosenSupport, (PMF.mem_support_map_iff _ _ _).mpr ⟨next, moved, rfl⟩⟩
  let trace := prior.extend joint legal realized
  have traffic := (nativeApp).trafficAudit_eq_stateTraffic startLaw horizon schedule trace
  rw [ReactiveApplication.trafficAudit,
    (nativeApp).trafficAudit_eq_stateTraffic startLaw horizon schedule prior,
    (nativeApp).trafficStep_environment before next command moved remaining,
    List.append_nil] at traffic
  by_cases wrap : slot = width - 1
  · have zero : (priorCursor + 1) % width = 0 := by
      dsimp [slot, width, packetBudget, cycles] at wrap ⊢
      omega
    have tick : command = .application .advanceClock := by
      have cursorEq : priorCursor = priorCursor / width * width + (width - 1) := by
        rw [← wrap]
        simpa only [Nat.mul_comm width] using (Nat.div_add_mod priorCursor width).symm
      rw [chosen]
      change PeriodicService.command graph roster leaks priorCursor _ = _
      conv_lhs => rw [cursorEq]
      exact tick_command _ _
    refine ⟨fun _ => ⟨by rw [tick]; rfl, ?_⟩, ?_⟩
    · rw [advance, zero, Nat.add_zero]
      exact pending_le_budget _ trace
    · intro impossible
      rw [advance, zero] at impossible
      exact (by decide : ¬ packetBudget ≤ 0) impossible |>.elim
  have advanceSlot : (priorCursor + 1) % width = slot + 1 := by
    dsimp [slot, width, packetBudget, cycles] at wrap ⊢
    omega
  by_cases processing : slot < packetBudget
  · have head : command = (nativeApp).pendingHeadCommand
        (before.observeEnvironment (nativeApp)) := by
      have inside : before.environmentRecall.length % width < packetBudget := processing
      simpa only [PeriodicService.command, inside, ↓reduceIte] using chosen
    have dropped := processing_step before next (head ▸ moved)
    have room := (valid.1 (show slot ≤ packetBudget from processing.le)).2
    have nextRoom : next.network.pending.length + (slot + 1) ≤ packetBudget := by
      rw [dropped]
      change before.network.pending.length + slot ≤ packetBudget at room
      cases queue : before.network.pending with
      | nil => simpa using Nat.succ_le_of_lt processing
      | cons first rest =>
          rw [queue] at room
          simp only [List.length_cons] at room
          simp only [List.tail_cons]
          omega
    refine ⟨fun _ => ⟨?_, ?_⟩, ?_⟩
    · rw [head]
      unfold pendingHeadCommand
      split <;> rfl
    · rwa [advance, advanceSlot]
    · intro afterSlot entry member present
      rw [advance, advanceSlot] at afterSlot
      have nil : next.network.pending = [] :=
        List.length_eq_zero_iff.mp (by omega)
      exact (List.not_mem_nil (nil ▸ present)).elim
  have outside : packetBudget ≤ slot := Nat.le_of_not_gt processing
  have level : (priorCursor + 1) / width = priorCursor / width := by
    dsimp [slot, width, packetBudget, cycles] at wrap ⊢
    omega
  have time := clock_history _ trace
  rw [advance, level, ← clock_history _ prior] at time
  refine ⟨?_, ?_⟩
  · intro inside
    rw [advance, advanceSlot] at inside
    omega
  · intro _ entry member present
    have earlier := environment_pending_subset before next command moved present
    rw [← traffic] at member
    exact (valid.2 outside entry member earlier).trans time.symm

private theorem queuePhase :
    ∀ {state} (_ : (calendarProtocol).Trace state), state.elim True QueuePhase := by
  intro state trace
  induction trace with
  | start => trivial
  | @extend source target prior joint legal reached valid =>
      change target ∈ ((nativeApp).transition startLaw horizon schedule source joint).support
        at reached
      cases source with
      | none =>
          obtain ⟨state, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          refine ⟨fun _ => ⟨rfl, by change 0 ≤ packetBudget; decide⟩, ?_⟩
          exact fun _ _ _ member => (List.not_mem_nil member).elim
      | some control =>
          rcases control with ⟨remaining, actor, execution⟩
          cases actor with
          | some who =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              exact queuePhase_response execution remaining who prior valid joint legal
          | none =>
              cases remaining with
              | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
              | succ remaining =>
                  obtain ⟨command, chosen, result⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
                  obtain ⟨next, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp result
                  exact queuePhase_environment execution next remaining prior valid command
                    ((PMF.mem_support_pure_iff _ _).mp chosen) moved joint legal

/-- The builder drains the previous block before callbacks. Every pending
packet at a selected callback was emitted within its current block. -/
theorem pending_emission_clock_at_callback (control : (nativeApp).Control)
    (trace : (delayedProtocol).Trace (some control)) (who : Player)
    (chosen : (.activate who : (nativeApp).Command) ∈
      (delayed control.execution.environmentRecall
        (control.execution.observeEnvironment (nativeApp))).support)
    (record : (nativeApp).TrafficRecord)
    (member : record ∈ (nativeApp).executionTraffic control.execution)
    (pending : record.envelope ∈ control.execution.network.pending) :
    record.observation.clock = control.execution.application.clock := by
  have reference := periodicTrace trace
  rw [delayedScheduler_eq_on_trace startLaw horizon control reference] at chosen
  have command := (PMF.mem_support_pure_iff _ _).mp chosen
  have ready : packetBudget ≤ control.execution.environmentRecall.length % width := by
    by_contra early
    have passive := command_no_actor_outside (roster := roster)
      control.execution.environmentRecall.length
      (control.execution.observeEnvironment (nativeApp)) (fun h => early h.1)
    rw [← command] at passive
    cases passive
  exact (queuePhase reference).2 ready record member pending

private theorem pending_authentic (control : (nativeApp).Control)
    (trace : (delayedProtocol).Trace (some control)) :
    control.execution.network.pending ⊆ control.execution.network.inputs := by
  let invariant : (nativeApp).ServiceInvariant delayed
      (fun execution => execution.network.pending ⊆ execution.network.inputs) := {
    respond := by
      intro execution who action valid
      rcases action with ⟨transmission⟩
      cases transmission with
      | none => exact valid
      | some material =>
          intro message member
          simp only [Execution.respond, MessageNetwork.submit, List.mem_append] at member ⊢
          exact member.imp (fun found => valid found) id
    environment := by
      intro execution next selected valid _ moved
      rw [(nativeApp).environmentStep_inputs execution next selected moved]
      exact fun _ member =>
        valid (environment_pending_subset execution next selected moved member) }
  exact invariant.history startLaw horizon (fun _ _ _ entry => (List.not_mem_nil entry).elim)
    trace

/-- Pending packets at a callback are from the current block. The timed
sample is therefore determined by which records arrive in their emission
block, even when later arrival times depend on the emission clock. -/
theorem deliveredPendingIds_at_callback
    (recordDelay : Player → (nativeApp).TrafficRecord → Nat)
    (packetDelay : Player → Message Player (nativeApp).Payload → Nat)
    (sameBlock : ∀ who record, recordDelay who record = 0 ↔
      packetDelay who record.envelope = 0)
    (control : (nativeApp).Control) (trace : (delayedProtocol).Trace (some control))
    (who : Player)
    (chosen : (.activate who : (nativeApp).Command) ∈
      (delayed control.execution.environmentRecall
        (control.execution.observeEnvironment (nativeApp))).support) :
    (TimedRuntime.Delivery.mk PublicView.clock recordDelay (fun _ _ _ => some 0)).sample
      (nativeApp)
      control.execution who =
      ((control.execution.network.pending.filter fun packet => packetDelay who packet == 0).map
        Message.id).toFinset := by
  ext identifier
  simp only [TimedRuntime.Delivery.sample, TimedRuntime.Delivery.arrived,
    TimedRuntime.Delivery.releaseAt, Nat.max_zero, Finset.mem_inter, List.mem_toFinset,
    List.mem_map, List.mem_filter, beq_iff_eq, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · rintro ⟨⟨record, ⟨sent, arrived⟩, identified⟩, ⟨pending, present, same⟩⟩
    have inputs := (nativeApp).stateTraffic_inputs startLaw horizon delayed trace
    change ((nativeApp).executionTraffic control.execution).map TrafficRecord.envelope =
      control.execution.network.inputs at inputs
    have authentic : record.envelope ∈ control.execution.network.inputs :=
      inputs ▸ List.mem_map_of_mem sent
    have unique := (nativeApp).uniqueIds_history delayed startLaw horizon control trace
    have equal := (unique.pending pending present).inputs record.envelope authentic
      (identified.trans same.symm)
    have age := pending_emission_clock_at_callback control trace who chosen record sent
      (equal.symm ▸ present)
    change record.observation.clock + recordDelay who record ≤
      control.execution.application.clock at arrived
    have immediately := (sameBlock who record).mp (by omega)
    exact ⟨pending, ⟨present, equal ▸ immediately⟩, same⟩
  · rintro ⟨pending, ⟨present, immediately⟩, identifierEq⟩
    have inputs := (nativeApp).stateTraffic_inputs startLaw horizon delayed trace
    change ((nativeApp).executionTraffic control.execution).map TrafficRecord.envelope =
      control.execution.network.inputs at inputs
    have authentic := pending_authentic control trace present
    rw [← inputs] at authentic
    obtain ⟨record, sent, named⟩ := List.mem_map.mp authentic
    have age := pending_emission_clock_at_callback control trace who chosen record sent
      (named.symm ▸ present)
    have immediate := (sameBlock who record).mpr (named.symm ▸ immediately)
    refine ⟨⟨record, ⟨sent, ?_⟩, (congrArg Message.id named).trans identifierEq⟩,
      ⟨pending, present, identifierEq⟩⟩
    change record.observation.clock + recordDelay who record ≤
      control.execution.application.clock
    omega

end VegasExperiments.BlockPendingAge
