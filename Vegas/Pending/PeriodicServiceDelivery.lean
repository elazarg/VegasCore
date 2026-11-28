module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicServiceCompletion

@[expose] public section

/-! # Periodic service with a delayed builder queue

At each clock advance the transport delivers a snapshot to the next block
builder. Processing slots consume that snapshot in order. Client wake-ups
and expiry are fixed by the calendar and run outside the processing window.
The full environment record is used to reconstruct deliveries at the cutoff.
-/

noncomputable section

namespace Vegas.EventGraphRuntime.PeriodicService

open Interaction GameTheory.Protocol GameTheory.Math.Probability
open ReactiveApplication

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => (reactiveApplication (timeouts graph)) leaks
local notation "schedule" => scheduler graph roster leaks

/-- The remaining packets delivered at the start of this block. Cycle zero has
no prior delivery. The processing slot counts the offers already consumed. -/
def deliveredQueue (past : List (app).EnvironmentEntry) : List (Message Player (app).Payload) :=
  let cutoff := past.length / width * width
  let delivered := (past.take cutoff).getLast?.map (·.beforeView.network.pending)
  delivered.getD [] |>.drop (past.length % width)

/-- With a packet available, the builder processes it. The builder returns
no packet only once the delivered queue is empty. -/
def includeDelivered (delivered : List (Message Player (app).Payload)) : (app).Command :=
  match delivered.head? with
  | none => .wait
  | some packet => .include packet.id

/-- The block builder uses only delivered packets. The client and application
calendar runs independently of the builder queue. -/
def delayedScheduler (graph : EventGraph Player L) (roster : Bool ≃ Player)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :
    ((reactiveApplication (timeouts graph)) leaks).Scheduler :=
  fun past _ => PMF.pure <|
    if past.length % width < packetBudget then
      includeDelivered (graph := graph) (leaks := leaks) (deliveredQueue past)
    else calendarCommand graph roster leaks past.length

local notation "delayed" => delayedScheduler graph roster leaks

private theorem deliveredQueue_next_block (past : List (app).EnvironmentEntry)
    (entry : (app).EnvironmentEntry) (boundary : past.length % width = width - 1) :
    deliveredQueue (past ++ [entry]) = entry.beforeView.network.pending := by
  have lengthEq : (past ++ [entry]).length = past.length + 1 := by simp
  have rem : (past.length + 1) % width = 0 := by
    change past.length % 71 = 70 at boundary
    change (past.length + 1) % 71 = 0
    omega
  have cutoff : (past.length + 1) / width * width = past.length + 1 := by
    simpa [Nat.mul_comm, rem] using Nat.div_add_mod (past.length + 1) width
  simp only [deliveredQueue, lengthEq, cutoff, rem, List.drop_zero]
  rw [← lengthEq, List.take_length, List.getLast?_append_cons]
  rfl

private theorem deliveredQueue_next_slot (past : List (app).EnvironmentEntry)
    (entry : (app).EnvironmentEntry) (inside : past.length % width < packetBudget) :
    deliveredQueue (past ++ [entry]) = (deliveredQueue past).tail := by
  have lengthEq : (past ++ [entry]).length = past.length + 1 := by simp
  have cycle : (past.length + 1) / width = past.length / width := by
    change past.length % 71 < 64 at inside
    change (past.length + 1) / 71 = past.length / 71
    omega
  have slot : (past.length + 1) % width = past.length % width + 1 := by
    change past.length % 71 < 64 at inside
    change (past.length + 1) % 71 = past.length % 71 + 1
    omega
  have enough : past.length / width * width ≤ past.length := by
    exact (Nat.mul_comm _ _).trans_le (Nat.mul_div_le _ _)
  simp only [deliveredQueue, lengthEq, cycle, slot, List.take_append_of_le_length enough,
    List.drop_add_one_eq_tail_drop]

private def ProcessingQueue (control : (app).Control) : Prop :=
  control.execution.environmentRecall.length % width ≤ packetBudget →
    control.actor = none ∧
      deliveredQueue control.execution.environmentRecall = control.execution.network.pending

private theorem processingQueue_step (control : (app).Control) (next : (app).Execution)
    (remaining : Nat) (prior : ProcessingQueue control) (selected : (app).Command)
    (chosen : selected = command graph roster leaks control.execution.environmentRecall.length
      (control.execution.observeEnvironment app))
    (moved : next ∈ (control.execution.environmentStep app selected).support) :
    ProcessingQueue ⟨remaining, selected.actor? app, next⟩ := by
  let execution := control.execution
  intro processing
  have recalled := (app).environmentStep_environmentRecall execution next selected moved
  have lengthEq : next.environmentRecall.length = execution.environmentRecall.length + 1 := by
    simp [recalled]
  change next.environmentRecall.length % width ≤ packetBudget at processing
  rw [lengthEq] at processing
  by_cases boundary : execution.environmentRecall.length % width = width - 1
  · have tick : selected = .application .advanceClock := by
      have cursor : execution.environmentRecall.length =
          execution.environmentRecall.length / width * width + (width - 1) := by
        rw [← boundary, Nat.mul_comm, Nat.div_add_mod]
      change selected = .application .advanceClock
      rw [chosen]
      change command graph roster leaks execution.environmentRecall.length _ = _
      conv_lhs => rw [cursor]
      exact tick_command _ _
    clear chosen
    subst selected
    refine ⟨rfl, ?_⟩
    rw [recalled, deliveredQueue_next_block _ _ boundary]
    exact (app).environmentStep_cases execution next (.application .advanceClock) moved
      (predicate := fun step after => step = .application .advanceClock →
        (execution.observeEnvironment app).network.pending = after.network.pending)
      (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ impossible => by cases impossible)
      (fun _ _ _ _ => rfl) rfl
  · have inside : execution.environmentRecall.length % width < packetBudget := by
      change execution.environmentRecall.length % 71 ≠ 70 at boundary
      change (execution.environmentRecall.length + 1) % 71 ≤ 64 at processing
      change execution.environmentRecall.length % 71 < 64
      omega
    have agrees : deliveredQueue execution.environmentRecall = execution.network.pending :=
      (prior inside.le).2
    have head : selected = (app).pendingHeadCommand (execution.observeEnvironment app) := by
      rw [chosen]
      change command graph roster leaks execution.environmentRecall.length _ = _
      simp only [command, inside, ↓reduceIte, execution]
    have reached : next = (app).processPendingHead execution := by
      have dispatched := (app).processPendingHead_dispatch (fun _ => (app).silentPolicy) execution
      rw [← head] at dispatched
      have inactive : selected.actor? app = none := by
        rw [head]
        unfold pendingHeadCommand
        split <;> rfl
      have same : (app).dispatch (fun _ => (app).silentPolicy) selected execution =
          execution.environmentStep app selected := by
        simp only [ReactiveApplication.dispatch, inactive]
        exact PMF.bind_pure _
      rw [← same, dispatched] at moved
      exact (PMF.mem_support_pure_iff _ _).mp moved
    refine ⟨?_, ?_⟩
    · rw [head]
      unfold pendingHeadCommand
      split <;> rfl
    · rw [recalled, deliveredQueue_next_slot _ _ inside, agrees, reached,
        (app).processPendingHead_pending]

private theorem processingQueue_history (initial : PMF (app).State) (steps : Nat) :
    ∀ {state} (_trace : ((app).protocol initial steps schedule).Trace state),
      state.elim True (ProcessingQueue (graph := graph) (leaks := leaks)) := by
  intro state trace
  induction trace with
  | start => trivial
  | @extend source target prior joint legal reached ih =>
      change target ∈ ((app).transition initial steps schedule source joint).support at reached
      cases source with
      | none =>
          obtain ⟨state, _, rfl⟩ := PMF.support_map .. ▸ reached
          intro _
          exact ⟨rfl, by simp [deliveredQueue, Execution.initial, MessageNetwork.empty]⟩
      | some control =>
          rcases control with ⟨remaining, actor, execution⟩
          cases actor with
          | some who =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              intro inside
              rw [(app).respond_environmentRecall] at inside
              have impossible : some who = none := (ih inside).1
              contradiction
          | none =>
              cases remaining with
              | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
              | succ remaining =>
                  obtain ⟨selected, supported, moved⟩ :=
                    Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
                  obtain ⟨next, observed, rfl⟩ := PMF.support_map .. ▸ moved
                  exact processingQueue_step (roster := roster) _ next remaining ih selected
                    ((PMF.mem_support_pure_iff _ _).mp supported) observed

/-- The delivery-based implementation makes the same choices as the queue
specification on every reachable prefix, including after arbitrary responses. -/
theorem delayedScheduler_eq_on_trace (initial : PMF (app).State) (steps : Nat)
    (control : (app).Control)
    (trace : ((app).protocol initial steps schedule).Trace (some control)) :
    delayed control.execution.environmentRecall (control.execution.observeEnvironment app) =
      schedule control.execution.environmentRecall (control.execution.observeEnvironment app) := by
  by_cases inside : control.execution.environmentRecall.length % width < packetBudget
  · have queue := (processingQueue_history (roster := roster) initial steps trace inside.le).2
    simp only [delayedScheduler, scheduler, inside, ↓reduceIte, command, queue,
      includeDelivered, pendingHeadCommand, Execution.observeEnvironment, MessageNetwork.publicView]
    cases control.execution.network.pending.head? <;> rfl
  · simp only [delayedScheduler, scheduler, inside, ite_false, command]

private def delayedTrace (initial : PMF (app).State) (steps : Nat) :
    ∀ {state}, ((app).protocol initial steps delayed).Trace state →
      ((app).protocol initial steps schedule).Trace state
  | _, .start => .start
  | source', .extend (source := source) prior joint legal reached => by
      have reference := delayedTrace initial steps prior
      refine .extend reference joint legal ?_
      change source' ∈ ((app).transition initial steps schedule source joint).support
      change source' ∈ ((app).transition initial steps delayed source joint).support at reached
      cases source with
      | none => exact reached
      | some control =>
          have same := delayedScheduler_eq_on_trace initial steps control reference
          simpa only [ReactiveApplication.transition, same] using reached

/-- The delivered-queue service satisfies the same end-to-end guarantees as the
periodic calendar on arbitrary raw histories. -/
theorem delayedContract (inputLaw : PMF graph.Inputs) (small : graph.order.eventCount ≤ 4)
    (owned : ∀ event : graph.EventId, (graph.actor? event).isSome = true) :
    AsyncContract (timeouts graph) leaks (initial graph leaks inputLaw) horizon delayed
      (fun _ => 3) (fun _ => 2) := by
  have service := contract (roster := roster) (leaks := leaks) (inputLaw := inputLaw) small owned
  exact ⟨fun control trace => service.opportunity control (delayedTrace _ _ trace),
    fun control trace => service.inclusion control (delayedTrace _ _ trace),
    fun control trace => service.completes control (delayedTrace _ _ trace)⟩

end Vegas.EventGraphRuntime.PeriodicService
