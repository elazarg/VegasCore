module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Model
public import Interaction.ReactiveServiceInvariant
public import Vegas.Pending.ReactiveServiceProgress

@[expose] public section

/-! # The public calendar clock under arbitrary raw responses -/

noncomputable section

namespace Vegas.Examples.LateOpeningLedger

open SourceProgram EventGraph EventGraphRuntime Interaction
  GameTheory.Protocol GameTheory.Math.Probability
open LateOpeningRuntimeSource

def stageTicks : Nat → Nat
  | 2 | 6 | 9 | 15 | 16 | 17 | 21 | 22 | 23 | 24 => 1
  | _ => 0

def clockAt (position : Nat) : Nat := ((List.range position).map stageTicks).sum

theorem includeLatest_passive (who : Player) (view : app.EnvironmentView) :
    (app.includeLatest who view).actor? app = none ∧
      (reactiveTicks deadlines) leaks (app.includeLatest who view) = 0 := by
  unfold ReactiveApplication.includeLatest
  split <;> exact ⟨rfl, rfl⟩

theorem lottery_passive (q : Chance) (view : app.EnvironmentView)
    (command : app.Command)
    (selected : command ∈ (LateOpeningLedger.command q 8 view).support) :
    command.actor? app = none ∧ reactiveTicks deadlines leaks command = 0 := by
  rcases support_mix_subset q.1 q.2.1 q.2.2 _ _ selected with included | waited
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp included
    exact includeLatest_passive _ _
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp waited
    exact ⟨rfl, rfl⟩

theorem scheduler_ticks (q : Chance)
    (past : List app.EnvironmentEntry) (view : app.EnvironmentView)
    (command : app.Command)
    (selected : command ∈ (scheduler q past view).support) :
    (reactiveTicks deadlines) leaks command = stageTicks past.length := by
  change command ∈ (LateOpeningLedger.command q past.length view).support at selected
  generalize positionEq : past.length = position at selected ⊢
  by_cases inside : position < 26
  · interval_cases position <;>
      simp only [LateOpeningLedger.command, PMF.mem_support_pure_iff] at selected
    all_goals try subst command
    all_goals first
      | exact (includeLatest_passive _ _).2
      | exact (lottery_passive q view command selected).2
      | rfl
      | split <;> first | exact (includeLatest_passive _ _).2 | rfl
  · have outside : 26 ≤ position := by omega
    have idle : LateOpeningLedger.command q position view = PMF.pure .wait := by
      unfold LateOpeningLedger.command
      split <;> first | omega | rfl
    have noTick : stageTicks position = 0 := by
      unfold stageTicks
      split <;> omega
    rw [idle, PMF.mem_support_pure_iff] at selected
    subst command
    exact noTick.symm

theorem clockAt_succ (position : Nat) :
    clockAt (position + 1) = clockAt position + stageTicks position := by
  simp [clockAt, List.range_succ]

def Clocked (execution : app.Execution) : Prop :=
  execution.application.clock = clockAt execution.environmentRecall.length

theorem environmentRecall_step (execution next : app.Execution) (command : app.Command)
    (reached : next ∈ (execution.environmentStep app command).support) :
    next.environmentRecall = execution.environmentRecall ++
      [⟨execution.observeEnvironment app, command⟩] := by
  obtain ⟨earlier, _, rfl⟩ := PMF.support_map .. ▸ reached
  rfl

theorem clock_invariant (q : Chance) :
    app.ServiceInvariant (scheduler q) Clocked where
  respond execution who action clocked := by
    unfold Clocked at clocked ⊢
    rw [reactive_respond_clock deadlines leaks, app.respond_environmentRecall]
    exact clocked
  environment execution next command clocked selected reached := by
    unfold Clocked at clocked ⊢
    rw [(reactive_environmentStep_clock deadlines) leaks execution next command reached,
      clocked, scheduler_ticks q _ _ command selected,
      environmentRecall_step execution next command reached,
      List.length_append, List.length_singleton, clockAt_succ]

private theorem clock_initial (state : app.State) (supported : state ∈ initial.support) :
    Clocked (ReactiveApplication.Execution.initial app state) := by
  obtain ⟨source, _, rfl⟩ := PMF.support_map .. ▸ supported
  rfl

/-- The declared public clocks hold on every raw history, including histories
with malformed packets, duplicate sends, arbitrary forwarding and silence. -/
theorem clock_history (q : Chance) (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control)) :
    control.execution.application.clock = clockAt control.execution.environmentRecall.length :=
  (clock_invariant q).history initial horizon clock_initial trace

theorem displayed_clocks : clockAt 0 = 0 ∧ clockAt 3 = 1 ∧ clockAt 7 = 2 ∧ clockAt 10 = 3 ∧
    clockAt 18 = 6 ∧ clockAt 25 = 10 ∧ clockAt horizon = 10 := by
  decide

end Vegas.Examples.LateOpeningLedger
