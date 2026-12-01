module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerReceipt
public import Vegas.Examples.LateOpeningLedgerPaths
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.EventGraph.PrefixRestriction
public import Interaction.ReactiveRoundTrace

@[expose] public section

/-! # Missing the protected publication leaves a failure in the support of every continuation -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

private theorem pending_history_empty (config : nativeGraph.Config)
    (pending : aliceEvent ∉ config.cut.completed) : config.history = [] := by
  have empty : ∀ event, event ∉ config.cut.completed := by
    intro event done
    change Fin 3 at event
    fin_cases event
    · exact pending done
    · exact pending (config.cut.predecessor_closed done (by decide : aliceEvent ∈
        nativeGraph.order.predecessors bobBindEvent))
    · exact pending (config.cut.predecessor_closed done (by decide : aliceEvent ∈
        nativeGraph.order.predecessors bobRevealEvent))
  cases h : config.history with
  | nil => rfl
  | cons record tail =>
    apply False.elim (empty record.event _)
    apply (config.history_exact _).mp
    rw [h]
    exact List.mem_cons_self

/-- A raw player has no move in the three commands that omit, tick and expire. -/
private theorem failure_after_wait (q : Chance) (players : Player → app.Policy)
    (execution : app.Execution) (position : execution.environmentRecall.length = 8)
    (clock : execution.application.clock = 2)
    (ready : execution.application.config.cut.Ready aliceEvent)
    (entered : execution.application.activatedAt aliceEvent = some 0) :
    ∃ expired, app.runRounds (scheduler q) players 2
          (recorded execution .wait execution.application) = PMF.pure expired ∧
      expired.application.config.store (.inr aliceEvent) = some .failure := by
  let waited := recorded execution .wait execution.application
  let ticked := recorded waited (.application .advanceClock)
    { execution.application with clock := execution.application.clock + 1 }
  let physical := ticked.application.complete aliceEvent ready false .failure
  let expired := recorded ticked (.application (.expire aliceEvent)) physical.drain
  have clear : execution.application.config.defaulted = ∅ := by
    unfold EventGraph.Config.defaulted EventGraph.Config.defaults
    rw [pending_history_empty _ ready.1]
    rfl
  have s9 : app.round (scheduler q) players waited = PMF.pure ticked := by
    have cursor : waited.environmentRecall.length = 9 := by
      change (execution.environmentRecall ++ [_]).length = 9
      rw [List.length_append, position]
      rfl
    rw [fixed_round q players waited ticked 9 (.application .advanceClock) cursor rfl
      (recorded_clock waited clear)]
    rfl
  have physicalStep : app.environment ticked.application (.expire aliceEvent) =
      PMF.pure physical.drain := by
    change (environmentStep deadlines ticked.application (.expire aliceEvent)).map State.drain = _
    rw [environmentStep_expire_resolve_eq deadlines ticked.application aliceEvent ready 0 entered
      (by change 3 ≤ execution.application.clock + 1 - 0; omega) alice .bool aliceBinding []
      rfl rfl (nodeView_eq_resolve rfl rfl), PMF.pure_map]
    rfl
  have s10 : app.round (scheduler q) players ticked = PMF.pure expired := by
    have cursor : ticked.environmentRecall.length = 10 := by
      change ((execution.environmentRecall ++ [_]) ++ [_]).length = 10
      rw [List.length_append, List.length_append, position]
      rfl
    rw [fixed_round q players ticked expired 10 (.application (.expire aliceEvent)) cursor rfl (by
      simp only [ReactiveApplication.Execution.environmentStep, physicalStep, PMF.pure_map]
      rfl)]
    rfl
  refine ⟨expired, ?_, ?_⟩
  · change app.runRounds _ _ 2 waited = _
    rw [ReactiveApplication.runRounds, s9, PMF.pure_bind, ReactiveApplication.runRounds, s10,
      PMF.pure_bind, ReactiveApplication.runRounds]
  · apply EventGraph.Config.Step.path_store_of_some physical.drain_graph_steps
    exact ticked.application.config.complete_output_same aliceEvent ready false .failure

/-- At the lottery, every reachable raw state with Alice's event still pending admits
a terminal failure under every continuation policy, including policies with additional packets. -/
theorem pending_lottery_forces_failure_support (q : Chance) (canDrop : q.1 < 1)
    (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control))
    (position : control.execution.environmentRecall.length = 8)
    (pending : aliceEvent ∉ control.execution.application.config.cut.completed)
    (players : Player → app.Policy) :
    ∃ final ∈ (app.runRounds (scheduler q) players control.remaining control.execution).support,
      final.application.config.store (.inr aliceEvent) = some .failure := by
  let e := control.execution
  have cursor : e.environmentRecall.length = 8 := position
  have count : control.remaining = 18 := by
    have budget := command_budget q control trace
    change control.remaining + control.execution.environmentRecall.length = 26 at budget
    omega
  have ready : e.application.config.cut.Ready aliceEvent :=
    ⟨pending, Finset.empty_subset _⟩
  have phase := completion_phase_history q control trace
  obtain ⟨_, invariant⟩ := phase.invariant
  obtain ⟨stamp, occurred⟩ := invariant.activatedAt_eq_some_of_ready_actor aliceEvent ready rfl
  have entered : e.application.activatedAt aliceEvent = some 0 :=
    (phase.aliceTimer stamp occurred) ▸ occurred
  have clk : e.application.clock = 2 := by
    rw [show e.application.clock = _ from clock_history q control trace, cursor]
    decide
  obtain ⟨expired, steps, stored⟩ := failure_after_wait q players e cursor clk ready entered
  let waited := recorded e .wait e.application
  have first : waited ∈ (app.round (scheduler q) players e).support := by
    rw [ReactiveApplication.round, PMF.support_bind]
    apply Set.mem_iUnion₂.mpr
    refine ⟨.wait, ?_, ?_⟩
    · change (.wait : app.Command) ∈
        (LateOpeningLedger.command q e.environmentRecall.length _).support
      rw [cursor]
      exact mem_support_mix_right q.1 q.2.1 q.2.2 canDrop (by simp)
    · rw [ReactiveApplication.dispatch, recorded_wait, PMF.pure_bind]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨final, reached⟩ := (app.runRounds (scheduler q) players 15 expired).support_nonempty
  refine ⟨final, ?_, EventGraph.Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players 15 expired final reached)
    _ _ stored⟩
  rw [count, ReactiveApplication.runRounds, PMF.support_bind]
  apply Set.mem_iUnion₂.mpr
  refine ⟨waited, first, ?_⟩
  rw [show 17 = 2 + 15 from rfl, ReactiveApplication.runRounds_add, steps, PMF.pure_bind]
  exact reached

/-- Necessary for any intended-law implementation, even before imposing rationality.
If terminal failure has zero probability, every supported prefix already completed Alice's
publication when the discretionary inclusion lottery starts. -/
theorem success_forces_completion_before_lottery (q : Chance) (canDrop : q.1 < 1)
    (players : Player → app.Policy) (allowed : ∀ who, menu.Admissible initial horizon
      (scheduler q) who (players who))
    (noFailure : ∀ final ∈ (app.roundsFrom initial (scheduler q) players horizon).support,
      final.application.config.store (.inr aliceEvent) ≠ some .failure)
    (execution : app.Execution)
    (reached : execution ∈ (app.roundsFrom initial (scheduler q) players 8).support) :
    aliceEvent ∈ execution.application.config.cut.completed := by
  by_contra pending
  obtain ⟨trace⟩ := menu.trace_roundsFrom_of_admissible initial horizon (scheduler q) players
    allowed 8 (by decide) execution reached
  obtain ⟨seed, initialSupport, prefixSupport⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  have cursor : execution.environmentRecall.length = 8 :=
    app.runRounds_environmentRecall_length (scheduler q) players 8 _ execution prefixSupport
  obtain ⟨final, continued, failure⟩ := pending_lottery_forces_failure_support q canDrop _
    (menu.toRawTrace _ _ _ trace) cursor pending players
  apply noFailure final _ failure
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨seed, initialSupport, ?_⟩
  change final ∈ (app.runRounds (scheduler q) players (8 + 18)
    (ReactiveApplication.Execution.initial app seed)).support
  rw [ReactiveApplication.runRounds_add]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨execution, prefixSupport, continued⟩

end Vegas.Examples.LateOpeningLedger
