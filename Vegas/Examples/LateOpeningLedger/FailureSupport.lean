module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Receipt
public import Vegas.Examples.LateOpeningLedger.Paths
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.EventGraph.PrefixRestriction
public import Interaction.ReactiveRoundTrace
public import Vegas.Examples.LateOpeningLedger.SafeEquilibrium
public import Vegas.Compile.EventGraphParameterReadout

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
theorem failure_after_wait (q : Chance) (players : Player → app.Policy)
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

end Vegas.Examples.LateOpeningLedger
