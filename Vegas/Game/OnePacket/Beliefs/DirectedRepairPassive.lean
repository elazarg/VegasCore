module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DirectedRepairContinuation

@[expose] public section

/-! # Supported passive environment steps of directed binding repair

Every actual pending-message sample has a paired supported sample because the
entire pending network is equal. Waiting and advancing the public clock also
have paired actual successors with the same directed repair frame.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime
open GameTheory

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

namespace DirectedBindingFrame

variable {memory : BindingMemory timeouts leaks} {owner : Player}
  {original repaired : (application setup timeouts leaks).Execution}

/-- The same actual pending-identifier sample extends both executions. No
independence or restriction on the pending-message observation law is needed. -/
theorem activate_step (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (actor : Player) (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      (.activate actor)).support) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
        (.activate actor)).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  rw [ReactiveApplication.Execution.activation_samples, PMF.support_map] at left
  obtain ⟨selected, supported, rfl⟩ := left
  refine ⟨repaired.sampledActivation (application setup timeouts leaks) actor selected, ?_,
    frame.activate actor selected⟩
  rw [ReactiveApplication.Execution.activation_samples, PMF.support_map]
  refine ⟨selected, ?_, rfl⟩
  rw [← ReactiveApplication.Execution.observationContext_congr _ frame.service
    frame.toFrame.environment]
  exact supported

/-- Waiting records the same actual scheduler input and preserves all private
recalls. Its paired successor is determined by the runtime. -/
theorem wait_step (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      .wait).support) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks) .wait).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  have leftEq : nextOriginal = { original with environmentRecall := original.environmentRecall ++
      [⟨original.observeEnvironment (application setup timeouts leaks), .wait⟩] } := by
    simpa only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
      PMF.mem_support_pure_iff _ _] using left
  subst nextOriginal
  refine ⟨{ repaired with environmentRecall := repaired.environmentRecall ++
    [⟨repaired.observeEnvironment (application setup timeouts leaks), .wait⟩] }, ?_, ?_⟩
  · simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
      PMF.mem_support_pure_iff _ _]
  · refine ⟨{ frame.toFrame with service := ?_ }, frame.recalled⟩
    change original.environmentRecall ++ [_] = repaired.environmentRecall ++ [_]
    rw [frame.service, frame.toFrame.environment]

/-- Advancing the actual public clock has a paired deterministic successor. -/
theorem advanceClock_step (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (clear : original.application.config.defaulted = ∅)
    (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      (.application .advanceClock)).support) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
        (.application .advanceClock)).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  have repairedClear : repaired.application.config.defaulted = ∅ :=
    (congrArg (fun view : PublicView setup.informationGraph => view.observation.defaulted)
      frame.toFrame.publicView).symm.trans clear
  let next (execution : (application setup timeouts leaks).Execution) :
      (application setup timeouts leaks).Execution :=
    { execution with
      application := { execution.application with clock := execution.application.clock + 1 }
      environmentRecall := execution.environmentRecall ++
        [⟨execution.observeEnvironment (application setup timeouts leaks), .application
          .advanceClock⟩] }
  have law (execution : (application setup timeouts leaks).Execution)
      (empty : execution.application.config.defaulted = ∅) :
      execution.environmentStep (application setup timeouts leaks) (.application .advanceClock) =
        PMF.pure (next execution) := by
    have appLaw : (application setup timeouts leaks).environment execution.application
      .advanceClock =
        PMF.pure { execution.application with clock := execution.application.clock + 1 } := by
      change (EventGraphRuntime.environmentStep timeouts execution.application .advanceClock).map
        State.drain = _
      rw [EventGraphRuntime.environmentStep, PMF.pure_map]
      apply congrArg PMF.pure
      apply State.drain_eq_of_empty
      exact empty
    simp only [ReactiveApplication.Execution.environmentStep, appLaw, PMF.pure_map]
    rfl
  rw [law original clear, PMF.mem_support_pure_iff] at left
  subst nextOriginal
  refine ⟨next repaired, ?_, frame.advanceClock⟩
  rw [law repaired repairedClear, PMF.mem_support_pure_iff]

end DirectedBindingFrame

end Vegas
