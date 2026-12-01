module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DirectedRepairInclusion
public import Vegas.Game.OnePacket.Beliefs.DirectedRepairPassive
public import Vegas.Game.OnePacket.Beliefs.DirectedRepairChance
public import Vegas.Pending.ReactiveBindingExpiryAccepted
public import Vegas.Pending.ReactiveBindingExpiry

@[expose] public section

/-! # Complete actual environment dispatcher for directed binding repair -/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime
open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

namespace DirectedBindingFrame

variable {memory : BindingMemory timeouts leaks} {owner : Player}
  {original repaired : (application setup timeouts leaks).Execution}

private theorem application_stutter (frame : DirectedBindingFrame (timeouts := timeouts) memory
  owner original repaired)
    (clear : original.application.config.defaulted = ∅)
    (command : EnvironmentCommand setup.informationGraph)
    (firstLaw : EventGraphRuntime.environmentStep timeouts original.application command =
      PMF.pure original.application)
    (secondLaw : EventGraphRuntime.environmentStep timeouts repaired.application command =
      PMF.pure repaired.application)
    (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      (.application command)).support) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
        (.application command)).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  let app := application setup timeouts leaks
  have repairedClear : repaired.application.config.defaulted = ∅ := by
    have defaults := congrArg
      (fun view : PublicView setup.informationGraph => view.observation.defaulted)
        frame.toFrame.publicView
    exact defaults.symm.trans clear
  have firstActual : (application setup timeouts leaks).environment original.application command =
      PMF.pure original.application := by
    change (EventGraphRuntime.environmentStep timeouts original.application command).map
      State.drain = _
    rw [firstLaw, PMF.pure_map, original.application.drain_eq_of_empty clear]
  have secondActual : (application setup timeouts leaks).environment repaired.application command =
      PMF.pure repaired.application := by
    change (EventGraphRuntime.environmentStep timeouts repaired.application command).map
      State.drain = _
    rw [secondLaw, PMF.pure_map, repaired.application.drain_eq_of_empty repairedClear]
  simp only [ReactiveApplication.Execution.environmentStep, firstActual, PMF.pure_map,
    PMF.mem_support_pure_iff] at left
  subst nextOriginal
  refine ⟨{ repaired with environmentRecall := repaired.environmentRecall ++
    [⟨repaired.observeEnvironment app, .application command⟩] }, ?_, ?_⟩
  · simp only [ReactiveApplication.Execution.environmentStep, secondActual, PMF.pure_map,
      PMF.mem_support_pure_iff]
    rfl
  · exact ⟨frame.toFrame.recordEnvironment (.application command),
      frame.recalled⟩

private theorem sample_stutter (frame : DirectedBindingFrame (timeouts := timeouts) memory owner
  original repaired)
    (clear : original.application.config.defaulted = ∅)
    (event : setup.informationGraph.EventId) (ready : original.application.config.cut.Ready event)
    (nonsample : ∀ payload law outputEq codeEq,
      nodeView setup.informationGraph event ≠ .sample payload law outputEq codeEq)
    (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      (.application (.executeSample event))).support) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
        (.application (.executeSample event))).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  have rightReady : repaired.application.config.cut.Ready event := by
    rw [← State.publicView_eventReady, ← frame.toFrame.publicView,
      State.publicView_eventReady]
    exact ready
  exact frame.application_stutter clear (.executeSample event)
    (environmentStep_executeSample_of_nonsample timeouts original.application event ready
      nonsample)
    (environmentStep_executeSample_of_nonsample timeouts repaired.application event
      rightReady nonsample) nextOriginal left

/-- Every supported actual scheduler command has a supported repaired successor.
Both original boundaries are clear. The remaining hypotheses concern the
original history's ready bindings and public omission detector; no repaired
successor or command-specific frame is assumed. -/
theorem environment_step (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (clear : original.application.config.defaulted = ∅)
    (onlyBindings : memory.shadow.OwnBindings owner)
    (recorded : memory.RecordsSubmittedBindings timeouts leaks owner original repaired)
    (clean : (CountClean timeouts) leaks original)
    (signed : (SignedCommitments timeouts) leaks original)
    (leftBinding : original.application.BindingInvariant)
    (rightBinding : repaired.application.BindingInvariant)
    (successfulReady : ∀ (event : setup.informationGraph.EventId) (actor : Player) (payload : L.Ty)
      (binding : EventGraph.FieldRef setup.informationGraph.layout (.binding actor payload))
      (checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload))
      (outputEq : setup.informationGraph.outputLayout event = .publication payload)
      (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
        (setup.informationGraph.nodes event) = .resolve actor payload binding checks),
      nodeView setup.informationGraph event = .resolve actor payload binding checks outputEq codeEq
        →
      original.application.config.cut.Ready event →
      ∃ value, binding.get? original.application.config.store = some (.success value))
    (command : (application setup timeouts leaks).Command)
    (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      command).support)
    (nextClear : nextOriginal.application.config.defaulted = ∅)
    (accepted : ∀ event actor payload,
      setup.informationGraph.outputLayout event = .binding actor payload →
      event ∈ nextOriginal.application.config.cut.completed →
      nextOriginal.application.accepted (.inr event) ≠ none) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks) command).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  cases command with
  | wait => exact frame.wait_step nextOriginal left
  | activate actor => exact frame.activate_step actor nextOriginal left
  | «include» id =>
      have first : nextOriginal =
          { original.includePending (application setup timeouts leaks) id with
            environmentRecall := original.environmentRecall ++
              [⟨original.observeEnvironment (application setup timeouts leaks), .include id⟩] }
                := by
        simpa only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
          PMF.mem_support_pure_iff] using left
      subst nextOriginal
      let nextRepaired : (application setup timeouts leaks).Execution :=
        { repaired.includePending (application setup timeouts leaks) id with
          environmentRecall := repaired.environmentRecall ++
            [⟨repaired.observeEnvironment (application setup timeouts leaks), .include id⟩] }
      have right : nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
          (.include id)).support := by
        simp only [nextRepaired, ReactiveApplication.Execution.environmentStep, PMF.pure_map,
          PMF.mem_support_pure_iff]
      exact ⟨nextRepaired, right, frame.environmentStep (.include id) _ _
        left right
        (frame.toFrame.pending_inclusion clear onlyBindings
          recorded clean signed leftBinding rightBinding
          successfulReady id nextClear)⟩
  | application operation =>
      cases operation with
      | advanceClock => exact frame.advanceClock_step clear nextOriginal left
      | executeSample event =>
          by_cases ready : original.application.config.cut.Ready event
          · cases node : nodeView setup.informationGraph event with
            | sample payload law outputEq codeEq =>
                exact frame.sample_step clear onlyBindings event ready payload law
                  outputEq codeEq node
                  nextOriginal left
            | bind actor payload outputEq codeEq =>
                exact frame.sample_stutter clear event ready
                  (by intro _ _ _ _ same; rw [node] at same; cases same) nextOriginal left
            | resolve actor payload binding checks outputEq codeEq =>
                exact frame.sample_stutter clear event ready
                  (by intro _ _ _ _ same; rw [node] at same; cases same) nextOriginal left
          · have rightNotReady : ¬ repaired.application.config.cut.Ready event := by
              rw [← State.publicView_eventReady, ← frame.toFrame.publicView,
                State.publicView_eventReady]
              exact ready
            exact frame.application_stutter clear (.executeSample event)
              (environmentStep_executeSample_of_not_ready timeouts original.application event
                ready)
              (environmentStep_executeSample_of_not_ready timeouts repaired.application event
                rightNotReady) nextOriginal left
      | expire event =>
          obtain ⟨nextRepaired, right⟩ := (repaired.environmentStep (application setup timeouts
            leaks)
            (.application (.expire event))).support_nonempty
          refine ⟨nextRepaired, right, frame.environmentStep (.application
            (.expire event))
            _ _ left right ?_⟩
          cases node : nodeView setup.informationGraph event with
          | sample payload law outputEq codeEq =>
              exact frame.toFrame.expiry_public onlyBindings event (by
                rw [outputEq]
                trivial)
                nextOriginal nextRepaired left nextClear right
          | resolve actor payload binding checks outputEq codeEq =>
              exact frame.toFrame.expiry_public onlyBindings event (by
                rw [outputEq]
                trivial)
                nextOriginal nextRepaired left nextClear right
          | bind actor payload outputEq codeEq =>
              have notMissed : nextOriginal.application.publicView.missedBinding event = false := by
                apply Bool.eq_false_iff.mpr
                intro missed
                obtain ⟨completed, absent⟩ := (State.publicView_missedBinding _ event actor payload
                  outputEq).mp missed
                exact accepted event actor payload outputEq completed absent
              exact frame.toFrame.binding_expiry clear leftBinding event actor
                payload outputEq codeEq
                node nextOriginal nextRepaired left right notMissed

end DirectedBindingFrame

end Vegas
