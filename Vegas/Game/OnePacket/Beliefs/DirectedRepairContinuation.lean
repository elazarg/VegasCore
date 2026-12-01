module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DirectedRepairSteps

@[expose] public section

/-! # Directed binding repair through delayed execution

Silent owner responses, clock advances, and delayed inclusion preserve the
operational private-memory frame. These are actual execution operations; no
fixed roster or immediate-inclusion schedule is required.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

namespace DirectedBindingFrame

variable {memory : BindingMemory timeouts leaks} {owner : Player}
  {original repaired : (application setup timeouts leaks).Execution}

/-- Advancing the actual clock preserves the repaired owner's recorded inputs. -/
theorem advanceClock (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired) :
    let app := application setup timeouts leaks
    DirectedBindingFrame (timeouts := timeouts) memory owner
      { original with
        application := { original.application with clock := original.application.clock + 1 }
        environmentRecall := original.environmentRecall ++
          [⟨original.observeEnvironment app, .application .advanceClock⟩] }
      { repaired with
        application := { repaired.application with clock := repaired.application.clock + 1 }
        environmentRecall := repaired.environmentRecall ++
          [⟨repaired.observeEnvironment app, .application .advanceClock⟩] } :=
  ⟨frame.toFrame.advanceClock, frame.recalled⟩

/-- A delayed inclusion of the same actual opaque envelope preserves the
operational frame. Its remembered original result and successful-value
agreement are exactly the candidate facts retained by the repair frame. -/
theorem pending_binding_inclusion
    (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original repaired)
    (clear : original.application.config.defaulted = ∅)
    (event : setup.informationGraph.EventId) (payload : L.Ty)
    (outputEq : setup.informationGraph.outputLayout event = .binding owner payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind owner payload)
    (node : nodeView setup.informationGraph event = .bind owner payload outputEq codeEq)
    (id : MessageId Player) (candidate : Handle setup.informationGraph)
    (sender : id.1 = owner) (owned : candidate.1 = owner)
    (found : original.network.lookup id =
      some ⟨id, ⟨.commitment event candidate, none, some ⟨event⟩⟩⟩)
    (ready : original.application.config.cut.Ready event)
    (timely : original.application.WithinDeadline timeouts event)
    (vacant : original.application.accepted (.inr event) = none)
    (unused : original.application.HandleUnused candidate)
    (leftFixed : original.application.candidates.lookup candidate ≠ .fresh)
    (rightFixed : repaired.application.candidates.lookup candidate ≠ .fresh)
    (rememberedAction : memory.shadow.actions event = some
      (cast (congrArg EventGraph.EventField.Action outputEq.symm)
        (some (original.application.bindingResult candidate payload))))
    (rememberedValue : memory.shadow.values (.inr event) = some
      (cast (congrArg EventGraph.EventField.Value outputEq.symm)
        (original.application.bindingResult candidate payload)))
    (successful : ∀ value, original.application.bindingResult candidate payload = .success value →
      repaired.application.bindingResult candidate payload = .success value) :
    let app := application setup timeouts leaks
    DirectedBindingFrame (timeouts := timeouts) memory owner
      { original.includePending app id with environmentRecall := original.environmentRecall ++
        [⟨original.observeEnvironment app, .include id⟩] }
      { repaired.includePending app id with environmentRecall := repaired.environmentRecall ++
        [⟨repaired.observeEnvironment app, .include id⟩] } := by
  refine ⟨frame.toFrame.pending_binding_inclusion clear event payload outputEq
    codeEq node id candidate
    sender owned found ready timely vacant unused leftFixed rightFixed rememberedAction
    rememberedValue successful, ?_⟩
  have unchanged (execution : (application setup timeouts leaks).Execution) :
      (execution.includePending (application setup timeouts leaks) id).logs = execution.logs :=
        by
    simp only [ReactiveApplication.Execution.includePending]
    split <;> rfl
  change operationalRecall (timeouts := timeouts)
      ((original.includePending (application setup timeouts leaks) id).logs owner) =
    operationalRecall (timeouts := timeouts) ((repaired.includePending (application setup timeouts
      leaks) id).logs owner)
  rw [unchanged original, unchanged repaired]
  exact frame.recalled

end DirectedBindingFrame

end Vegas
