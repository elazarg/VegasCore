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

end DirectedBindingFrame

end Vegas
