module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DirectedRepairResponse

@[expose] public section

/-! # Actual chance steps through directed binding repair

Every supported original public sample has a supported repaired sample retaining
the complete directed frame. The paired draw comes from the existing common-draw
coupling of the actual runtime sampler, rather than an assumed posterior law.
-/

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

/-- A supported actual public draw has a supported repaired counterpart with the
same concrete private-memory frame. The original sample outcome is retained
jointly with the network, scheduler history, and all foreign decision inputs. -/
theorem sample_step (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (clear : original.application.config.defaulted = ∅)
    (onlyBindings : memory.shadow.OwnBindings owner)
    (event : setup.informationGraph.EventId) (ready : original.application.config.cut.Ready event)
    (payload : L.Ty) (law : EventGraph.PublicDist setup.informationGraph.layout payload)
    (outputEq : setup.informationGraph.outputLayout event = .publicData payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .sample payload law)
    (node : nodeView setup.informationGraph event = .sample payload law outputEq codeEq)
    (nextOriginal : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      (.application (.executeSample event))).support) :
    ∃ nextRepaired : (application setup timeouts leaks).Execution,
      nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
        (.application (.executeSample event))).support ∧
      DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  obtain ⟨coupled, first, second, framed⟩ := frame.toFrame.sample_coupling
    clear onlyBindings
    event ready payload law outputEq codeEq node
  have firstSupport : nextOriginal ∈ (coupled.map Prod.fst).support := by
    rw [first]
    exact left
  obtain ⟨pair, supported, same⟩ := PMF.support_map .. ▸ firstSupport
  have right : pair.2 ∈ (repaired.environmentStep (application setup timeouts leaks)
      (.application (.executeSample event))).support := by
    rw [← second, PMF.support_map]
    exact ⟨pair, supported, rfl⟩
  refine ⟨pair.2, right, ?_⟩
  have nextFrame := framed pair supported
  rw [same] at nextFrame
  exact frame.environmentStep (.application (.executeSample event))
    nextOriginal pair.2
    left right nextFrame

end DirectedBindingFrame

end Vegas
