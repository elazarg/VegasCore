module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DirectedRepairSteps

@[expose] public section

/-! # Operational recall through repaired owner responses

Equality of the actual networks before and after two owner responses forces the
responses to emit the same envelope, even if their private material differs.
This lifts the existing concrete binding-frame response constructors to directed
frames without a separate operational-recall proof for each response form.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

namespace DirectedBindingFrame

variable {memory nextMemory : BindingMemory timeouts leaks} {owner : Player}
  {original repaired : (application setup timeouts leaks).Execution}

/-- Every owner-response constructor preserving the actual binding frame also
preserves operational recall. The equality of emitted envelopes follows from
actual network inputs, rather than a separate assumed packet identity. -/
theorem respond (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original repaired)
    (left right : (application setup timeouts leaks).Action)
    (after : BindingMemory.Frame timeouts leaks nextMemory owner
      (original.respond (application setup timeouts leaks) owner left)
      (repaired.respond (application setup timeouts leaks) owner right)) :
    DirectedBindingFrame (timeouts := timeouts) nextMemory owner
      (original.respond (application setup timeouts leaks) owner left)
      (repaired.respond (application setup timeouts leaks) owner right) := by
  refine ⟨after, ?_⟩
  have inputs := congrArg (fun net => net.inputs) after.network
  rcases left with ⟨left⟩
  rcases right with ⟨right⟩
  cases left with
  | none =>
      cases right with
      | none =>
          simp only [ReactiveApplication.Execution.respond, operationalRecall,
            List.map_append, List.map_cons, List.map_nil, ite_true]
          change operationalRecall (timeouts := timeouts) (original.logs owner) ++ [_] =
            operationalRecall (timeouts := timeouts) (repaired.logs owner) ++ [_]
          rw [frame.recalled, frame.toFrame.operationalView]
      | some material =>
          change original.network.inputs = repaired.network.inputs ++ [_] at inputs
          rw [frame.network] at inputs
          have length := congrArg List.length inputs
          simp only [List.length_append, List.length_singleton] at length
          omega
  | some leftMaterial =>
      cases right with
      | none =>
          change original.network.inputs ++ [_] = repaired.network.inputs at inputs
          rw [frame.network] at inputs
          have length := congrArg List.length inputs
          simp only [List.length_append, List.length_singleton] at length
          omega
      | some rightMaterial =>
          change original.network.inputs ++ [_] = repaired.network.inputs ++ [_] at inputs
          rw [frame.network] at inputs
          have emitted := List.singleton_inj.mp (List.append_cancel_left inputs)
          simp only [ReactiveApplication.Execution.respond, operationalRecall,
            List.map_append, List.map_cons, List.map_nil, ite_true]
          change operationalRecall (timeouts := timeouts) (original.logs owner) ++ [_] =
            operationalRecall (timeouts := timeouts) (repaired.logs owner) ++ [_]
          rw [frame.recalled]
          congr 1
          apply congrArg List.singleton
          apply Prod.ext frame.toFrame.operationalView
          simpa only [frame.network, MessageNetwork.submit] using congrArg some emitted

/-- Actual environment steps preserve every player's own recall. Thus each
existing concrete environment-frame constructor lifts to the operational frame. -/
theorem environmentStep (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (command : (application setup timeouts leaks).Command)
    (nextOriginal nextRepaired : (application setup timeouts leaks).Execution)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      command).support)
    (right : nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
      command).support)
    (after : BindingMemory.Frame timeouts leaks memory owner nextOriginal nextRepaired) :
    DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired := by
  refine ⟨after, ?_⟩
  rw [(application setup timeouts leaks).environmentStep_recall original nextOriginal command left,
    (application setup timeouts leaks).environmentStep_recall repaired nextRepaired command right]
  exact frame.recalled

/-- A genuine unchanged opening records its actual original input and preserves
the operational frame. Candidate provenance and certificate equality are the
existing native opening facts. -/
theorem opening_submission (frame : DirectedBindingFrame (timeouts := timeouts) memory owner
  original repaired)
    (event : setup.informationGraph.EventId) (candidate : Handle setup.informationGraph) (raw : Raw
      L)
    (evidence : EvidenceRequest setup.informationGraph)
    (rightFixed : repaired.application.candidates.lookup candidate = .openable raw)
    (certified : (WitnessedSubmission.mk ⟨.opening event candidate raw, none⟩ evidence |>.emit
      original.application owner (original.network.known owner)).evidence =
        some ⟨candidate, raw⟩) :
    let app := application setup timeouts leaks
    let response : app.Action :=
      ⟨some ⟨⟨.opening event candidate raw, none⟩, evidence⟩⟩
    DirectedBindingFrame (timeouts := timeouts)
      (memory.record timeouts leaks
        (memory.shadow.inputView timeouts leaks (repaired.observe app owner)) response)
      owner (original.respond app owner response) (repaired.respond app owner response) := by
  exact frame.respond _ _
    (frame.toFrame.opening_submission event candidate raw evidence rightFixed
      certified)

end DirectedBindingFrame

end Vegas
