module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiverRationality

@[expose] public section

/-! # Private label readout after late publications -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

abbrev labelInput : nativeGraph.InputId := ⟨1, by decide⟩

def executionLabel (e : app.Execution) : Fin 3 :=
  let value : Label := e.application.config.inputs labelInput
  ⟨value.val.toNat, by have lo := value.property.1; have hi := value.property.2; omega⟩

def stateLabel (state : app.ProtocolState) : Fin 3 :=
  state.elim 0 fun c => executionLabel c.execution

theorem terminal_label (q : Chance) (players : Player → app.Policy)
    (count : Nat) (e final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) players count e).support)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (decoded : sourceReadout setup deadlines leaks (app.finished final) = some source) :
    (setup.parameterOutcome parameter source).1.2 = executionLabel e := by
  have input := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players count e final reached)
    (.inl labelInput) (e.application.config.inputs labelInput) rfl
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have cell := decodeState?_agrees (terminalRefs program) final.application.config.store _
    read (.there (.there (.there (.there .here))))
  change final.application.config.store (.inl labelInput) =
    some (cells.get (.there (.there (.there (.there .here))))) at cell
  apply Fin.ext
  exact congrArg (fun x : Label => x.val.toNat) (Option.some.inj (cell.symm.trans input))

end Vegas.Examples.LateOpeningLedger
