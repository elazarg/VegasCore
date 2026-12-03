module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.LabelGuess
public import GameTheory.Math.Probability.Bounds

@[expose] public section

/-! # Terminal readout of the sender's publication

The publication seen at the receiver's expiry view persists along the
physical continuation and agrees with the decoded source result.
-/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

theorem terminal_publication (q : Chance) (e : app.Execution)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool)
    (view : e.observe app bob = (afterExpiry bit label slot published).observe app bob)
    (players : Player → app.Policy) (n : ℕ) (final : app.Execution)
    (visited : final ∈ (app.runRounds (scheduler q) players n e).support)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (decoded : sourceReadout setup deadlines leaks (app.finished final) = some source) :
    aliceResult (publicOutcome program source) =
      (if published then .success bit else .failure) := by
  have read := congrArg (fun v : app.PlayerView =>
    v.application.publicView.observation.store (.inr aliceEvent)) view
  change nativeGraph.publicStore e.application.config.store (.inr aliceEvent) =
    nativeGraph.publicStore (afterExpiry bit label slot published).application.config.store
      (.inr aliceEvent) at read
  rw [nativeGraph.publicStore_of_public _ _ (by decide),
    nativeGraph.publicStore_of_public _ _ (by decide)] at read
  have kept := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players n e final visited)
    (.inr aliceEvent) (if published then .success bit else .failure)
    (read.trans (expiry_publication bit label slot published))
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, stored, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have result := decodeState?_agrees (terminalRefs program) final.application.config.store _
    stored alicePublication
  change final.application.config.store (.inr aliceEvent) =
    some (cells.get alicePublication) at result
  exact Option.some.inj (result.symm.trans kept)

end Vegas.Examples.LateOpeningLedger
