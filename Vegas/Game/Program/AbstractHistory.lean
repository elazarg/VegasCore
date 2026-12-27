module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.Information
public import Vegas.Source.Abstract.Game

@[expose] public section

/-! # Finite histories of a program

A program has finitely many histories if the commitment payload types and the initial law are
finite, whether players may omit actions or not.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

/-- A program has finitely many histories if its commitment payload types and its initial law are
finite. -/
theorem offered_finite_history (omits : Bool) [Finite Player]
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport] :
    Finite (setup.offeredProtocol omits).History :=
  have := setup.finite_history finite (.values setup.program)
  Finite.of_injective _ (setup.offeredRestriction omits (.values setup.program)).history.injective

/-- The game in which everyone follows the rules has finitely many histories. -/
theorem abstract_finite_history [Finite Player] (finite : setup.program.FiniteBindingTypes)
    [setup.FiniteInitialSupport] : Finite setup.abstractProtocol.History :=
  setup.offered_finite_history false finite

end Vegas.SourceProgram.Setup
