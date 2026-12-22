module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedPreservation
public import Vegas.Game.OnePacket.History.ReplayInputs
public import GameTheory.Analysis.Protocol.SequentialExistence

@[expose] public section

/-! # A finite intended game has a sequential equilibrium -/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

theorem ProtocolView.intendedMenu_nonempty (who : Player) : ∀ {Γ : SourceCtx Player L}
    {Open : Finset VarId} (program : SourceProgram Player L Γ Open)
    (view : ProtocolView who program), ∃ choice, intendedMenu who program view choice
  | _, _, .ret _, _ => ⟨none, by simp [intendedMenu, actor]⟩
  | _, _, .sample _ _ _ next, view => by
    cases view with
    | inl _ => exact ⟨none, by simp [intendedMenu, actor]⟩
    | inr later => exact intendedMenu_nonempty who next later
  | _, _, .commit name owner _ guard next, current => by
    cases current with
    | inr later => exact intendedMenu_nonempty who next later
    | inl view =>
      by_cases active : (if owner ∈ view.defaulted then none else some owner) = some who
      · obtain ⟨value, member⟩ := intendedValues_nonempty who guard view.observation
        exact ⟨some (.commit owner name _ (some (.success value))), active, value, member, rfl⟩
      · exact ⟨none, active⟩
  | _, _, .reveal _ owner name _ _ _ next, current => by
    cases current with
    | inr later => exact intendedMenu_nonempty who next later
    | inl view =>
      by_cases active : (if owner ∈ view.defaulted then none else some owner) = some who
      · exact ⟨some (.reveal owner name true), active, rfl⟩
      · exact ⟨none, active⟩

/-- The intended game of a setup with finitely many histories has a sequential equilibrium. -/
theorem Setup.exists_intendedSequentialEquilibrium [Finite Player]
    (setup : Setup (Player := Player) (L := L)) [Finite setup.intendedProtocol.History]
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) :
    ∃ assessment, setup.IntendedSequentialEquilibrium parameter utility assessment := by
  have := Fintype.ofFinite Player
  let fallback (who : Player) : setup.intendedModel.Policy who := fun view => by
    cases view with
    | none => exact ⟨none, rfl⟩
    | some view =>
      exact ⟨(ProtocolView.intendedMenu_nonempty who setup.program view).choose,
        (ProtocolView.intendedMenu_nonempty who setup.program view).choose_spec⟩
  exact setup.intendedModel.exists_sequentialEquilibrium setup.intendedModel_decisionRecall
    fallback _ setup.intended_bounded.wellFoundedHistories

end Vegas.SourceProgram
