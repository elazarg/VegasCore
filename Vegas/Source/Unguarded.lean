module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.IntendedGame

@[expose] public section

/-! # Programs whose guards accept everything

In such a program (`Vegas.SourceProgram.Unguarded`), if only values can be committed, every action
follows the rules or omits something (`Vegas.SourceProgram.Unguarded.offeredMenu`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- No guard is predicted to reject a value. -/
def Unguarded : {Γ : SourceCtx Player L} → {O : Finset VarId} → SourceProgram Player L Γ O → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ _ next => next.Unguarded
  | _, _, .commit _ _ _ guard next =>
      (∀ observation value, guard.predicts observation value = true) ∧ next.Unguarded
  | _, _, .reveal _ _ _ _ _ _ next => next.Unguarded

theorem Unguarded.available {who : Player} {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} (accepts : program.Unguarded)
    (view : ProtocolView who program) :
    ProtocolView.available who program (.values program) view ⊆
      ProtocolView.withholdingAvailable who program view := by
  induction program with
  | ret => exact fun _ impossible => impossible
  | sample _ _ _ _ ih =>
      cases view with
      | inl => exact fun _ impossible => impossible
      | inr later => exact ih accepts later
  | commit _ _ _ _ _ ih =>
      cases view with
      | inr later => exact ih accepts.2 later
      | inl =>
          rintro _ ⟨choice, admitted, rfl⟩
          match choice with
          | none => exact ⟨none, nofun, rfl⟩
          | some .failure => exact absurd admitted nofun
          | some (.success value) =>
              refine ⟨some value, fun _ _ same => ?_, rfl⟩
              subst same
              exact accepts.1 _ _
  | reveal _ _ _ _ _ _ _ ih =>
      cases view with
      | inr later => exact ih accepts later
      | inl => exact fun _ => id

theorem Unguarded.offeredMenu {who : Player} {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} (accepts : program.Unguarded)
    {view : ProtocolView who program} {choice : Option (OwnAction Player L)}
    (legal : ProtocolView.menu who program (.values program) view choice) :
    ProtocolView.offeredMenu true who program view choice := by
  cases choice with
  | none => exact legal
  | some action => exact ⟨legal.1, accepts.available view legal.2⟩

end Vegas.SourceProgram
