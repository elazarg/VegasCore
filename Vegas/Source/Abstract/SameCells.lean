module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.DebtObservation

@[expose] public section

/-! # Points with the same cells have the same debts

Whether a player owes a failure at a program point depends only on the cells, the obligations and
the publication status. So two points at the same position with the same cells
(`Vegas.SourceProgram.ProtocolState.SameCells`) agree on every player's debts, if both carry the
obligations and the publication status that the program gives
(`Vegas.SourceProgram.ProtocolState.owesFailure_iff_of_sameCells`).
-/

noncomputable section

namespace Vegas.SourceProgram.ProtocolState

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- **Points with the same cells**: at the same position, with current
configurations holding the same cells. -/
def SameCells : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → ProtocolState program →
      Prop
  | _, _, .ret _ => fun left right => left.state = right.state
  | _, _, .sample _ _ _ next => fun left right =>
      match left, right with
      | .inl first, .inl second => first.state = second.state
      | .inr first, .inr second => SameCells next first second
      | _, _ => False
  | _, _, .commit _ _ _ _ next => fun left right =>
      match left, right with
      | .inl first, .inl second => first.state = second.state
      | .inr first, .inr second => SameCells next first second
      | _, _ => False
  | _, _, .reveal _ _ _ _ _ _ next => fun left right =>
      match left, right with
      | .inl first, .inl second => first.state = second.state
      | .inr first, .inr second => SameCells next first second
      | _, _ => False

/-- Points with the same cells have the same cells at the entry context. -/
theorem base_eq_of_sameCells : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (left right : ProtocolState program) →
    SameCells program left right → base program left = base program right
  | _, _, .ret _, _, _, same => same
  | _, _, .sample _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              have inner := base_eq_of_sameCells next first second same
              change (fun _ _ cell => (base next first).get (.there cell) : State L _) =
                fun _ _ cell => (base next second).get (.there cell)
              rw [inner]
  | _, _, .commit _ _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              have inner := base_eq_of_sameCells next first second same
              change (fun _ _ cell => (base next first).get (.there cell) : State L _) =
                fun _ _ cell => (base next second).get (.there cell)
              rw [inner]
  | _, _, .reveal _ _ _ _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              have inner := base_eq_of_sameCells next first second same
              change (fun _ _ cell => (base next first).get (.there cell) : State L _) =
                fun _ _ cell => (base next second).get (.there cell)
              rw [inner]

omit [IExpr.ResultTypes L] in
theorem config_indebted_iff_of_state {who : Player} {Γ : SourceCtx Player L}
    {unresolved : Finset VarId} {registry : Registry Γ} {revelations : Revelations Γ}
    {left right : Config Player L Γ}
    (leftStatic : left.registry = registry ∧ @left.revelations = @revelations)
    (rightStatic : right.registry = registry ∧ @right.revelations = @revelations)
    (same : left.state = right.state) :
    left.Indebted who unresolved ↔ right.Indebted who unresolved :=
  have observed := congrArg (sourceObserve who) same
  ⟨Config.Indebted.of_sourceObserve_eq (leftStatic.1.trans rightStatic.1.symm)
      (leftStatic.2.trans rightStatic.2.symm) observed,
    Config.Indebted.of_sourceObserve_eq (rightStatic.1.trans leftStatic.1.symm)
      (rightStatic.2.trans leftStatic.2.symm) observed.symm⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem config_failedBinding_iff_of_state {who : Player} {Γ : SourceCtx Player L}
    {unresolved : Finset VarId} {left right : Config Player L Γ}
    (same : left.state = right.state) :
    left.FailedBinding who unresolved ↔ right.FailedBinding who unresolved := by
  constructor <;> intro failed <;> refine ⟨failed.unique, ?_⟩
  · rw [← same]
    exact failed.pending
  · rw [same]
    exact failed.pending

/-- A debt to a guard is a function of the cells, among points carrying the
registry and publication status of their program point. -/
theorem indebted_iff_of_sameCells (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (registry : Registry Γ) →
    (revelations : Revelations Γ) → (left right : ProtocolState program) →
    StaticAt program registry revelations left → StaticAt program registry revelations right →
    SameCells program left right → (Indebted who program left ↔ Indebted who program right)
  | _, _, .ret _, _, _, _, _, leftStatic, rightStatic, same =>
      config_indebted_iff_of_state leftStatic rightStatic same
  | _, _, .sample _ _ _ next, _, _, left, right, leftStatic, rightStatic, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact config_indebted_iff_of_state leftStatic rightStatic same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              exact indebted_iff_of_sameCells who next _ _ first second leftStatic rightStatic
                same
  | _, _, .commit _ _ _ _ next, _, _, left, right, leftStatic, rightStatic, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact config_indebted_iff_of_state leftStatic rightStatic same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              exact indebted_iff_of_sameCells who next _ _ first second leftStatic rightStatic
                same
  | _, _, .reveal _ _ _ _ _ _ next, _, _, left, right, leftStatic, rightStatic, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact config_indebted_iff_of_state leftStatic rightStatic same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              change (_ ∧ _ = _) ∨ _ ↔ (_ ∧ _ = _) ∨ _
              rw [base_eq_of_sameCells next first second same,
                indebted_iff_of_sameCells who next _ _ first second leftStatic rightStatic same]

/-- A failed binding is a function of the cells. -/
theorem failedBinding_iff_of_sameCells (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (left right : ProtocolState program) →
    SameCells program left right →
      (FailedBinding who program left ↔ FailedBinding who program right)
  | _, _, .ret _, _, _, same => config_failedBinding_iff_of_state same
  | _, _, .sample _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact config_failedBinding_iff_of_state same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second => exact failedBinding_iff_of_sameCells who next first second same
  | _, _, .commit _ _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact config_failedBinding_iff_of_state same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second => exact failedBinding_iff_of_sameCells who next first second same
  | _, _, .reveal _ _ _ _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact config_failedBinding_iff_of_state same
          | inr _ => exact same.elim
      | inr first =>
          cases right with
          | inl _ => exact same.elim
          | inr second =>
              change (_ ∧ _ = _) ∨ _ ↔ (_ ∧ _ = _) ∨ _
              rw [base_eq_of_sameCells next first second same,
                failedBinding_iff_of_sameCells who next first second same]

/-- **Owing a failure is a function of the cells**, among points carrying the
registry and publication status of their program point. -/
theorem owesFailure_iff_of_sameCells (who : Player) {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) (registry : Registry Γ)
    (revelations : Revelations Γ) (left right : ProtocolState program)
    (leftStatic : StaticAt program registry revelations left)
    (rightStatic : StaticAt program registry revelations right)
    (same : SameCells program left right) :
    OwesFailure who program left ↔ OwesFailure who program right :=
  or_congr (indebted_iff_of_sameCells who program registry revelations left right leftStatic
    rightStatic same) (failedBinding_iff_of_sameCells who program left right same)

end Vegas.SourceProgram.ProtocolState
