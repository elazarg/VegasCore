module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.BindingSubmission

@[expose] public section

/-! # Honest policies and successful states

An honest policy binds a value at each active commitment it owns and discloses at
its active reveals. A successful state contains a value in each commitment and
publication cell.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Every active own commitment submits a value, and every active own reveal opens. -/
def Honest {who : Player} : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → BehavioralPolicy who program → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample _ _ _ next, policy => Honest next policy
  | _, _, .commit _ owner _ _ next, policy =>
      (∀ (own : owner = who) view active choice, choice ∈ (policy.1 own view active).support →
        ∃ value, choice = some (.success value)) ∧ Honest next policy.2
  | _, _, .reveal _ _ _ _ _ _ next, policy =>
      (∀ own view active, false ∉ (policy.1 own view active).support) ∧ Honest next policy.2

/-- No cell records a failure: every binding holds a value, and every
publication carries one. -/
structure Successful {Γ : SourceCtx Player L} (state : State L Γ) : Prop where
  /-- Every private cell is bound to a value. -/
  bindings : ∀ {x o τ} (h : HasVar Γ x (.commitment o τ)),
    ∃ value, state.get h = .success value
  /-- Every publication carries a value. -/
  publications : ∀ {x τ} (h : HasVar Γ x (.publication τ)),
    ∃ value, state.get h = .success value

end Vegas.SourceProgram
