module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.BindingSubmission

@[expose] public section

/-! # Honest play publishes what it bound

An honest policy binds a value at every commitment it owns and opens at every
reveal it owns. Public omission and accepted unusable bindings are both excluded
from an honest active commitment.

Honesty alone does not make a run succeed, because a retained guard may still
reject what was opened. The premise that it does not follows the run: at each
reveal, at the configurations this profile can actually be in when it gets
there. It cannot be a property of the program alone, and it cannot quantify over
every failure-free state either — a state binding a value the guard rejects is
failure-free, and no profile need ever produce it, so that reading would be
false for every guard that rejects anything.

Under both, no cell of a completed run records a failure.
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
