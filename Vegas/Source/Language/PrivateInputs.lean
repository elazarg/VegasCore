module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.InitialState

@[expose] public section

/-! # Persistent private inputs

Only setup introduces private inputs. Programs preserve these ordinary values,
policies observe their own, and publication accounting ignores them. The shared
typed environment retains correlations with all other initial data.
-/

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Carry an initial reference through the immutable extensions of a program. -/
def terminalRef {name : VarId} {kind : VarTy Player L} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (p : SourceProgram Player L Γ O) → HasVar Γ name kind →
      HasVar p.terminalCtx name kind
  | _, _, .ret _, input => input
  | _, _, .sample _ _ _ k, input => terminalRef k (.there input)
  | _, _, .commit _ _ _ _ k, input => terminalRef k (.there input)
  | _, _, .reveal _ _ _ _ _ _ k, input => terminalRef k (.there input)

/-- A terminal lookup of an initial reference agrees with the lookup in the initial state. -/
theorem terminalRef_get {name : VarId} {kind : VarTy Player L}
    {Γ : SourceCtx Player L} {O : Finset VarId} (p : SourceProgram Player L Γ O)
    (terminal : State L p.terminalCtx) (input : HasVar Γ name kind) :
    terminal.get (terminalRef p input) = (initialState p terminal).get input := by
  induction p with
  | ret => rfl
  | sample _ _ _ k ih => exact ih terminal (.there input)
  | commit _ _ _ _ k ih => exact ih terminal (.there input)
  | reveal _ _ _ _ _ _ k ih => exact ih terminal (.there input)

end Vegas.SourceProgram
