module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Assembly
public import Vegas.EventGraph.Structure.ResolutionFields

@[expose] public section

/-! # A compiled commitment has at most one resolution event

Source publication accounting consumes each commitment name once. The lowerer
retains that discipline as a property of graph fields, independently of any
representation of commitment handles on the ledger or certificates.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The commitment cell a reveal event reveals, and nothing at other events. -/
def revealedCell : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) → Fin (eventCount program) →
      Option (VarId × CellTy Player L)
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ _ _ next, event => Fin.cases none (revealedCell next) event
  | _, _, .commit _ _ _ _ next, event => Fin.cases none (revealedCell next) event
  | _, _, .reveal (payload := payload) _ owner name _ _ _ next, event =>
      Fin.cases (some (name, .commitment owner payload)) (revealedCell next) event

/-- The lowerer preserves every labelling of revealed source cells that agrees
with its typed references and output embedding. -/
theorem compileRankedNodes_resolution_label {Label : Type*} {inputCount totalCount : Nat}
    {inputs : Fin inputCount → Vegas.EventGraph.EventField Player L}
    {outputs : Fin totalCount → Vegas.EventGraph.EventField Player L}
    (label : VarId × CellTy Player L → Label)
    (labelOf : Fin inputCount ⊕ Fin totalCount → Label) :
    ∀ {Γ : SourceCtx Player L} {openNames : Finset VarId}
      (program : SourceProgram Player L Γ openNames)
      (refs : ContextRefs (Vegas.EventGraph.fieldLayout inputs outputs) Γ)
      (revelations : Revelations Γ) (registry : Registry Γ)
      (embedding : OutputEmbedding inputs outputs program)
      (refsBefore : ContextRefsBefore refs embedding),
      (∀ {name cell} (source : HasVar Γ name cell),
        labelOf (refs.get source).field = label (name, cell)) →
      (∀ index, labelOf (.inr (embedding.event index)) = label (eventCell program index)) →
      ∀ index, ((compileRankedNodes program refs revelations registry embedding refsBefore
        index).code.resolutionField?).map labelOf = (revealedCell program index).map label := by
  intro Γ openNames program
  induction program with
  | ret => intro _ _ _ _ _ _ _ index; exact Fin.elim0 index
  | sample name fresh law next ih =>
      intro refs revelations registry embedding before named outputsNamed index
      cases index using Fin.cases with
      | zero => rfl
      | succ index =>
          apply ih
          · intro readName cell source
            cases source with
            | here => exact outputsNamed ⟨0, Nat.zero_lt_succ _⟩
            | there source => exact named source
          · intro remaining
            exact outputsNamed (Fin.succ remaining)
  | commit name owner fresh guard next ih =>
      intro refs revelations registry embedding before named outputsNamed index
      cases index using Fin.cases with
      | zero => rfl
      | succ index =>
          apply ih
          · intro readName cell source
            cases source with
            | here => exact outputsNamed ⟨0, Nat.zero_lt_succ _⟩
            | there source => exact named source
          · intro remaining
            exact outputsNamed (Fin.succ remaining)
  | reveal published owner name fresh selected unresolved next ih =>
      intro refs revelations registry embedding before named outputsNamed index
      cases index using Fin.cases with
      | zero => exact congrArg some (named selected)
      | succ index =>
          apply ih
          · intro readName cell source
            cases source with
            | here => exact outputsNamed ⟨0, Nat.zero_lt_succ _⟩
            | there source => exact named source
          · intro remaining
            exact outputsNamed (Fin.succ remaining)

end Vegas
