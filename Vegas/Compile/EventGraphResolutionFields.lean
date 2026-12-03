module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphAssembly
public import Vegas.EventGraph.ResolutionFields

@[expose] public section

/-! # A compiled commitment has at most one resolution event

Source publication accounting consumes each commitment name once. The lowerer
retains that discipline as a property of graph fields, independently of any
runtime representation of commitment handles or certificates.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

def resolutionName? : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) → Fin (eventCount program) → Option VarId
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ _ _ next, event => Fin.cases none (resolutionName? next) event
  | _, _, .commit _ _ _ _ next, event => Fin.cases none (resolutionName? next) event
  | _, _, .reveal _ _ name _ _ _ next, event =>
      Fin.cases (some name) (resolutionName? next) event

def inputName : (Γ : SourceCtx Player L) → Fin Γ.length → VarId
  | [], index => Fin.elim0 index
  | (name, _) :: Γ, index => Fin.cases name (inputName Γ) index

omit [DecidableEq Player] [IExpr.ResultTypes L] in
@[simp] theorem inputName_inputId {Γ : SourceCtx Player L} {name : VarId}
    {cell : CellTy Player L} (source : HasVar Γ name cell) :
    inputName Γ (inputId source) = name := by
  induction source with
  | here => rfl
  | there source ih => exact ih

/-- The commitment cell a reveal event reveals, and nothing at other events. -/
def revealedCell : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) → Fin (eventCount program) →
      Option (VarId × CellTy Player L)
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ _ _ next, event => Fin.cases none (revealedCell next) event
  | _, _, .commit _ _ _ _ next, event => Fin.cases none (revealedCell next) event
  | _, _, .reveal (payload := payload) _ owner name _ _ _ next, event =>
      Fin.cases (some (name, .commitment owner payload)) (revealedCell next) event

/-- The name of the revealed commitment cell is the resolution name. -/
theorem revealedCell_map_fst : ∀ {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) (event : Fin (eventCount program)),
    (revealedCell program event).map Prod.fst = resolutionName? program event
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ _ _ next, event => by
      cases event using Fin.cases with
      | zero => rfl
      | succ event => exact revealedCell_map_fst next event
  | _, _, .commit _ _ _ _ next, event => by
      cases event using Fin.cases with
      | zero => rfl
      | succ event => exact revealedCell_map_fst next event
  | _, _, .reveal _ _ _ _ _ _ next, event => by
      cases event using Fin.cases with
      | zero => rfl
      | succ event => exact revealedCell_map_fst next event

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
