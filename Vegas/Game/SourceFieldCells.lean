module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphPrefixReadout
public import Vegas.Compile.EventGraphResolutionFields
public import Vegas.Pending.OpeningEvidence
public import Vegas.Source.CellLookup

@[expose] public section

/-! # The source cell of a graph field

Every field of the default graph is the field of one source cell (`Vegas.fieldCell`). An
initial input is the cell of the setup context at its position, and an event's output is the
cell that its source node binds. The layout of the field is that of the cell
(`Vegas.layout_fieldCell`). The binding that a reveal reads is the field of the commitment that
it reveals (`Vegas.fieldCell_resolveBinding`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem inputLayout_get : ∀ (Γ : SourceCtx Player L) (input : Fin Γ.length),
    inputLayout Γ input = cellField (Γ.get input).2
  | [], input => Fin.elim0 input
  | (_, kind) :: Γ, input => by
      cases input using Fin.cases with
      | zero => cases kind <;> rfl
      | succ input => exact inputLayout_get Γ input

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem inputId_get {Γ : SourceCtx Player L} {name : VarId} {kind : CellTy Player L}
    (source : HasVar Γ name kind) : Γ.get (inputId source) = (name, kind) := by
  induction source with
  | here => rfl
  | there source ih => exact ih

end Vegas.SourceProgram

namespace Vegas

open SourceProgram EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Every compiled input index is the position of a source context member. -/
theorem exists_hasVar_of_inputId : ∀ (Γ : SourceCtx Player L) (input : Fin Γ.length),
    ∃ (name : VarId) (kind : CellTy Player L) (source : HasVar Γ name kind),
      inputId source = input
  | [], input => Fin.elim0 input
  | (name, kind) :: Γ, input => by
      cases input using Fin.cases with
      | zero => exact ⟨name, kind, .here, rfl⟩
      | succ input =>
          obtain ⟨other, otherKind, source, rfl⟩ := exists_hasVar_of_inputId Γ input
          exact ⟨other, otherKind, .there source, rfl⟩

/-- The source cell of a field of the default graph. -/
def fieldCell (setup : Setup (Player := Player) (L := L)) :
    setup.informationGraph.Field → VarId × CellTy Player L
  | .inl input => setup.context.get input
  | .inr event => eventCell setup.program event

theorem layout_fieldCell (setup : Setup (Player := Player) (L := L))
    (field : setup.informationGraph.Field) :
    setup.informationGraph.layout field = cellField (fieldCell setup field).2 := by
  cases field with
  | inl input => exact inputLayout_get setup.context input
  | inr event => exact outputLayout_eventCell setup.program event

/-- The resolve nodes of the default graph read the fields of the commitment
cells their reveals reveal. -/
theorem nodes_revealedCell (setup : Setup (Player := Player) (L := L))
    (event : setup.informationGraph.EventId) :
    ((setup.informationGraph.nodes event).resolutionField?).map (fieldCell setup) =
      revealedCell setup.program event := by
  conv_rhs => rw [← show (revealedCell setup.program event).map id =
    revealedCell setup.program event from congrFun Option.map_id _]
  apply compileRankedNodes_resolution_label id
  · intro name cell source
    exact inputId_get source
  · intro index
    rfl

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A cell whose field is a binding is a commitment cell. -/
theorem cellField_eq_binding {kind : CellTy Player L} {owner : Player} {payload : L.Ty}
    (same : cellField kind = .binding owner payload) : kind = .commitment owner payload := by
  cases kind with
  | publicData | privateInput | publication => cases same
  | commitment => cases same; rfl

variable {setup : Setup (Player := Player) (L := L)}

/-- **The binding a resolve event reads is the commitment cell it reveals.** At
an event whose node code is a resolve node, the event is a reveal of a commitment
name, and the binding field the node reads is the field of that commitment
cell. -/
theorem fieldCell_resolveBinding {event : setup.informationGraph.EventId} {owner : Player}
    {payload : L.Ty} {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner
      payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    (outputEq : setup.informationGraph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks) :
    ∃ name, resolutionName? setup.program event = some name ∧
      revealedCell setup.program event = some (name, .commitment owner payload) ∧
      fieldCell setup binding.field = (name, .commitment owner payload) := by
  have kind := cellField_eq_binding
    ((layout_fieldCell setup binding.field).symm.trans binding.layout_eq)
  have cell : fieldCell setup binding.field =
      ((fieldCell setup binding.field).1, .commitment owner payload) := Prod.ext rfl kind
  have revealed : revealedCell setup.program event = some (fieldCell setup binding.field) := by
    rw [← nodes_revealedCell setup event,
      ← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq]
    rfl
  rw [cell] at revealed
  refine ⟨_, ?_, revealed, cell⟩
  rw [← revealedCell_map_fst, revealed]
  rfl

end Vegas
