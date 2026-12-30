module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Decoding.Prefix
public import Vegas.Compile.Lowering.ResolutionFields
public import Vegas.Ledger.Execution.OpeningCertificate
public import Vegas.Source.Protocol.VariableLookup

@[expose] public section

/-! # The source variable of a graph field

Every field of the graph in program order is the field of one source variable (`Vegas.fieldVar`). An
initial input is the variable of the setup context at its position, and an event's output is the
variable that its source node binds. The layout of the field is that of the variable
(`Vegas.layout_fieldVar`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem inputLayout_get : ∀ (Γ : SourceCtx Player L) (input : Fin Γ.length),
    inputLayout Γ input = varField (Γ.get input).2
  | [], input => Fin.elim0 input
  | (_, kind) :: Γ, input => by
      cases input using Fin.cases with
      | zero => cases kind <;> rfl
      | succ input => exact inputLayout_get Γ input

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem inputId_get {Γ : SourceCtx Player L} {name : VarId} {kind : VarTy Player L}
    (source : HasVar Γ name kind) : Γ.get (inputId source) = (name, kind) := by
  induction source with
  | here => rfl
  | there source ih => exact ih

end Vegas.SourceProgram

namespace Vegas

open SourceProgram Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Every compiled input index is the position of a source context member. -/
theorem exists_hasVar_of_inputId : ∀ (Γ : SourceCtx Player L) (input : Fin Γ.length),
    ∃ (name : VarId) (kind : VarTy Player L) (source : HasVar Γ name kind),
      inputId source = input
  | [], input => Fin.elim0 input
  | (name, kind) :: Γ, input => by
      cases input using Fin.cases with
      | zero => exact ⟨name, kind, .here, rfl⟩
      | succ input =>
          obtain ⟨other, otherKind, source, rfl⟩ := exists_hasVar_of_inputId Γ input
          exact ⟨other, otherKind, .there source, rfl⟩

/-- The source variable of a field of the graph in program order. -/
def fieldVar (setup : Setup (Player := Player) (L := L)) :
    setup.programOrderGraph.Field → VarId × VarTy Player L
  | .inl input => setup.context.get input
  | .inr event => eventVar setup.program event

theorem layout_fieldVar (setup : Setup (Player := Player) (L := L))
    (field : setup.programOrderGraph.Field) :
    setup.programOrderGraph.layout field = varField (fieldVar setup field).2 := by
  cases field with
  | inl input => exact inputLayout_get setup.context input
  | inr event => exact outputLayout_eventVar setup.program event

/-- The resolve nodes of the graph in program order read the fields of the commitment
variables their reveals reveal. -/
theorem nodes_revealedVar (setup : Setup (Player := Player) (L := L))
    (event : setup.programOrderGraph.EventId) :
    ((setup.programOrderGraph.nodes event).resolutionField?).map (fieldVar setup) =
      revealedVar setup.program event := by
  conv_rhs => rw [← show (revealedVar setup.program event).map id =
    revealedVar setup.program event from congrFun Option.map_id _]
  apply compileRankedNodes_resolution_label id
  · intro name kind source
    exact inputId_get source
  · intro index
    rfl

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A variable whose field is a binding is a commitment variable. -/
theorem varField_eq_binding {kind : VarTy Player L} {owner : Player} {payload : L.Ty}
    (same : varField kind = .binding owner payload) : kind = .commitment owner payload := by
  cases kind with
  | publicData | privateInput | publication => cases same
  | commitment => cases same; rfl

variable {setup : Setup (Player := Player) (L := L)}

end Vegas
