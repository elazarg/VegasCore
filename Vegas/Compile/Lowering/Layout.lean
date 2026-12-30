module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Accounting
public import Vegas.EventGraph.Structure.Basic

@[expose] public section

/-! # Source layouts for dependency-driven event graphs

This module assigns graph inputs and source-ranked event outputs without
erasing the source payload carried by a binding or publication.  It also
provides the typed reference environments used by the executable lowerer.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

/-- The event-graph field corresponding to one source variable.  In particular,
the original payload remains present in bindings and publications even when
`IExpr.ResultTypes.result` is not injective. -/
def varField : VarTy Player L → Vegas.EventGraph.EventField Player L
  | .publicData payload => .publicData payload
  | .privateInput owner payload => .privateInput owner payload
  | .commitment owner payload => .binding owner payload
  | .publication payload => .publication payload

/-- Initial source variables are graph inputs in their context order. -/
def inputLayout : (Γ : SourceCtx Player L) →
    Fin Γ.length → Vegas.EventGraph.EventField Player L
  | [], input => nomatch input
  | (_, kind) :: Γ, input => Fin.cases (varField kind) (inputLayout Γ) input

/-- The input position denoted by a typed source-context membership proof. -/
def inputId : {Γ : SourceCtx Player L} → {name : VarId} → {kind : VarTy Player L} →
    HasVar Γ name kind → Fin Γ.length
  | _ :: _, _, _, .here => 0
  | _ :: _, _, _, .there source => Fin.succ (inputId source)

omit [DecidableEq Player] R in
@[simp] theorem inputLayout_inputId {Γ : SourceCtx Player L}
    {name : VarId} {kind : VarTy Player L} (source : HasVar Γ name kind) :
    inputLayout Γ (inputId source) = varField kind := by
  induction source with
  | here => rfl
  | there source ih => exact ih

/-- Number of executable source operations.  `ret` contributes metadata for decoding, not
an executable event. -/
def eventCount : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    SourceProgram Player L Γ openNames → Nat
  | _, _, .ret _ => 0
  | _, _, .sample _ _ _ next => (eventCount next).succ
  | _, _, .commit _ _ _ _ next => (eventCount next).succ
  | _, _, .reveal _ _ _ _ _ _ next => (eventCount next).succ

/-- One output per source operation, numbered in program order. -/
def outputLayout : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) →
      Fin (eventCount program) → Vegas.EventGraph.EventField Player L
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample (payload := payload) _ _ _ next, event =>
      Fin.cases (.publicData payload) (outputLayout next) event
  | _, _, .commit (payload := payload) _ owner _ _ next, event =>
      Fin.cases (.binding owner payload) (outputLayout next) event
  | _, _, .reveal (payload := payload) _ _ _ _ _ _ next, event =>
      Fin.cases (.publication payload) (outputLayout next) event

namespace SourceProgram

/-- The name and kind of the variable an event binds. -/
def eventVar : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Fin (eventCount program) →
      VarId × VarTy Player L
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample (payload := payload) name _ _ next, event =>
      Fin.cases (name, .publicData payload) (eventVar next) event
  | _, _, .commit (payload := payload) name owner _ _ next, event =>
      Fin.cases (name, .commitment owner payload) (eventVar next) event
  | _, _, .reveal (payload := payload) published _ _ _ _ _ next, event =>
      Fin.cases (published, .publication payload) (eventVar next) event

theorem outputLayout_eventVar : ∀ {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (event : Fin (eventCount program)),
    outputLayout program event = varField (eventVar program event).2
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ _ _ next, event => by
      cases event using Fin.cases with
      | zero => rfl
      | succ event => exact outputLayout_eventVar next event
  | _, _, .commit _ _ _ _ next, event => by
      cases event using Fin.cases with
      | zero => rfl
      | succ event => exact outputLayout_eventVar next event
  | _, _, .reveal _ _ _ _ _ _ next, event => by
      cases event using Fin.cases with
      | zero => rfl
      | succ event => exact outputLayout_eventVar next event

end SourceProgram

/-- Typed references for every variable in one source prefix. -/
structure ContextRefs {Field : Type}
    (layout : Field → Vegas.EventGraph.EventField Player L)
    (Γ : SourceCtx Player L) where
  get : ∀ {name kind}, HasVar Γ name kind →
    Vegas.EventGraph.FieldRef layout (varField kind)

namespace ContextRefs

/-- Extend a source reference environment with a newly produced field. -/
def cons {Field : Type} {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} {name : VarId} {kind : VarTy Player L}
    (head : Vegas.EventGraph.FieldRef layout (varField kind))
    (tail : ContextRefs layout Γ) : ContextRefs layout ((name, kind) :: Γ) where
  get source := match source with
    | .here => head
    | .there source => tail.get source

/-- Initial source references target the input half of a combined graph
layout; the output layout is arbitrary here because no initial variable refers to
an event output. -/
def initial (Γ : SourceCtx Player L) {eventCount : Nat}
    (outputs : Fin eventCount → Vegas.EventGraph.EventField Player L) :
    ContextRefs (Vegas.EventGraph.fieldLayout (inputLayout Γ) outputs) Γ where
  get source :=
    { field := .inl (inputId source)
      layout_eq := inputLayout_inputId source }

end ContextRefs

/-- Encode initial source variables without changing their kinds: private inputs
remain ordinary values, while commitments retain their binding results. -/
def encodeInputs : {Γ : SourceCtx Player L} → State L Γ →
    (input : Fin Γ.length) → (inputLayout Γ input).Value
  | [], _, input => nomatch input
  | (_, .publicData _) :: _, state, input => Fin.cases
      (state.get .here)
      (encodeInputs (fun _ _ source => state.get (.there source))) input
  | (_, .commitment _ _payload) :: _, state, input => Fin.cases
      (state.get .here)
      (encodeInputs (fun _ _ source => state.get (.there source))) input
  | (_, .privateInput _ _payload) :: _, state, input => Fin.cases
      (state.get .here)
      (encodeInputs (fun _ _ source => state.get (.there source))) input
  | (_, .publication _) :: _, state, input => Fin.cases
      (state.get .here)
      (encodeInputs (fun _ _ source => state.get (.there source))) input

end Vegas
