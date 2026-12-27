module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Basic

@[expose] public section

/-! # Admission rules

An admission rule says which submissions a binding admits in the game with disqualification. Both
rules allow public omission. The full rule also admits opaque unopenable bindings: these store
failure without a public disqualification until a failed opening. Admission constrains actual
active choices; automatic completion belongs to source execution.
-/

namespace Vegas.SourceProgram

/-- The value rule admits omission or a value, and the full rule also an unopenable candidate. -/
inductive AdmissionRule where
  | values
  | full
  deriving DecidableEq

/-- Both rules admit omission and ordinary payloads; only the full rule
admits an accepted unopenable binding. -/
def AdmissionRule.Admits {α : Type} :
    AdmissionRule → Option (PublicationResult α) → Prop
  | _, none | _, some (.success _) => True
  | admission, some .failure => admission = .full

@[simp] theorem AdmissionRule.admits_success {α : Type}
    (admission : AdmissionRule) (value : α) : admission.Admits (some (.success value)) :=
  trivial

@[simp] theorem AdmissionRule.admits_failure {α : Type}
    (admission : AdmissionRule) :
    admission.Admits (some (PublicationResult.failure (α := α))) ↔ admission = .full :=
  Iff.rfl

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Structural identities for exactly the commitment sites of a program.
At a commit, `none` is the current site and `some site` belongs to its suffix. -/
abbrev CommitSite : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    SourceProgram Player L Γ O → Type
  | _, _, .ret _ => Empty
  | _, _, .sample _ _ _ next => CommitSite next
  | _, _, .commit _ _ _ _ next => Option (CommitSite next)
  | _, _, .reveal _ _ _ _ _ _ next => CommitSite next

/-- An admission rule for each commitment site. -/
abbrev AdmissionRules {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) := CommitSite program → AdmissionRule

def AdmissionRules.values {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) : AdmissionRules program := fun _ => .values

def AdmissionRules.full {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) : AdmissionRules program := fun _ => .full

end Vegas.SourceProgram
