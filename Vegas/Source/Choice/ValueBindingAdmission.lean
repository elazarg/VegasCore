module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Choice.ValueBinding
public import Vegas.Source.Protocol.BehavioralPolicy

@[expose] public section

/-! # Admission by the value and forfeiture interfaces

A behavioral policy is admitted by the value interface
(`Vegas.SourceProgram.CommitmentInterface.values`) exactly when it never
chooses an accepted unusable binding. Public omission is admitted. This is the
value-binding condition
(`Vegas.SourceProgram.ValueBinding`). The policies of the source protocol model
under the value interface are therefore the value-binding policies.
The forfeiture interface admits every source policy.
-/

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Successful value bindings are admitted by every commitment interface. -/
theorem BehavioralPolicy.admitted_of_valueBinding {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (policy : BehavioralPolicy who program) →
    ValueBinding program policy → (admission : CommitmentInterface program) →
    policy.Admitted program admission
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, policy, binding, admission =>
      admitted_of_valueBinding next policy binding admission
  | _, _, .commit _ _ _ _ next, policy, binding, admission => by
      refine ⟨?_, admitted_of_valueBinding next policy.2 binding.2
        (fun site => admission (some site))⟩
      intro own view active choice member
      cases choice with
      | none => trivial
      | some result =>
          cases result with
          | success value => exact CommitmentAdmission.admits_success _ value
          | failure => exact absurd member (binding.1 own view active)
  | _, _, .reveal _ _ _ _ _ _ next, policy, binding, admission =>
      admitted_of_valueBinding next policy.2 binding admission

/-- The forfeiture interface admits every source policy. -/
theorem BehavioralPolicy.admitted_forfeiture {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (policy : BehavioralPolicy who program) →
      policy.Admitted program (CommitmentInterface.forfeiture program)
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _ _ next, policy => admitted_forfeiture next policy
  | _, _, .commit _ _ _ _ next, policy => by
      refine ⟨fun _ _ _ choice _ => ?_, admitted_forfeiture next policy.2⟩
      rcases choice with _ | _ | _
      · trivial
      · rfl
      · trivial
  | _, _, .reveal _ _ _ _ _ _ next, policy => admitted_forfeiture next policy.2
end Vegas.SourceProgram
