module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Choice.AttemptBehavioral
public import Vegas.Source.Choice.Attempt

@[expose] public section

/-! # Opening every effective binding

An opening attempts exactly when its guarded publication would contain a
value. The opening profile normalizes a source profile that attempts every reveal.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Retain binding kernels and attempt every opening that would publish a value. -/
def BehavioralPolicy.authenticOpening {who : Player} {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (policy : BehavioralPolicy who program) : BehavioralPolicy who program :=
  (policy.forceAttempt program).normalizeAttempts program

/-- A law on decisions that never withholds attempts surely. -/
theorem eq_pure_true_of_false_not_mem {law : PMF Bool} (never : false ∉ law.support) :
    law = PMF.pure true := by
  have refused : law false = 0 := (PMF.apply_eq_zero_iff law false).mpr never
  have total := law.tsum_coe
  rw [tsum_bool, refused, zero_add] at total
  ext decision
  cases decision
  · rw [refused, PMF.pure_apply, ite_eq_right Bool.false_ne_true]
  · rw [total, PMF.pure_apply, ite_eq_left rfl]

/-- Forcing attempts changes nothing in a policy that attempts every reveal. -/
theorem BehavioralPolicy.forceAttempt_eq_of_attempting {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (policy : BehavioralPolicy who program) → Attempting program policy →
      policy.forceAttempt program = policy
  | _, _, .ret _, _, _ => rfl
  | _, _, .sample _ _ _ next, policy, attempting =>
      forceAttempt_eq_of_attempting next policy attempting
  | _, _, .commit _ _ _ _ next, policy, attempting => by
      change (policy.1, policy.2.forceAttempt next) = policy
      rw [forceAttempt_eq_of_attempting next policy.2 attempting]
  | _, _, .reveal _ _ _ _ _ _ next, policy, attempting => by
      change ((fun _ _ _ => PMF.pure true), policy.2.forceAttempt next) = policy
      rw [forceAttempt_eq_of_attempting next policy.2 attempting.2]
      refine Prod.ext ?_ rfl
      funext own view active
      exact (eq_pure_true_of_false_not_mem (attempting.1 own view active)).symm

end Vegas.SourceProgram
