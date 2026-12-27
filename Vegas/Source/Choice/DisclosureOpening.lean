module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Choice.DisclosureBehavioral
public import Vegas.Source.Choice.Disclosure

@[expose] public section

/-! # Opening every effective binding

An opening discloses exactly when its guarded publication would contain a
value. The opening profile normalizes an always-disclosing source profile.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Retain binding kernels and attempt every opening that would publish a value. -/
def BehavioralPolicy.authenticOpening {who : Player} {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (policy : BehavioralPolicy who program) : BehavioralPolicy who program :=
  (policy.forceDisclose program).normalizeDisclosures program

/-- A law on decisions that never refuses discloses surely. -/
theorem eq_pure_true_of_false_not_mem {law : PMF Bool} (never : false ∉ law.support) :
    law = PMF.pure true := by
  have refused : law false = 0 := (PMF.apply_eq_zero_iff law false).mpr never
  have total := law.tsum_coe
  rw [tsum_bool, refused, zero_add] at total
  ext decision
  cases decision
  · rw [refused, PMF.pure_apply, ite_eq_right Bool.false_ne_true]
  · rw [total, PMF.pure_apply, ite_eq_left rfl]

/-- Forcing a disclosing policy to disclose changes nothing. -/
theorem BehavioralPolicy.forceDisclose_eq_of_disclosing {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (policy : BehavioralPolicy who program) → Disclosing program policy →
      policy.forceDisclose program = policy
  | _, _, .ret _, _, _ => rfl
  | _, _, .sample _ _ _ next, policy, disclosing =>
      forceDisclose_eq_of_disclosing next policy disclosing
  | _, _, .commit _ _ _ _ next, policy, disclosing => by
      change (policy.1, policy.2.forceDisclose next) = policy
      rw [forceDisclose_eq_of_disclosing next policy.2 disclosing]
  | _, _, .reveal _ _ _ _ _ _ next, policy, disclosing => by
      change ((fun _ _ _ => PMF.pure true), policy.2.forceDisclose next) = policy
      rw [forceDisclose_eq_of_disclosing next policy.2 disclosing.2]
      refine Prod.ext ?_ rfl
      funext own view active
      exact (eq_pure_true_of_false_not_mem (disclosing.1 own view active)).symm

end Vegas.SourceProgram
