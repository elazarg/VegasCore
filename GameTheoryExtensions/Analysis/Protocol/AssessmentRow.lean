module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace GameTheory.Protocol

/-- Rational data for checking one row, with exponents and coefficients for the
histories in its belief fiber and one continuation score per pure choice. -/
structure AssessmentRow (A H : Type) where
  action : A → ℚ
  order : A → ℕ
  weight : A → ℚ
  belief : H → ℚ
  historyOrder : H → ℕ
  coefficient : H → ℚ
  minimum : ℕ
  score : ℚ
  pureScore : A → ℚ

namespace AssessmentRow
variable {A H : Type} [Fintype A] [Fintype H] (r : AssessmentRow A H)

def mass (h : H) : ℚ := if r.historyOrder h = r.minimum then r.coefficient h else 0

@[mk_iff valid_iff]
structure Valid : Prop where
  action_total : ∑ a, r.action a = 1
  weight_pos : ∀ a, 0 < r.weight a
  action_eq : ∀ a, (if r.order a = 0 then r.weight a else 0) = r.action a
  belief_nonneg : ∀ h, 0 ≤ r.belief h
  belief_total : ∑ h, r.belief h = 1
  lower : ∀ h, r.minimum ≤ r.historyOrder h
  mass_pos : 0 < ∑ h, r.mass h
  posterior : ∀ h, r.belief h * (∑ k, r.mass k) = r.mass h
  optimal : ∀ a, r.pureScore a ≤ r.score

instance : Decidable r.Valid := by rw [valid_iff]; infer_instance

/-- Relabel a serialized row with the native action and history enumerations. -/
def reindex {B J : Type} (a : B ≃ A) (h : J ≃ H) : AssessmentRow B J where
  action := r.action ∘ a
  order := r.order ∘ a
  weight := r.weight ∘ a
  belief := r.belief ∘ h
  historyOrder := r.historyOrder ∘ h
  coefficient := r.coefficient ∘ h
  minimum := r.minimum
  score := r.score
  pureScore := r.pureScore ∘ a

theorem Valid.reindex {B J : Type} [Fintype B] [Fintype J] {r : AssessmentRow A H}
    (valid : r.Valid) (a : B ≃ A) (h : J ≃ H) : (r.reindex a h).Valid := by
  have sumMass : ∑ j, (r.reindex a h).mass j = ∑ j, r.mass j := h.sum_comp r.mass
  refine ⟨(a.sum_comp r.action).trans valid.action_total, fun b => valid.weight_pos (a b),
    fun b => valid.action_eq (a b), fun j => valid.belief_nonneg (h j),
    (h.sum_comp r.belief).trans valid.belief_total, fun j => valid.lower (h j),
    sumMass.symm ▸ valid.mass_pos, ?_, fun b => valid.optimal (a b)⟩
  intro j
  rw [sumMass]
  exact valid.posterior (h j)

end AssessmentRow
end GameTheory.Protocol
