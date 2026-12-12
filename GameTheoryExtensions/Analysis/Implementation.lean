module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Strategic implementation of an observable law

A candidate can be a profile, an assessment, or a joint witness for several
protocols. The equilibrium predicate fixes the deviations and payoffs. Fidelity
can constrain the same candidate even at histories of zero probability.
-/

namespace GameTheory

/-- A target game viewed through an observation and a solution concept. -/
structure ImplementationProblem (Candidate Outcome : Type*) where
  law : Candidate → PMF Outcome
  equilibrium : Candidate → Prop

namespace ImplementationProblem

variable {A B C O : Type*} {P : ImplementationProblem A O} {Q : ImplementationProblem B O}
  {T : ImplementationProblem C O} {μ : PMF O} {F G : A → Prop}

/-- The selected equilibrium satisfies the required fidelity and realizes the law. -/
def Implements (P : ImplementationProblem A O) (intended : PMF O) (faithful : A → Prop) : Prop :=
  ∃ a, faithful a ∧ P.law a = intended ∧ P.equilibrium a

/-- The error concerns observations. Incentive tolerance belongs to the game. -/
def Approximates (P : ImplementationProblem A O) (intended : PMF O) (faithful : A → Prop)
    (error : ℝ) : Prop :=
  ∃ a, faithful a ∧ PMF.WithinTV error (P.law a) intended ∧ P.equilibrium a

theorem approximates_zero_iff : P.Approximates μ F 0 ↔ P.Implements μ F := by
  constructor
  · rintro ⟨a, f, h, e⟩
    exact ⟨a, f, h.eq_of_zero, e⟩
  · rintro ⟨a, f, h, e⟩
    exact ⟨a, f, h ▸ PMF.WithinTV.refl (P.law a), e⟩

theorem Implements.weaken (h : P.Implements μ F) (weaker : ∀ a, F a → G a) :
    P.Implements μ G := by
  obtain ⟨a, f, law, eq⟩ := h
  exact ⟨a, weaker a f, law, eq⟩

/-- An obstruction must exclude every faithful candidate with the prescribed law. -/
theorem not_implements_iff :
    ¬ P.Implements μ F ↔ ∀ a, F a → P.law a = μ → ¬ P.equilibrium a := by
  simp [Implements]

/-- Every source equilibrium has a target implementation related to it. -/
def Preserves (P : ImplementationProblem A O) (Q : ImplementationProblem B O)
    (R : A → B → Prop) : Prop :=
  ∀ a, P.equilibrium a → Q.Implements (P.law a) (R a)

/-- Passes share the intermediate equilibrium, including all its off-path choices. -/
theorem Preserves.trans {R : A → B → Prop} {S : B → C → Prop}
    (first : P.Preserves Q R) (second : Q.Preserves T S) :
    P.Preserves T (fun a c => ∃ b, R a b ∧ S b c) := by
  intro a e
  obtain ⟨b, r, l, eb⟩ := first a e
  obtain ⟨c, s, m, ec⟩ := second b eb
  exact ⟨c, ⟨b, r, s⟩, m.trans l, ec⟩

/-- Errors add when the second pass implements the very candidate chosen by the first. -/
theorem Approximates.trans {R : A → B → Prop} {δ ε : ℝ}
    (first : P.Approximates μ F δ)
    (second : ∀ a, F a → P.equilibrium a → Q.Approximates (P.law a) (R a) ε) :
    Q.Approximates μ (fun b => ∃ a, F a ∧ R a b) (δ + ε) := by
  obtain ⟨a, f, l, e⟩ := first
  obtain ⟨b, r, m, eb⟩ := second a f e
  exact ⟨b, ⟨a, f, r⟩, by rw [add_comm]; exact m.trans l, eb⟩

end ImplementationProblem
end GameTheory
