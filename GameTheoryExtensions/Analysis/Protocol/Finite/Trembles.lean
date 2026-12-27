module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Finite.Consistency

@[expose] public section

/-! # Finite certificates for off-path posteriors from a common monomial tremble -/

namespace GameTheory.Protocol.InformationModel

open Filter
open scoped Topology

/-- The exponent of a history is the sum of the exponents of its action factors. -/
def trembleOrder {K V : Type} (order : V → ℕ) (factors : List (K ⊕ V)) : ℕ :=
  (factors.map (Sum.elim (fun _ => 0) order)).sum

/-- After division by the common power for a fiber, higher-order histories vanish. -/
def leadingMass {K V R : Type} [MonoidWithZero R] (value : K → R) (weight : V → R)
    (order : V → ℕ) (minimum : ℕ) (factors : List (K ⊕ V)) : R :=
  if trembleOrder order factors = minimum then evalFactors value weight factors else 0

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]

/-- Finite tests for the posterior of a normalized monomial perturbation. One order
and positive weight per action serve every site. Each fiber supplies a lower bound
on its history orders and must have strictly positive surviving mass. -/
structure TrembleCertificate {R : Type} [Field R] [LinearOrder R]
    (paths : E.History → List (K ⊕ M.ActionCoordinate)) (value : K → R)
    (action : M.ActionCoordinate → R) (belief : M.BeliefCoordinate → R)
    (order : M.ActionCoordinate → ℕ) (weight : M.ActionCoordinate → R)
    (minimum : ∀ i, M.InformationSite i → ℕ) : Prop where
  positive : ∀ v, 0 < weight v
  action_eq : ∀ v, (if order v = 0 then weight v else 0) = action v
  lower : ∀ i s (h : M.InformationHistory i s.1),
    minimum i s ≤ trembleOrder order (paths h.1)
  mass_pos : ∀ i s, 0 < ∑ h : M.InformationHistory i s.1,
    leadingMass value weight order (minimum i s) (paths h.1)
  posterior : ∀ i s (h : M.InformationHistory i s.1),
    belief ⟨i, s, h⟩ * (∑ k : M.InformationHistory i s.1,
      leadingMass value weight order (minimum i s) (paths k.1)) =
      leadingMass value weight order (minimum i s) (paths h.1)

variable [Finite ι] [Finite E.History]

end GameTheory.Protocol.InformationModel
