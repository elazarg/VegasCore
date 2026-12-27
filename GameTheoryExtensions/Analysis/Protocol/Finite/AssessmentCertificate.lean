module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Finite.AssessmentRow
public import GameTheoryExtensions.Analysis.Protocol.Finite.Equilibrium
public import GameTheoryExtensions.Analysis.Protocol.Finite.Trembles
public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialFromNash

@[expose] public section

/-! # Rational certificates for finite sequential equilibria with decision recall -/

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)]
  [DecidableEq ((i : ι) × M.InformationSite i)] [DecidableEq M.ActionCoordinate]

/-- Change one row to a point mass, retaining all other coordinates. -/
def pureChoiceWeights {R : Type} [Zero R] [One R] (base : M.ActionCoordinate → R)
    (choice v : M.ActionCoordinate) : R :=
  if (⟨v.1, v.2.1⟩ : (i : ι) × M.InformationSite i) = ⟨choice.1, choice.2.1⟩ then
    if v = choice then 1 else 0
  else base v

variable [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]

/-- Candidate coordinates and a common system of tremble orders and weights.
All fields use only finite indices and rational arithmetic. -/
structure RationalAssessmentWitness where
  action : M.ActionCoordinate → ℚ
  belief : M.BeliefCoordinate → ℚ
  order : M.ActionCoordinate → ℕ
  weight : M.ActionCoordinate → ℚ
  minimum : ∀ i, M.InformationSite i → ℕ

variable (table : ChanceTable E K) (value : K → ℚ) (fuel : ℕ) (payoff : ι → E.History → ℚ)

/-- The primitive tests on a rational witness, including one payoff inequality per
choice at every genuine decision site. -/
def RationalAssessmentWitness.Valid (w : M.RationalAssessmentWitness)
    : Prop :=
  (∀ i s, ∑ c, w.action ⟨i, s, c⟩ = 1) ∧
  (∀ v, 0 ≤ w.belief v) ∧ (∀ i s, ∑ h, w.belief ⟨i, s, h⟩ = 1) ∧
  M.TrembleCertificate (fun h => M.reachFactors table.players table.chance h.trace)
    value w.action w.belief w.order w.weight w.minimum ∧
  ∀ i (s : M.InformationSite i) c,
    M.continuationScore table value (M.pureChoiceWeights w.action ⟨i, s, c⟩) w.belief s
        fuel (payoff i) ≤ M.continuationScore table value w.action w.belief s fuel (payoff i)

/-- Form the same local test consumed by the indexed rational verifier, using
the actual legal history factors of the protocol. -/
def RationalAssessmentWitness.row (w : M.RationalAssessmentWitness) (i : ι)
    (s : M.InformationSite i) : AssessmentRow (M.Choice i s.1) (M.InformationHistory i s.1) where
  action c := w.action ⟨i, s, c⟩
  order c := w.order ⟨i, s, c⟩
  weight c := w.weight ⟨i, s, c⟩
  belief h := w.belief ⟨i, s, h⟩
  historyOrder h := trembleOrder w.order (M.reachFactors table.players table.chance h.1.trace)
  coefficient h := evalFactors value w.weight (M.reachFactors table.players table.chance h.1.trace)
  minimum := w.minimum i s
  score := M.continuationScore table value w.action w.belief s fuel (payoff i)
  pureScore c := M.continuationScore table value (M.pureChoiceWeights w.action ⟨i, s, c⟩)
    w.belief s fuel (payoff i)

omit [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)] in
theorem RationalAssessmentWitness.valid_iff_rows (w : M.RationalAssessmentWitness) :
    w.Valid M table value fuel payoff ↔ ∀ i s, (w.row M table value fuel payoff i s).Valid := by
  constructor
  · rintro ⟨total, pos, norm, tr, opt⟩ i s
    exact ⟨total i s, fun _ => tr.positive _, fun _ => tr.action_eq _, fun _ => pos _, norm i s,
      tr.lower i s, tr.mass_pos i s, tr.posterior i s, opt i s⟩
  · intro pass
    exact ⟨fun i s => (pass i s).action_total, fun ⟨i, s, h⟩ => (pass i s).belief_nonneg h,
      fun i s => (pass i s).belief_total,
      ⟨fun ⟨i, s, c⟩ => (pass i s).weight_pos c, fun ⟨i, s, c⟩ => (pass i s).action_eq c,
        fun i s => (pass i s).lower, fun i s => (pass i s).mass_pos,
        fun i s => (pass i s).posterior⟩, fun i s => (pass i s).optimal⟩

instance RationalAssessmentWitness.decidableValid
    [Fintype ι] [∀ i, Fintype (M.InformationSite i)] (w : M.RationalAssessmentWitness) :
    Decidable (w.Valid M table value fuel payoff) :=
  decidable_of_iff _ (w.valid_iff_rows M table value fuel payoff).symm

variable [Finite ι] [E.FiniteMovers]

end GameTheory.Protocol.InformationModel
