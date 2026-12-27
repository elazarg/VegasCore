module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.Probability
public import GameTheoryExtensions.Math.Probability.FiniteRational
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Exact sampling of rational rows with a uniform bounded integer -/

namespace Vegas.RationalDistribution

open GameTheory.Math.Probability

variable {α : Type}

/-- Least common denominator of the listed rational weights. -/
def commonDenominator : List (α × ℚ≥0) → Nat
  | [] => 1
  | (_, weight) :: tail => weight.den.lcm (commonDenominator tail)

theorem denominator_pos (xs : List (α × ℚ≥0)) : 0 < commonDenominator xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons head tail ih => exact Nat.lcm_pos head.2.den_pos ih

private theorem denominator_dvd {xs : List (α × ℚ≥0)} {entry : α × ℚ≥0}
    (member : entry ∈ xs) : entry.2.den ∣ commonDenominator xs := by
  induction xs with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with rfl | rest
      · exact Nat.dvd_lcm_left ..
      · exact (ih rest).trans (Nat.dvd_lcm_right ..)

/-- Number of tickets for this weight at a common denominator. -/
def ticketCount (d : Nat) (weight : ℚ≥0) : Nat := weight.num * (d / weight.den)

private theorem ticketCount_cast {d : Nat} (q : ℚ≥0) (divides : q.den ∣ d) :
    (ticketCount d q : ℚ≥0) = q * d := by
  rw [ticketCount, Nat.cast_mul, ← q.mul_den_eq_num, mul_assoc, ← Nat.cast_mul,
    Nat.mul_div_cancel' divides]

/-- Read the entry whose consecutive interval contains the ticket. -/
def selectInterval : (xs : List (α × Nat)) → Fin ((xs.map Prod.snd).sum) → α
  | [], ticket => Fin.elim0 ticket
  | (value, _) :: tail, ticket => Fin.addCases (fun _ => value) (selectInterval tail) ticket

private theorem sum_choose (xs : List (α × Nat)) (f : α → ENNReal) :
    ∑ t, f (selectInterval xs t) = (xs.map (fun e => (e.2 : ENNReal) * f e.1)).sum := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
      rcases head with ⟨value, width⟩
      change (∑ t : Fin (width + (tail.map Prod.snd).sum), f (Fin.addCases
        (fun _ => value) (selectInterval tail) t)) = _
      simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ih, List.map_cons, List.sum_cons]

/-- A compiled choice consumes one fresh uniform ticket below its positive bound.
The table need only store one interval per input entry. -/
structure Sampler (α : Type) where
  bound : Nat
  positive : 0 < bound
  sample : Fin bound → α

/-- The semantic law of an activation using a fresh uniform ticket. -/
noncomputable def Sampler.law (sampler : Sampler α) : PMF α :=
  letI : NeZero sampler.bound := ⟨sampler.positive.ne'⟩
  (uniformLaw (Fin sampler.bound)).map sampler.sample

/-- One bounded uniform draw gives rational probability to every emitted response. -/
theorem Sampler.finiteRational (sampler : Sampler α) : FiniteRational sampler.law := by
  let : NeZero sampler.bound := ⟨sampler.positive.ne'⟩
  exact (FiniteRational.uniform (Fin sampler.bound)).map _

/-- Convert the weights to integer widths using a precomputed common denominator. -/
def intervals (law : RationalDistribution α) (d : Nat) : List (α × Nat) :=
  law.entries.map fun e => (e.1, ticketCount d e.2)

theorem interval_sum (law : RationalDistribution α) :
    ((law.intervals (commonDenominator law.entries)).map Prod.snd).sum =
      commonDenominator law.entries := by
  let d := commonDenominator law.entries
  have scaled : ((((law.intervals d).map Prod.snd).sum : Nat) : ℚ≥0) =
      (law.entries.map Prod.snd).sum * d := by
    rw [Nat.cast_list_sum, ← List.sum_map_mul_right]
    apply congrArg List.sum
    simp only [intervals, List.map_map]
    apply List.map_congr_left
    intro e used
    exact ticketCount_cast _ (denominator_dvd used)
  rw [law.normalized, one_mul] at scaled
  exact_mod_cast scaled

/-- Clear the denominators once and assign each entry consecutive tickets. -/
def compileSampler (law : RationalDistribution α) : Sampler α :=
  let d := commonDenominator law.entries
  let table := law.intervals d
  ⟨d, denominator_pos _, fun t => selectInterval table
    (t.cast law.interval_sum.symm)⟩

/-- Interpreting the ticket as uniform gives exactly the input PMF, including
rows with repeated actions and zero weights. -/
theorem compileSampler_correct (law : RationalDistribution α) :
    law.compileSampler.law = law.denote := by
  classical
  let d := commonDenominator law.entries
  let table := law.intervals d
  have total := law.interval_sum
  unfold Sampler.law
  ext value
  rw [PMF.map_apply, tsum_fintype, law.denote_apply]
  simp only [uniformLaw_apply, Fintype.card_fin]
  let f := fun x : α => if value = x then (d : ENNReal)⁻¹ else 0
  change (∑ t : Fin d, f (selectInterval table (t.cast total.symm))) = _
  rw [← Equiv.sum_comp (finCongr total)
    (fun t : Fin d => f (selectInterval table (t.cast total.symm)))]
  simp only [finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  change (∑ t : Fin ((table.map Prod.snd).sum), f (selectInterval table t)) = _
  rw [sum_choose table f]
  rw [← List.sum_ofFn]
  let mass := fun e : α × ℚ≥0 => if value = e.1 then entryMass e else 0
  change _ = (List.ofFn (mass ∘ law.entries.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]
  apply congrArg List.sum
  simp only [table, intervals, List.map_map]
  apply List.map_congr_left
  intro e used
  change (ticketCount d e.2 : ENNReal) * f e.1 = mass e
  by_cases same : value = e.1
  · simp only [f, mass, same, ite_true, entryMass]
    have casted : (ticketCount d e.2 : ENNReal) = entryMass e * d := by
      have eq := congrArg (fun q : ℚ≥0 => ((q : NNReal) : ENNReal))
        (ticketCount_cast e.2 (d := d) (denominator_dvd used))
      simpa [entryMass] using eq
    rw [casted, mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast
      (denominator_pos law.entries).ne') (by simp), mul_one]
    rfl
  · simp [f, mass, same]

end Vegas.RationalDistribution
