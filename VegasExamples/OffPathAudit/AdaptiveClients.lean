module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.PayoffTable
public import Vegas.Foundation.BinarySampling

@[expose] public section

/-! # Adaptive exact sampling at announced ledger decisions -/

namespace Vegas.Examples.OffPathAudit

open Interaction Ledger GameTheory.Math.Probability Player Filter
open scoped Topology

/-- Rational arithmetic decides the cut of the positive root of twice x squared equals one. -/
def belowRoot (q : ℚ) : Bool := decide (2 * q ^ 2 < 1)

/-- The binary reader with this executable cut realizes the irrational send probability.
Its unresolved mass after n bits is exactly two to the power minus n. -/
theorem sample_root (x : Set.Icc (0 : ℝ) 1) (square : 2 * x.val ^ 2 = 1) :
    Tendsto (fun n => ((BinarySampling.prefixLaw belowRoot 0 1 n) (some true)).toReal)
        atTop (𝓝 x.val) ∧
      (∀ n, ((BinarySampling.prefixLaw belowRoot 0 1 n) none).toReal = (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n => ((BinarySampling.prefixLaw belowRoot 0 1 n) none).toReal)
        atTop (𝓝 0) := by
  have correct (q : ℚ) (hq : q ∈ Set.Icc 0 1) : belowRoot q = true ↔ (q : ℝ) < x.val := by
    rw [belowRoot, decide_eq_true_eq]
    have cast : 2 * q ^ 2 < 1 ↔ (2 : ℝ) * (q : ℝ) ^ 2 < 1 := by norm_cast
    rw [cast]
    have nn : (0 : ℝ) ≤ q := by exact_mod_cast hq.1
    constructor
    · intro lt
      by_contra! le
      nlinarith [sq_le_sq' (by linarith [x.2.1] : - (q : ℝ) ≤ x.val) le]
    · intro lt
      nlinarith [mul_pos (sub_pos.mpr lt) (by linarith : 0 < x.val + (q : ℝ))]
  have sampled := BinarySampling.read_probability belowRoot x.property correct
  exact ⟨sampled.1, BinarySampling.pending_mass _ _ _, sampled.2⟩

/-- The executable cut samples the forced first send bit of every completion of
the ledger with four tickets, with the same result for the second player. -/
theorem sample_compiled_rate (compiled : ClientCompilation auditedSpec assessment) :
    Tendsto (fun n => ((BinarySampling.prefixLaw belowRoot 0 1 n) (some true)).toReal)
      atTop (𝓝 (probability compiled.clients first).val) ∧
    (probability compiled.clients first).val = (probability compiled.clients second).val ∧
    Tendsto (fun n => ((BinarySampling.prefixLaw belowRoot 0 1 n) none).toReal)
      atTop (𝓝 0) := by
  have rates := compiled_send_rates compiled
  have sample := sample_root _ rates.2.1
  exact ⟨sample.1, rates.1, sample.2.2⟩

namespace PayoffTable

/-- The first player may take a fixed disqualification utility or bet on the second player's
bit. The second player earns one when the two bits differ. -/
def matching (threshold : Set.Icc (0 : ℝ) 1) : PayoffTable := fun bits i =>
  match i with
  | first => if bits first then (if bits second then 1 else 0) else threshold
  | second => if bits first = bits second then 0 else 1
  | _ => 0

private def mean (t x y : ℝ) : Player → ℝ
  | first => x * y + (1 - x) * t
  | second => x * (1 - y) + (1 - x) * y
  | _ => 0

private theorem matching_mean (t : Set.Icc (0 : ℝ) 1) (p : Player → Set.Icc (0 : ℝ) 1)
    (i : Player) :
    expect (choices p) (fun b => (matching t b i).val) =
      mean t.val (p first).val (p second).val i := by
  unfold choices
  rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite ..)]
  simp_rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite ..), expect_map, lottery_mean]
  cases i <;> norm_num [bits, mean, matching]
  ring_nf
  simp

/-- Varying only evidence collection can force any interior real send probability
at one fixed activation of every sequential equilibrium completion. -/
theorem compiled_probability (t : Set.Icc (0 : ℝ) 1) (positive : 0 < t.val) (small : t.val < 1)
    (compiled : ClientCompilation (spec (matching t)) assessment) :
    (probability compiled.clients second).val = t.val := by
  let p := compiled.clients
  let x := (probability p first).val
  let y := (probability p second).val
  have hx : x ∈ Set.Icc 0 1 := (probability p first).property
  have hy : y ∈ Set.Icc 0 1 := (probability p second).property
  have best (i : Player) (b : Bool) :=
    pure_comparisons (matching t) compiled i b
  simp only [matching_mean] at best
  have tests (i : Player) (b : Bool) :
      mean t.val (if first = i then (if b then 1 else 0) else x)
        (if second = i then (if b then 1 else 0) else y) i ≤ mean t.val x y i := by
    have rates := probability_update p i b
    simpa only [p, x, y, congrFun rates first, congrFun rates second, Function.update_apply] using
      best i b
  change y = t.val
  rcases lt_trichotomy y t.val with lt | eq | gt
  · have silent := tests first false
    norm_num [mean] at silent
    have zero : x = 0 := by
      by_contra ne
      nlinarith [mul_pos (lt_of_le_of_ne hx.1 (Ne.symm ne)) (sub_pos.mpr lt)]
    have send := tests second true
    norm_num [mean, zero] at send
    linarith
  · exact eq
  · have send := tests first true
    norm_num [mean] at send
    have one : x = 1 := by
      by_contra ne
      nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.2 ne)) (sub_pos.mpr gt)]
    have silent := tests second false
    norm_num [mean, one] at silent
    linarith

/-- Every countable language of ordinary ledger clients misses a funded audit,
even with this fixed deterministic source and with arbitrary adaptive local randomness.
The interpreter may denote arbitrary laws but is fixed at the common ledger input. -/
theorem exists_audit_outside_client_code {Code : Type*} [Countable Code]
    (interpret : Code → Player → app.Policy) :
    ∃ t : Set.Icc (0 : ℝ) 1, Nonempty (ClientCompilation (spec (matching t)) assessment) ∧
      ∀ (compiled : ClientCompilation (spec (matching t)) assessment) (c : Code),
        (probability (interpret c) second).val ≠ (probability compiled.clients second).val := by
  let rate := fun c => (probability (interpret c) second).val
  have missing : ¬ Set.Ioo (0 : ℝ) 1 ⊆ Set.range rate := fun covers =>
    (by norm_num : ¬ (1 : ℝ) ≤ 0)
      (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range rate).mono covers))
  obtain ⟨r, ⟨pos, small⟩, outside⟩ := Set.not_subset.mp missing
  let t : Set.Icc (0 : ℝ) 1 := ⟨r, pos.le, small.le⟩
  refine ⟨t, abstract_raw_sequentialEquilibrium_preserved _ _ source_equilibrium, ?_⟩
  intro compiled c eq
  exact outside ⟨c, eq.trans (compiled_probability t pos small compiled)⟩

end PayoffTable
end Vegas.Examples.OffPathAudit
