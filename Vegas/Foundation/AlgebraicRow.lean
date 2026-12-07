module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.AlgebraicCut
public import GameTheory.Math.Probability.Uniform
public import GameTheory.Math.Probability.Simplex
public import Mathlib.Data.FinEnum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Reading a finite algebraic row from a shared dyadic ticket -/

namespace Vegas.AlgebraicCut

variable {A : Type} [FinEnum A]

/-- The cumulative endpoints for each action in a finite menu. -/
structure Row (A : Type) where
  lower : A → Cut
  upper : A → Cut

/-- Assemble menu intervals from the ordered cumulative cuts emitted by synthesis.
An empty array gives the sole action the entire unit interval. -/
def Row.ofCumulative (cuts : Array Cut) : Row (Fin (cuts.size + 1)) where
  lower a := if a.val = 0 then .rational 0 else cuts[a.val - 1]?.getD (.rational 0)
  upper a := cuts[a.val]?.getD (.rational 1)

def Row.contains (row : Row A) (lo hi : ℚ) (a : A) : Bool :=
  !(row.lower a).below lo && ((row.upper a).below hi || (row.upper a).equal hi)

/-- The ticket specifies a uniform cell of width one over the denominator.
At fair-bit depth n the denominator is two to the power n. -/
def Row.readTicket (row : Row A) (denominator ticket : Nat) : Option A :=
  (FinEnum.toList A).find? (row.contains ((ticket : ℚ) / denominator)
    (((ticket : ℚ) + 1) / denominator))

structure Row.Represents (row : Row A) (l u : A → ℝ) : Prop where
  lower : ∀ a, (row.lower a).Represents (l a)
  upper : ∀ a, (row.upper a).Represents (u a)
  unit : ∀ a, 0 ≤ l a ∧ l a ≤ u a ∧ u a ≤ 1
  disjoint : ∀ a b, a ≠ b → u a ≤ l b ∨ u b ≤ l a

theorem Row.readTicket_iff {row : Row A} {l u : A → ℝ} (rep : row.Represents l u)
    {n : Nat} (pos : 0 < n) (k : Nat) (a : A) :
    row.readTicket n k = some a ↔ l a * n ≤ k ∧ (k : ℝ) + 1 ≤ u a * n := by
  let lo : ℚ := k / (n : ℚ)
  let hi : ℚ := (k + 1 : ℚ) / n
  have test (b : A) : row.contains lo hi b = true ↔ l b * n ≤ k ∧ (k : ℝ) + 1 ≤ u b * n := by
    have np : (0 : ℝ) < n := by exact_mod_cast pos
    simp only [Row.contains, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      ← Bool.not_eq_true, below_correct (rep.lower b), below_correct (rep.upper b),
      equal_correct (rep.upper b), not_lt, ← le_iff_lt_or_eq]
    change (l b ≤ ((k / (n : ℚ) : ℚ) : ℝ) ∧ (((k + 1 : ℚ) / n : ℚ) : ℝ) ≤ u b) ↔ _
    push_cast
    rw [le_div_iff₀ np, div_le_iff₀ np]
  constructor
  · intro done; exact (test a).mp (List.find?_some done)
  · intro contained
    have active := (test a).mpr contained
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨a, FinEnum.mem_toList a, active⟩)
    have both := (test b).mp (List.find?_some hb)
    have same : a = b := by
      by_contra ne
      have np : (0 : ℝ) ≤ n := by positivity
      rcases rep.disjoint a b ne with dis | dis <;>
        have h := mul_le_mul_of_nonneg_right dis np <;> linarith
    exact same ▸ hb

/-- Exact number of resolved tickets for an action, at every finite resolution. -/
theorem Row.ticketCount {row : Row A} {l u : A → ℝ} (rep : row.Represents l u)
    {n : Nat} (pos : 0 < n) (a : A) :
    ((Finset.range n).filter (fun k => row.readTicket n k = some a)).card =
      ⌊u a * n⌋₊ - ⌈l a * n⌉₊ := by
  have ub : 0 ≤ u a * n := mul_nonneg ((rep.unit a).1.trans (rep.unit a).2.1) (by positivity)
  have cap : ⌊u a * n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right (rep.unit a).2.2 (show (0 : ℝ) ≤ n by positivity)
  have cells : (Finset.range n).filter (fun k => row.readTicket n k = some a) =
      Finset.Ico ⌈l a * n⌉₊ ⌊u a * n⌋₊ := by
    ext k
    have upper : k < ⌊u a * n⌋₊ ↔ (k : ℝ) + 1 ≤ u a * n := by
      rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff ub, Nat.cast_add_one]
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ceil_le, upper,
      row.readTicket_iff rep pos]
    exact ⟨And.right, fun h => ⟨(upper.mpr h.2).trans_le cap, h⟩⟩
  rw [cells, Nat.card_Ico]

/-- Uniform ticket frequencies converge to the prescribed action probability.
The same statement applies along the dyadic subsequence used by fair bits. -/
theorem Row.ticketFrequency {row : Row A} {l u : A → ℝ} (rep : row.Represents l u) (a : A) :
    Filter.Tendsto (fun n : Nat =>
      (((Finset.range n).filter (fun k => row.readTicket n k = some a)).card : ℝ) / n)
      Filter.atTop (nhds (u a - l a)) := by
  have small := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2
  apply Filter.Tendsto.squeeze' (g := fun n : Nat => (u a - l a) - 2 / (n : ℝ))
    (h := fun _ => u a - l a) (by simpa only [sub_zero] using
      (tendsto_const_nhds (x := u a - l a)).sub small) tendsto_const_nhds
  all_goals
    filter_upwards [Filter.eventually_gt_atTop 0] with n pos
    rw [row.ticketCount rep pos]
    have np : (0 : ℝ) < n := by exact_mod_cast pos
    have low := Nat.le_ceil (l a * n)
    have high := Nat.floor_le (mul_nonneg ((rep.unit a).1.trans (rep.unit a).2.1) np.le)
    have slackL := Nat.ceil_lt_add_one (mul_nonneg (rep.unit a).1 np.le)
    have slackU := Nat.lt_floor_add_one (u a * n)
    by_cases order : ⌈l a * n⌉₊ ≤ ⌊u a * n⌋₊
    · rw [Nat.cast_sub order]
      first | rw [le_div_iff₀ np, sub_mul, div_mul_cancel₀ _ np.ne'] | rw [div_le_iff₀ np]
      linarith only [low, high, slackL, slackU]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge order), Nat.cast_zero, zero_div]
      first
      | exact sub_nonneg.mpr (rep.unit a).2.1
      | have near : (⌊u a * n⌋₊ : ℝ) ≤ ⌈l a * n⌉₊ := by exact_mod_cast Nat.le_of_not_ge order
        rw [sub_nonpos, le_div_iff₀ np]
        linarith only [near, slackL, slackU]

/-- A prefix of the random tape gives its big-endian dyadic ticket. -/
def Row.readBits (row : Row A) (bits : List Bool) : Option A :=
  row.readTicket (2 ^ bits.length) (BitVec.ofBoolListBE bits).toNat

/-- Either possible next bit preserves an answer already returned. -/
theorem Row.readTicket_refine {row : Row A} {l u : A → ℝ} (rep : row.Represents l u)
    {n k : ℕ} (pos : 0 < n) {a : A} (resolved : row.readTicket n k = some a) (bit : Fin 2) :
    row.readTicket (2 * n) (2 * k + bit.val) = some a := by
  have := (row.readTicket_iff rep pos k a).mp resolved
  apply (row.readTicket_iff rep (by omega) _ a).mpr
  have b : (bit.val : ℝ) ≤ 1 := by exact_mod_cast (show bit.val ≤ 1 by omega)
  push_cast
  constructor <;> nlinarith [bit.val.cast_nonneg (α := ℝ)]

open GameTheory.Math.Probability

/-- Run the reader on a uniformly random word of the given bit length. -/
noncomputable def Row.wordLaw (row : Row A) (depth : ℕ) : PMF (Option A) :=
  (uniformLaw (Fin (2 ^ depth))).map fun k => row.readTicket (2 ^ depth) k.val

/-- Every action has its prescribed limiting probability and the unresolved probability
tends to zero. The same word is shared by all the cumulative comparisons in a row. -/
theorem Row.wordLaw_correct {row : Row A} {l u : A → ℝ} (rep : row.Represents l u)
    (total : ∑ a, (u a - l a) = 1) :
    (∀ a, Filter.Tendsto (fun n => ((row.wordLaw n) (some a)).toReal) Filter.atTop
      (nhds (u a - l a))) ∧
    Filter.Tendsto (fun n => ((row.wordLaw n) none).toReal) Filter.atTop (nhds 0) := by
  have limit (a : A) := (row.ticketFrequency rep a).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have mass (n) (a : A) : ((row.wordLaw n) (some a)).toReal =
      (((Finset.range (2^n)).filter (fun k => row.readTicket (2^n) k = some a)).card : ℝ) /
        ((2^n : ℕ) : ℝ) := by
    rw [wordLaw, uniformOfFintype_map_apply, ENNReal.toReal_div, Fintype.card_fin,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    congr 2
    apply Finset.card_bij (fun k _ => k.val)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, (Finset.mem_filter.mp hk).2⟩
    · intro _ _ _ _ h; exact Fin.ext h
    · intro k hk
      obtain ⟨lt, h⟩ := Finset.mem_filter.mp hk
      exact ⟨⟨k, Finset.mem_range.mp lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have action (a : A) : Filter.Tendsto (fun n => ((row.wordLaw n) (some a)).toReal)
      Filter.atTop (nhds (u a - l a)) := by simpa only [mass, Function.comp_def] using limit a
  refine ⟨action, ?_⟩
  have sum := tendsto_finsetSum Finset.univ (fun a _ => action a)
  have pending (n) : ((row.wordLaw n) none).toReal =
      1 - ∑ a, ((row.wordLaw n) (some a)).toReal := by
    have norm := (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights (row.wordLaw n))).2
    rw [Fintype.sum_option] at norm
    linarith only [norm]
  simpa only [pending, total, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub sum

/-- Cumulative masses in menu order, including the endpoints at zero and one. -/
noncomputable def cumulative {n : ℕ} (law : PMF (Fin n)) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), (law a).toReal

/-- An ordered sequence of represented endpoints determines the limiting action
masses by successive differences, including zero masses at repeated endpoints. -/
theorem ofCumulative_wordLaw_of_monotone (cuts : Array Cut) (point : ℕ → ℝ)
    (monot : Monotone point) (zero : point 0 = 0) (one : point (cuts.size + 1) = 1)
    (coded : ∀ i : Fin cuts.size, cuts[i.val].Represents (point (i.val + 1))) :
    (∀ a : Fin (cuts.size + 1), Filter.Tendsto
      (fun n => (((Row.ofCumulative cuts).wordLaw n) (some a)).toReal) Filter.atTop
      (nhds (point (a.val + 1) - point a.val))) ∧
    Filter.Tendsto (fun n => (((Row.ofCumulative cuts).wordLaw n) none).toReal)
      Filter.atTop (nhds 0) := by
  apply (Row.ofCumulative cuts).wordLaw_correct
  · constructor
    · intro a
      by_cases h : a.val = 0
      · have eq : a = 0 := Fin.ext h
        subst a
        simp [Row.ofCumulative, zero, Cut.Represents]
      · have k : a.val - 1 < cuts.size := by have := a.isLt; omega
        have ne : a ≠ 0 := fun eq => h (congrArg Fin.val eq)
        simpa [Row.ofCumulative, ne, k, Nat.sub_add_cancel (show 1 ≤ a.val by omega)] using
          coded ⟨a.val - 1, k⟩
    · intro a
      by_cases h : a.val < cuts.size
      · simpa [Row.ofCumulative, h] using coded ⟨a.val, h⟩
      · have last : a.val + 1 = cuts.size + 1 := by have := a.isLt; omega
        simp [Row.ofCumulative, h, last, one, Cut.Represents]
    · intro a
      exact ⟨zero ▸ monot (Nat.zero_le _), monot (Nat.le_succ _), one ▸ monot a.isLt⟩
    · intro a b ne
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact .inl (monot lt)
      · exact .inr (monot lt)
  · have total : ∑ a : Fin (cuts.size + 1), (point (a.val + 1) - point a.val) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => point (k + 1) - point k),
        Finset.sum_range_sub, zero, one, sub_zero]
    convert total using 2
    ext a
    simp

/-- Reading the emitted cumulative coordinates realizes the entire specified PMF.
A repeated cut gives a zero-mass action. -/
theorem ofCumulative_wordLaw (cuts : Array Cut) (law : PMF (Fin (cuts.size + 1)))
    (coded : ∀ i : Fin cuts.size, cuts[i.val].Represents (cumulative law (i.val + 1))) :
    (∀ a, Filter.Tendsto (fun n => (((Row.ofCumulative cuts).wordLaw n) (some a)).toReal)
      Filter.atTop (nhds (law a).toReal)) ∧
    Filter.Tendsto (fun n => (((Row.ofCumulative cuts).wordLaw n) none).toReal)
      Filter.atTop (nhds 0) := by
  have monot : Monotone (cumulative law) := by
    intro j k le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp ha).2).trans_le le⟩
    · exact fun _ _ _ => ENNReal.toReal_nonneg
  have zero : cumulative law 0 = 0 := by simp [cumulative]
  have norm := (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights law)).2
  have one : cumulative law (cuts.size + 1) = 1 := by
    unfold cumulative
    rw [Finset.filter_true_of_mem (fun a _ => a.isLt)]
    exact norm
  have increment (a : Fin (cuts.size + 1)) : cumulative law (a.val + 1) - cumulative law a.val =
      (law a).toReal := by
    have split : Finset.univ.filter (fun b : Fin (cuts.size + 1) => b.val < a.val + 1) =
        insert a (Finset.univ.filter (fun b : Fin (cuts.size + 1) => b.val < a.val)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    unfold cumulative
    rw [split, Finset.sum_insert (by simp)]
    ring
  have result := ofCumulative_wordLaw_of_monotone cuts (cumulative law) monot zero one coded
  exact ⟨fun a => (increment a) ▸ result.1 a, result.2⟩

end Vegas.AlgebraicCut
