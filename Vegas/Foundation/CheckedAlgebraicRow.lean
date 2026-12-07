module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.AlgebraicIsolation
public import Vegas.Foundation.AlgebraicRow

@[expose] public section

/-! # Validating cumulative probability rows before executing a finite client -/

namespace Vegas.AlgebraicCut

/-- Search for a rational separator by bisecting the supplied bounds. -/
def Cut.separated (a b : Cut) (lo hi : ℚ) : Nat → Bool
  | 0 => false
  | n + 1 =>
    let m := (lo + hi) / 2
    if a.below m then b.below m && a.separated b m hi n
    else if b.below m || b.equal m then true else a.separated b lo m n

private theorem separated_le {a b : Cut} {x y : ℝ} (ha : a.Represents x) (hb : b.Represents y)
    (lo hi : ℚ) (n : Nat) (h : a.separated b lo hi n = true) : x ≤ y := by
  induction n generalizing lo hi with
  | zero => contradiction
  | succ n ih =>
    simp only [Cut.separated] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ih _ _ h.2
    split at h
    · rename_i left right
      have low := le_of_not_gt (mt (below_correct ha _).mpr left)
      rcases Bool.or_eq_true_iff.mp right with less | equal
      · exact low.trans ((below_correct hb _).mp less).le
      · exact low.trans_eq ((equal_correct hb _).mp equal)
    · exact ih _ _ h

/-- Compare rational endpoints directly. For algebraic endpoints, also recognize
a common isolating polynomial and overlapping intervals containing the same root. -/
def Cut.checkLE (a b : Cut) (depth : Nat) : Bool :=
  match a, b with
  | .rational q, _ => b.below q || b.equal q
  | _, .rational q => !a.below q
  | .root f left right, .root g lo hi =>
    !a.below lo || b.below right || b.equal right || (f == g && !a.below hi) ||
      a.separated b (max left lo) (min right hi) depth

theorem Cut.le_of_checkLE {a b : Cut} {x y : ℝ} (ha : a.Represents x) (hb : b.Represents y)
    {depth : Nat} (h : a.checkLE b depth = true) : x ≤ y := by
  cases a with
  | rational q =>
    subst x
    rcases Bool.or_eq_true_iff.mp h with lt | eq
    · exact ((below_correct hb _).mp lt).le
    · exact ((equal_correct hb _).mp eq).le
  | root f l u =>
    cases b with
    | rational q =>
      subst y
      have no : ¬(Cut.root f l u).below q = true := by simpa [Cut.checkLE] using h
      exact le_of_not_gt (mt (below_correct ha _).mpr no)
    | root g lo hi =>
      simp only [Cut.checkLE, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at h
      rcases h with (((left | right) | edge) | ⟨rfl, cap⟩) | sep
      · exact (le_of_not_gt (mt (below_correct ha _).mpr (by simp [left]))).trans hb.1.le
      · exact ha.2.1.le.trans ((below_correct hb _).mp right).le
      · exact ha.2.1.le.trans_eq ((equal_correct hb _).mp edge)
      · rcases le_total x lo with low | low
        · exact low.trans hb.1.le
        · exact (hb.2.2.2.2 x ⟨low, le_of_not_gt (mt (below_correct ha _).mpr
            (by simp [cap]))⟩ ha.2.2.1).le
      · exact separated_le ha hb _ _ _ sep

/-- Add the implicit zero and one cumulative endpoints, extending by one past the menu. -/
def endpoint (cuts : Array Cut) : Nat → Cut
  | 0 => .rational 0
  | k + 1 => cuts[k]?.getD (.rational 1)

/-- Check every interior cut and each adjacent inequality, including the unit bounds. -/
def checkRow (cuts : Array Cut) (depth : Nat) : Bool :=
  cuts.all (fun c => c.isIsolated depth) && (List.range (cuts.size + 1)).all
    (fun k => (endpoint cuts k).checkLE (endpoint cuts (k + 1)) depth)

/-- Successful validation identifies the unique cut values and the law implemented
by the reader. The probability of needing more random bits tends to zero. -/
theorem checkRow_wordLaw {cuts : Array Cut} {depth : Nat} (valid : checkRow cuts depth = true) :
    ∃ point : ℕ → ℝ, Monotone point ∧ point 0 = 0 ∧ point (cuts.size + 1) = 1 ∧
      (∀ k, (endpoint cuts k).Represents (point k)) ∧
      (∀ a : Fin (cuts.size + 1), Filter.Tendsto
        (fun n => (((Row.ofCumulative cuts).wordLaw n) (some a)).toReal) Filter.atTop
        (nhds (point (a.val + 1) - point a.val))) ∧
      Filter.Tendsto (fun n => (((Row.ofCumulative cuts).wordLaw n) none).toReal)
        Filter.atTop (nhds 0) := by
  simp only [checkRow, Bool.and_eq_true, Array.all_eq_true, List.all_eq_true,
    List.mem_range] at valid
  have existsPoint (k : ℕ) : ∃ p, (endpoint cuts k).Represents p := by
    cases k with
    | zero => exact ⟨0, by simp [endpoint, Cut.Represents]⟩
    | succ k =>
      by_cases hk : k < cuts.size
      · simpa [endpoint, hk] using
          (Cut.existsUnique_of_isIsolated (valid.1 k hk)).exists
      · exact ⟨1, by simp [endpoint, hk, Cut.Represents]⟩
  choose point represented using existsPoint
  have last (k : ℕ) (hk : cuts.size ≤ k) : point (k + 1) = 1 := by
    simpa [endpoint, Nat.not_lt.mpr hk, Cut.Represents] using represented (k + 1)
  have monot : Monotone point := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases h : k < cuts.size + 1
    · exact Cut.le_of_checkLE (represented k) (represented (k + 1)) (valid.2 k h)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [last j (by omega), last (j + 1) (by omega)]
  have zero : point 0 = 0 := by simpa [endpoint, Cut.Represents] using represented 0
  have one := last cuts.size le_rfl
  refine ⟨point, monot, zero, one, represented,
    ofCumulative_wordLaw_of_monotone cuts point monot zero one ?_⟩
  intro i
  simpa [endpoint] using represented (i.val + 1)

end Vegas.AlgebraicCut
