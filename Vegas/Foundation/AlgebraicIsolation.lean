module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.AlgebraicCut

@[expose] public section

/-! # Checking isolating intervals for algebraic cuts with rational arithmetic -/

namespace Vegas.AlgebraicCut

namespace Isolation

structure Enclosure where
  center : ℚ
  radius : ℚ

def Enclosure.Covers (b : Enclosure) (x : ℝ) : Prop := |x - b.center| ≤ b.radius

def constant (q : ℚ) : Enclosure := ⟨q, 0⟩

def Enclosure.add (b d : Enclosure) : Enclosure :=
  ⟨b.center + d.center, b.radius + d.radius⟩

def Enclosure.mul (b d : Enclosure) : Enclosure :=
  ⟨b.center * d.center, |b.center| * d.radius + |d.center| * b.radius + b.radius * d.radius⟩

private theorem constant_covers (q : ℚ) : (constant q).Covers q := by
  simp [Enclosure.Covers, constant]

private theorem add_covers {b d : Enclosure} {x y : ℝ} (hx : b.Covers x) (hy : d.Covers y) :
    (b.add d).Covers (x + y) := by
  unfold Enclosure.Covers at *
  simp only [Enclosure.add, Rat.cast_add]
  rw [show x + y - (b.center + d.center) = (x - b.center) + (y - d.center) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

private theorem mul_covers {b d : Enclosure} {x y : ℝ} (hx : b.Covers x) (hy : d.Covers y) :
    (b.mul d).Covers (x * y) := by
  unfold Enclosure.Covers at *
  simp only [Enclosure.mul, Rat.cast_mul, Rat.cast_add, Rat.cast_abs]
  rw [show x * y - b.center * d.center =
    b.center * (y - d.center) + d.center * (x - b.center) + (x - b.center) * (y - d.center) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add ((abs_add_le ..).trans _) _
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

def Enclosure.excludesZero (b : Enclosure) : Bool := decide (b.radius < |b.center|)

private theorem covered_ne_zero {b : Enclosure} {x : ℝ} (hx : b.Covers x)
    (hne : b.excludesZero = true) : x ≠ 0 := by
  rintro rfl
  have strict : b.radius < |b.center| := of_decide_eq_true hne
  have bound : |(b.center : ℝ)| ≤ (b.radius : ℝ) := by simpa [Enclosure.Covers] using hx
  exact (not_lt_of_ge (by exact_mod_cast bound)) strict

/-- Simultaneous Horner enclosures for the value and the divided difference at
any two points of the input interval, including coinciding points. -/
def bounds (b : Enclosure) : List ℚ → Enclosure × Enclosure
  | [] => (constant 0, constant 0)
  | a :: rest =>
    let (value, slope) := bounds b rest
    ((constant a).add (b.mul value), value.add (b.mul slope))

private theorem bounds_sound {b : Enclosure} {x y : ℝ} (hx : b.Covers x) (hy : b.Covers y)
    (coeff : List ℚ) :
    (bounds b coeff).1.Covers (eval (↑) x coeff) ∧ ∃ s : ℝ, (bounds b coeff).2.Covers s ∧
      eval (↑) x coeff - eval (↑) y coeff = (x - y) * s := by
  induction coeff with
  | nil => exact ⟨by simpa [bounds, eval] using constant_covers 0,
      0, by simpa [bounds] using constant_covers 0, by simp [eval]⟩
  | cons a rest ih =>
    obtain ⟨hv, s, hs, diff⟩ := ih
    refine ⟨add_covers (constant_covers a) (mul_covers hx hv), _,
      add_covers hv (mul_covers hy hs), ?_⟩
    simp only [eval]
    linear_combination y * diff

def interval (lo hi : ℚ) : Enclosure := ⟨(hi + lo) / 2, (hi - lo) / 2⟩

private theorem interval_covers {lo hi : ℚ} {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) hi) :
    (interval lo hi).Covers x := by
  obtain ⟨left, right⟩ := hx
  simp only [interval, Enclosure.Covers, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_ofNat, abs_le]
  constructor <;> linarith

/-- An upper bound for the number of distinct roots, with an inconclusive case. -/
inductive RootBound where
  | empty | single | unknown
  deriving DecidableEq

def rootBound (coeff : List ℚ) (depth : Nat) (lo hi : ℚ) : RootBound :=
  let (value, slope) := bounds (interval lo hi) coeff
  if value.excludesZero then .empty
  else if slope.excludesZero && decide (eval id lo coeff * eval id hi coeff ≤ 0) then .single
  else
    match depth with
    | 0 => .unknown
    | n + 1 =>
      let mid := (lo + hi) / 2
      match rootBound coeff n lo mid, rootBound coeff n mid hi with
      | .empty, right => right
      | left, .empty => left
      | .single, .single => if eval id mid coeff = 0 then .single else .unknown
      | _, _ => .unknown

def RootBound.Sound (bound : RootBound) (roots : Set ℝ) : Prop :=
  match bound with
  | .empty => ∀ x ∈ roots, False
  | .single => roots.Subsingleton
  | .unknown => True

def rootsOn (coeff : List ℚ) (lo hi : ℚ) : Set ℝ :=
  {x | x ∈ Set.Icc (lo : ℝ) hi ∧ eval (↑) x coeff = 0}

private theorem combine_bounds {l r : RootBound} {L R : Set ℝ} {m : ℝ}
    (hl : l.Sound L) (hr : r.Sound R) (splitRoot : Prop) [Decidable splitRoot]
    (hit : splitRoot → m ∈ L ∩ R) :
    (match l, r with
     | .empty, b => b
     | b, .empty => b
     | .single, .single => if splitRoot then .single else .unknown
     | _, _ => .unknown).Sound (L ∪ R) := by
  cases l <;> cases r <;> simp only [RootBound.Sound] at *
  all_goals try (have eq : L = ∅ := Set.eq_empty_iff_forall_notMem.mpr hl; simpa [eq] using hr)
  all_goals try (have eq : R = ∅ := Set.eq_empty_iff_forall_notMem.mpr hr; simpa [eq] using hl)
  by_cases hs : splitRoot
  · simp only [ite_eq_left hs]
    obtain ⟨hL, hR⟩ := hit hs
    have eq (x) (h : x ∈ L ∪ R) : x = m := h.elim (fun hx => hl hx hL) (fun hx => hr hx hR)
    exact fun x hx y hy => (eq x hx).trans (eq y hy).symm
  · simp [hs]

private theorem rootBound_sound (coeff : List ℚ) (depth : Nat) (lo hi : ℚ) (le : lo ≤ hi) :
    (rootBound coeff depth lo hi).Sound (rootsOn coeff lo hi) := by
  induction depth generalizing lo hi
  all_goals
    rw [rootBound]
    dsimp only
    split
    · rename_i nz
      rintro x ⟨hx, zero⟩
      exact covered_ne_zero (bounds_sound (interval_covers hx) (interval_covers hx) coeff).1 nz zero
    split
    · rename_i nz
      rintro x ⟨hx, zx⟩ y ⟨hy, zy⟩
      obtain ⟨_, s, hs, diff⟩ := bounds_sound (interval_covers hx) (interval_covers hy) coeff
      rw [zx, zy, sub_self] at diff
      have slope := (Bool.and_eq_true_iff.mp nz).1
      exact sub_eq_zero.mp ((mul_eq_zero.mp diff.symm).resolve_right (covered_ne_zero hs slope))
  case zero.isFalse.isFalse => trivial
  case succ.isFalse.isFalse =>
    rename_i n ih _ _
    let m := (lo + hi) / 2
    have lm : lo ≤ m := by dsimp [m]; linarith
    have mh : m ≤ hi := by dsimp [m]; linarith
    have union : rootsOn coeff lo hi = rootsOn coeff lo m ∪ rootsOn coeff m hi := by
      ext x
      change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
      simp only [Set.mem_Icc]
      constructor
      · rintro ⟨⟨left, right⟩, zero⟩
        rcases le_total x (m : ℝ) with h | h
        · exact .inl ⟨⟨left, h⟩, zero⟩
        · exact .inr ⟨⟨h, right⟩, zero⟩
      · rintro (⟨⟨left, right⟩, zero⟩ | ⟨⟨left, right⟩, zero⟩)
        · exact ⟨⟨left, right.trans (by exact_mod_cast mh)⟩, zero⟩
        · exact ⟨⟨(show (lo : ℝ) ≤ m by exact_mod_cast lm).trans left, right⟩, zero⟩
    rw [union]
    apply combine_bounds (m := (m : ℝ)) (ih lo m lm) (ih m hi mh) (eval id m coeff = 0)
    intro hit
    have zero : eval (↑) (m : ℝ) coeff = 0 := by
      rw [← cast_eval, hit, Rat.cast_zero]
    exact ⟨⟨⟨by exact_mod_cast lm, le_rfl⟩, zero⟩, ⟨⟨le_rfl, by exact_mod_cast mh⟩, zero⟩⟩

end Isolation

open Isolation

/-- Success certifies the entire supplied interval. Depth bounds the number of
successive bisections used to establish uniqueness. -/
def Cut.isIsolated (cut : Cut) (depth : Nat) : Bool :=
  match cut with
  | .rational _ => true
  | .root coeff lo hi =>
    decide (lo < hi ∧ eval id lo coeff * eval id hi coeff < 0) &&
      rootBound coeff depth lo hi == .single

theorem Cut.existsUnique_of_isIsolated {cut : Cut} {depth : Nat} (h : cut.isIsolated depth = true) :
    ∃! p : ℝ, cut.Represents p := by
  cases cut with
  | rational q => exact ⟨q, rfl, fun _ eq => eq⟩
  | root coeff lo hi =>
    simp only [Cut.isIsolated, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨lt, opp⟩, count⟩ := h
    have unique := rootBound_sound coeff depth lo hi lt.le
    rw [count] at unique
    let f := fun x : ℝ => eval (↑) x coeff
    have signs : f lo * f hi < 0 := by
      dsimp [f]; rw [← cast_eval, ← cast_eval]; exact_mod_cast opp
    have le : (lo : ℝ) ≤ hi := by exact_mod_cast lt.le
    have existsRoot : ∃ x ∈ Set.Icc (lo : ℝ) hi, f x = 0 := by
      rcases mul_neg_iff.mp signs with ⟨pos, neg⟩ | ⟨neg, pos⟩
      · exact intermediate_value_Icc' le (continuous_eval coeff).continuousOn ⟨neg.le, pos.le⟩
      · exact intermediate_value_Icc le (continuous_eval coeff).continuousOn ⟨neg.le, pos.le⟩
    obtain ⟨p, hp, zero⟩ := existsRoot
    have nz : f lo * f hi ≠ 0 := ne_of_lt signs
    have left : (lo : ℝ) < p := hp.1.lt_of_ne (fun eq => nz (by rw [eq, zero, zero_mul]))
    have right : p < (hi : ℝ) := hp.2.lt_of_ne (fun eq => nz (by rw [← eq, zero, mul_zero]))
    refine ⟨p, ⟨left, right, zero, signs, fun x hx hz => ?_⟩, ?_⟩
    · exact unique ⟨hx, hz⟩ ⟨hp, zero⟩
    · rintro x ⟨a, b, z, _⟩
      exact unique ⟨⟨a.le, b.le⟩, z⟩ ⟨hp, zero⟩

/-- The ordered-field conditions that pin a candidate coordinate to an emitted cut. -/
def Cut.Matches (cut : Cut) (p : ℝ) : Prop :=
  match cut with
  | .rational q => p = (q : ℝ)
  | .root coeff lo hi => (lo : ℝ) < p ∧ p < (hi : ℝ) ∧ eval (↑) p coeff = 0

theorem Cut.represents_iff_matches {cut : Cut} {depth : Nat} (checked : cut.isIsolated depth = true)
    (p : ℝ) : cut.Represents p ↔ cut.Matches p := by
  obtain ⟨v, valid, _⟩ := Cut.existsUnique_of_isIsolated checked
  cases cut with
  | rational => rfl
  | root coeff lo hi =>
    constructor
    · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
    · rintro ⟨lower, upper, zero⟩
      exact valid.2.2.2.2 p ⟨lower.le, upper.le⟩ zero ▸ valid

end Vegas.AlgebraicCut
