module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Weights

@[expose] public section

/-! # Beliefs with a late turn

Along delayed tables whose delayed share vanishes, the limit beliefs at a node
before a failure are those of the smaller game at its timely node. After a
silence that the smaller game expects, the beliefs are also unchanged, because
lost actions become negligible next to silence.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

/-! ## Weights after a silence -/

/-- A silent node other than the first one lies below a silent node. -/
theorem silent_parent {node : G.Node} (silent : L.place node = .silent) (other : node ≠ L.silence) :
    node ≠ G.root ∧ G.parent node ≠ L.wait ∧ L.place (G.parent node) = .silent := by
  have entered : node ≠ G.root := fun same => by simp [same, L.place_root] at silent
  have after : G.parent node ≠ L.wait := fun same => by
    rcases L.place_after entered same other with late | lost <;> simp_all
  exact ⟨entered, after, by rw [← L.place_child entered after, silent]⟩

theorem silent_mover {node : G.Node} (entered : node ≠ G.root)
    (silent : L.place (G.parent node) = .silent) : G.mover (G.parent node) ≠ L.owner :=
  L.owner_out (.inl silent) (running_iff.mpr ⟨node, entered, rfl⟩)

/-- The owner's weights do not change after its silence. -/
theorem weight_after_silence (table : G.Table) (node : G.Node) :
    L.place node = .silent → G.weight table L.owner node = G.weight table L.owner L.silence := by
  refine parent_induction G (motive := fun node => L.place node = .silent →
    G.weight table L.owner node = G.weight table L.owner L.silence) (fun silent => ?_)
    (fun node entered ih silent => ?_) node
  · simp [L.place_root] at silent
  · by_cases first : node = L.silence
    · rw [first]
    · obtain ⟨-, -, before⟩ := silent_parent silent first
      rw [weight_other table entered (silent_mover entered before), ih before]

variable {early late : G.Table} {rate : ℝ}

/-- The others' weights do not change if they play the same after silence. -/
theorem weight_silent (delays : L.Delays early late rate)
    (same : ∀ node, L.place node = .silent → late node = early node) {who : G.Player}
    (other : who ≠ L.owner) (node : G.Node) :
    L.place node = .silent → Proportional (G.weight late who node) (G.weight early who node) := by
  refine parent_induction G (motive := fun node => L.place node = .silent →
    Proportional (G.weight late who node) (G.weight early who node)) (fun silent => ?_)
    (fun node entered ih silent => ?_) node
  · simp [L.place_root] at silent
  · by_cases first : node = L.silence
    · subst first
      have apart : G.mover (G.parent L.silence) ≠ who := by
        rw [L.parent_silence, L.mover_wait]
        exact other.symm
      rw [weight_other late entered apart, weight_other early entered apart, L.parent_silence]
      have before := weight_base delays who L.wait not_failed_wait fun _ => other
      rwa [base_wait] at before
    · obtain ⟨-, -, inside⟩ := silent_parent silent first
      obtain ⟨factor, positive, scaled⟩ := ih inside
      refine ⟨factor, positive, fun record => ?_⟩
      by_cases own : G.mover (G.parent node) = who
      · subst own
        rw [weight_own late entered, weight_own early entered, Finset.mul_sum, same _ inside]
        exact Finset.sum_congr rfl fun prior _ => by rw [scaled, mul_assoc]
      · rw [weight_other late entered own, weight_other early entered own, scaled]

/-- The probability that silence leads to a record. -/
private theorem silence_apply (prior record : G.Record) :
    (G.move L.wait prior L.pass (L.silence, record)).toReal =
      if L.quiet prior = record then 1 else 0 := by
  rw [L.move_silent, PMF.pure_apply]
  by_cases same : L.quiet prior = record
  · simp [same]
  · simp [same, Ne.symm same]

/-- In the smaller game the owner is silent when it passes. -/
theorem weight_silence_early (delays : L.Delays early late rate) (record : G.Record) :
    G.weight early L.owner L.silence record = ∑ prior, if L.quiet prior = record then
      G.weight early L.owner L.turn prior * (early L.turn prior L.pass).toReal else 0 := by
  have step := weight_own early L.silence_ne_root record
  rw [L.parent_silence, L.mover_wait] at step
  refine step.trans (Finset.sum_congr rfl fun prior _ => ?_)
  change G.weight early L.owner L.wait prior * _ = _
  rw [weight_passed delays.legal, delays.silent, expect_pure, silence_apply]
  split_ifs <;> simp

/-- Lost actions add at most the delayed share to the weight of silence. -/
theorem weight_silence_late (delays : L.Delays early late rate) (record : G.Record) :
    ∃ extra, 0 ≤ extra ∧ extra ≤ rate * G.mass early L.owner L.turn ∧
      G.weight late L.owner L.silence record =
        G.weight early L.owner L.silence record + extra := by
  classical
  have turnSame (prior : G.Record) : G.weight late L.owner L.turn prior =
      G.weight early L.owner L.turn prior := weight_turn_eq delays L.owner prior
  let lost (prior : G.Record) : ℝ := ∑ action, if action = L.pass then 0 else
    (early L.turn prior action).toReal * (G.move L.wait prior action (L.silence, record)).toReal
  have lostNonneg (prior : G.Record) : 0 ≤ lost prior := Finset.sum_nonneg fun action _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have lostLe (prior : G.Record) : lost prior ≤ 1 := by
    calc lost prior ≤ ∑ action, (early L.turn prior action).toReal * 1 := by
          refine Finset.sum_le_sum fun action _ => ?_
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg zero_le_one
          · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal zero_le_one
              ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)) ENNReal.toReal_nonneg
      _ = 1 := by rw [← expect_eq_sum, expect_constant]
  refine ⟨rate * ∑ prior, G.weight early L.owner L.turn prior * lost prior,
    mul_nonneg delays.positive.le (Finset.sum_nonneg fun prior _ =>
      mul_nonneg (weight_nonneg _ _ _ _) (lostNonneg prior)),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun prior _ =>
      mul_le_of_le_one_right (weight_nonneg _ _ _ _) (lostLe prior)) delays.positive.le, ?_⟩
  have step := weight_own late L.silence_ne_root record
  rw [L.parent_silence, L.mover_wait] at step
  change G.weight late L.owner L.silence record = _ at step
  rw [step, weight_silence_early delays, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun prior _ => ?_
  change G.weight late L.owner L.wait prior * _ = _
  rw [weight_passed delays.legal_late, turnSame, mul_assoc, expect_eq_sum, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ L.pass), ← mul_assoc, delays.wait_pass,
    silence_apply]
  have rest : ∑ action ∈ Finset.univ.erase L.pass, (late L.turn prior L.pass).toReal *
      ((late L.wait prior action).toReal *
        (G.move L.wait prior action (L.silence, record)).toReal) = rate * lost prior := by
    simp only [lost]
    rw [← Finset.add_sum_erase Finset.univ (fun action => if action = L.pass then (0 : ℝ) else _)
      (Finset.mem_univ L.pass), ite_eq_left rfl, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun action member => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase member), ← mul_assoc,
      delays.wait_act prior action (Finset.ne_of_mem_erase member), mul_assoc]
  rw [rest]
  split_ifs <;> ring

end LateTurn

end RecordGame

end Vegas
