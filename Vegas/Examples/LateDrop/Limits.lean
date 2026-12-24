module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateDrop.Beliefs

@[expose] public section

/-! # Consistent assessments built from error rates

`exists_limit` turns a table of moves and a table of error orders into a
consistent assessment, and keeps the approximating assessments with their exact
error rates. The remaining lemmas say which states the smaller game reaches.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace LateDrop

variable {G : LateDrop} {late : Bool}

/-! ## Consistent assessments with chosen error rates -/

instance (who : Role) (info : State) : Finite ((G.model late).Choice who info) :=
  Finite.of_surjective _ (choose_surjective (G := G) (late := late) who info)

/-- Play `moves`, with an error of probability `rate ^ (order + 1)`. -/
def tremble (moves : State → Bool) (order : State → ℕ) (rate : ℝ) (nonneg : 0 ≤ rate)
    (small : rate ≤ 1) (info : State) : PMF Bool :=
  mix (rate ^ (order info + 1)) (pow_nonneg nonneg _) (pow_le_one₀ nonneg small)
    (PMF.pure !moves info) (PMF.pure (moves info))

theorem tremble_apply (moves : State → Bool) (order : State → ℕ) (rate : ℝ) (nonneg : 0 ≤ rate)
    (small : rate ≤ 1) (info : State) (move : Bool) :
    (tremble moves order rate nonneg small info move).toReal =
      if moves info = move then 1 - rate ^ (order info + 1) else rate ^ (order info + 1) := by
  rw [tremble, mix_apply_toReal]
  cases moves info <;> cases move <;> simp

/-- Bayes' rule along vanishing errors yields a consistent assessment. The
approximating assessments keep their explicit error rates. -/
theorem exists_limit (G : LateDrop) (late : Bool) (moves : State → Bool) (order : State → ℕ) :
    ∃ (assessment : (G.model late).BehavioralAssessment)
      (sequence : ℕ → (G.model late).BehavioralAssessment) (rate : ℕ → ℝ),
      assessment.strategy = play G late (fun state => PMF.pure (moves state)) ∧
      assessment.IsSequentiallyConsistent (antichain G late) ∧
      InformationModel.BehavioralAssessmentConvergesPointwise sequence assessment ∧
      Tendsto rate atTop (nhds 0) ∧ ∀ n, 0 < rate n ∧ rate n < 1 ∧
        (sequence n).IsFullyMixed ∧
        InformationModel.BehavioralAssessment.IsBayesConsistent _ (sequence n) (antichain G late) ∧
        ∀ (who : Role) (info : State), info.actor = some who → info.offers late true = true →
          heads ((sequence n).strategy who) info =
            if moves info then 1 - rate n ^ (order info + 1) else rate n ^ (order info + 1) := by
  let rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have positive (n : ℕ) : 0 < rate n := by dsimp [rate]; positivity
  have small (n : ℕ) : rate n < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have vanishes : Tendsto rate atTop (nhds 0) := by
    have shifted := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    refine shifted.congr fun n => ?_
    simp only [Function.comp_apply, rate, Nat.cast_add, Nat.cast_one]
    ring
  let table (n : ℕ) := tremble moves order (rate n) (positive n).le (small n).le
  have mixed (n : ℕ) (who : Role) (site : (G.model late).InformationSite who)
      (choice : (G.model late).Choice who site.1) :
      choice ∈ (play G late (table n) who site.1).support := by
    obtain ⟨wish, rfl⟩ := choose_surjective who site.1 choice
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨wish, (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
    intro zero
    have mass := tremble_apply moves order (rate n) (positive n).le (small n).le site.1 wish
    rw [show tremble moves order (rate n) (positive n).le (small n).le site.1 wish = 0 from zero,
      ENNReal.toReal_zero] at mass
    have p := pow_pos (positive n) (order site.1 + 1)
    have l := pow_lt_one₀ (positive n).le (small n) (Nat.add_one_ne_zero (order site.1))
    split_ifs at mass <;> linarith
  let sequence (n : ℕ) := (G.model late).bayesAssessment _ (mixed n) (antichain G late)
  obtain ⟨assessment, strategy, index, increasing, limit, consistent⟩ :=
    InformationModel.BehavioralAssessment.exists_consistent_completion_subsequence
      (antichain G late) (play G late fun state => PMF.pure (moves state)) sequence
      (fun n => InformationModel.bayesAssessment_isFullyMixed _ _ _ _)
      (fun n => InformationModel.bayesAssessment_isBayesConsistent _ _ _ _)
      (fun _ _ => uniformlyTight_of_finite _) (fun who site => by
        refine PMFConvergesPointwise.map ?_ _
        exact pmfConvergesPointwise_mix_zero (fun n => rate n ^ (order site.1 + 1)) _ _
          (by simpa using vanishes.pow (order site.1 + 1)) _ _)
  refine ⟨assessment, fun n => sequence (index n), fun n => rate (index n), strategy, consistent,
    limit, vanishes.comp increasing.tendsto_atTop, fun n => ⟨positive _, small _,
      InformationModel.bayesAssessment_isFullyMixed _ _ _ _,
      InformationModel.bayesAssessment_isBayesConsistent _ _ _ _, fun who info acts offered => ?_⟩⟩
  change heads (play G late (table (index n)) who) info = _
  rw [heads_play _ acts offered, tremble_apply]

/-! ## States the smaller game does not reach -/

theorem Reached.parent {target : State} (reached : Reached G late target)
    (entered : target ≠ .start) :
    Reached G late target.parent ∧
      (target.parent.actor ≠ none → target.parent.offers late target.arrow = true) := by
  obtain ⟨⟨state, trace⟩, rfl⟩ := reached
  cases trace with
  | start => exact (entered rfl).elim
  | extend prior joint legal reached =>
      obtain ⟨parent, shape, -⟩ := step_parent legal reached
      rw [← parent] at shape ⊢
      refine ⟨⟨⟨_, prior⟩, rfl⟩, fun acting => ?_⟩
      obtain ⟨who, acts⟩ := Option.ne_none_iff_exists'.mp acting
      have option := (G.arena late).legalOption_of_legal legal who
      rw [shape] at option
      simp only [acts, ite_true] at option
      exact option.2

/-- In the smaller game nothing is sent at the second turn. -/
theorem not_reached_included (kind : Kind) : ¬ Reached G false (.opened kind false) :=
  fun reached => Bool.false_ne_true ((reached.parent (by simp)).2 (by simp [State.parent,
    State.actor]))

theorem not_reached_dropped (kind : Kind) : ¬ Reached G false (.reviewed kind true) :=
  fun reached => Bool.false_ne_true (((reached.parent (by simp)).1.parent (by
    simp [State.parent])).2 (by simp [State.parent, State.actor]))

theorem weight_eq_zero (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who) {state : State} (never : ¬ Reached G late state) :
    weight assessment site state = 0 := by
  rw [weight, (PMF.apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
  intro supported
  obtain ⟨history, same, -⟩ := posterior_support assessment site supported
  exact never ⟨history, same⟩

theorem path_pos {assessment : (G.model late).BehavioralAssessment}
    (mixed : assessment.IsFullyMixed) {state : State} (reached : Reached G late state) :
    0 < path assessment.strategy state := by
  obtain ⟨⟨_, trace⟩, rfl⟩ := reached
  rw [← reachWeight assessment.strategy trace]
  exact ENNReal.toReal_pos
    ((G.model late).historyReachWeight_pos_of_fullSupport assessment.strategy mixed _).ne'
    (PMF.apply_ne_top _ _)

end LateDrop

end Vegas
