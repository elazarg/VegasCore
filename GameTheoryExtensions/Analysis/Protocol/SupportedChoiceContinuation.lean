module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.TotalVariation
public import GameTheory.Analysis.Protocol.RestrictionDomination

@[expose] public section

/-! # Continuations under choices dominated along the reference play

Suppose that a target profile gives every choice of an active player at least a fixed fraction of
the probability that a reference profile gives it, at every history that the reference
continuation reaches. Then every history of the target continuation keeps that fraction to the
power of the number of moves
(`GameTheory.Protocol.InformationModel.runBehavioralFrom_domination_of_supported_active_choices`),
and the two continuations are close in total variation
(`GameTheory.Protocol.InformationModel.runBehavioralFrom_withinTV_of_supported_active_choices`).

The number of moves is the length times a bound on the number of active players at the histories
reached. With at most one mover it is the length, whatever the number of players. A chance step
has no active player and costs nothing.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability GameTheory.Protocol.ExecutionProtocol

variable {Player : Type*} [Fintype Player] {E : ExecutionProtocol Player}
  (M : InformationModel E)

/-- One step of play keeps the product over players of the per-choice
fraction. -/
theorem runBehavioralFrom_one_domination_of_choices
    (source target : ∀ who, M.BehavioralPolicy who)
    (factor : Player → ℝ) (nonnegative : ∀ who, 0 ≤ factor who) (history : E.History)
    (lower : ∀ who choice,
      factor who * ((source who (M.infoOf who history.trace)) choice).toReal ≤
          ((target who (M.infoOf who history.trace)) choice).toReal)
    (next : E.History) :
    (∏ who, factor who) *
        ((M.runBehavioralFrom source 1 history) next).toReal ≤
      ((M.runBehavioralFrom target 1 history) next).toReal := by
  rw [runBehavioralFrom_one_localStep, runBehavioralFrom_one_localStep]
  apply prob_bind_ge_mul _ _ _ _ (M.localStep history) next
  intro choices
  exact prob_pi_ge_prod_mul
    (fun who => source who (M.infoOf who history.trace))
    (fun who => target who (M.infoOf who history.trace)) factor nonnegative lower choices

open Classical in
/-- Only active players pay a per-choice factor. Inactive legal menus are
singletons, so their two choice laws agree and contribute factor one. -/
theorem runBehavioralFrom_one_domination_of_active_choices
    (source target : ∀ who, M.BehavioralPolicy who)
    (factor : ℝ) (nonnegative : 0 ≤ factor) (history : E.History)
    (lower : ∀ who, E.active history.state who → ∀ choice,
      factor * ((source who (M.infoOf who history.trace)) choice).toReal ≤
        ((target who (M.infoOf who history.trace)) choice).toReal)
    (next : E.History) :
    factor ^ (Finset.univ.filter (E.active history.state)).card *
        ((M.runBehavioralFrom source 1 history) next).toReal ≤
      ((M.runBehavioralFrom target 1 history) next).toReal := by
  classical
  have bound := M.runBehavioralFrom_one_domination_of_choices source target
    (fun who => if E.active history.state who then factor else 1)
    (fun who => by split <;> positivity) history (by
      intro who choice
      by_cases active : E.active history.state who
      · simpa [active] using lower who active choice
      · rw [ite_eq_right active, one_mul,
          M.behavioral_eq_of_not_active (source who) (target who) history.trace active]) next
  simpa only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one] using bound

omit [Fintype Player] in
private theorem runBehavioralFrom_domination_of_supported_steps [E.FiniteMovers]
    (source target : ∀ who, M.BehavioralPolicy who)
    (factor : ℝ) (nonnegative : 0 ≤ factor) (start : E.History)
    (lower : ∀ fuel history,
      history ∈ (M.runBehavioralFrom source fuel start).support → ∀ next,
      factor * ((M.runBehavioralFrom source 1 history) next).toReal ≤
        ((M.runBehavioralFrom target 1 history) next).toReal)
    (fuel : Nat) (next : E.History) :
    factor ^ fuel * ((M.runBehavioralFrom source fuel start) next).toReal ≤
      ((M.runBehavioralFrom target fuel start) next).toReal := by
  induction fuel generalizing next with
  | zero => simp only [pow_zero, one_mul]; exact le_rfl
  | succ fuel ih =>
      rw [M.runBehavioralFrom_add source fuel 1, M.runBehavioralFrom_add target fuel 1, pow_succ]
      apply bind_supported_domination _ _ _ _ (factor ^ fuel) factor
        (pow_nonneg nonnegative _) (fun last => ih last)
      exact lower fuel

open Classical in
/-- A reference-support bound on the number of active players controls the
continuation exponent. Choice domination is needed only for those players and
only at histories reached by the reference continuation. -/
theorem runBehavioralFrom_domination_of_supported_active_choices
    (source target : ∀ who, M.BehavioralPolicy who)
    (factor : ℝ) (nonnegative : 0 ≤ factor) (small : factor ≤ 1) (start : E.History)
    (activeBound : ℕ)
    (activeCount : ∀ fuel history,
      history ∈ (M.runBehavioralFrom source fuel start).support →
        (Finset.univ.filter (E.active history.state)).card ≤ activeBound)
    (lower : ∀ fuel history,
      history ∈ (M.runBehavioralFrom source fuel start).support →
      ∀ who, E.active history.state who → ∀ choice,
      factor * ((source who (M.infoOf who history.trace)) choice).toReal ≤
        ((target who (M.infoOf who history.trace)) choice).toReal)
    (fuel : Nat) (next : E.History) :
    factor ^ (activeBound * fuel) *
        ((M.runBehavioralFrom source fuel start) next).toReal ≤
      ((M.runBehavioralFrom target fuel start) next).toReal := by
  classical
  have bound := M.runBehavioralFrom_domination_of_supported_steps source target
    (factor ^ activeBound) (pow_nonneg nonnegative _) start (by
      intro count history reached next
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one nonnegative small (activeCount count history reached))
        ENNReal.toReal_nonneg).trans
          (M.runBehavioralFrom_one_domination_of_active_choices source target factor nonnegative
            history (lower count history reached) next)) fuel next
  simpa only [← pow_mul] using bound

open Classical in
/-- With a fixed active-player bound on reference-supported histories,
the continuation loses at most `1 - factor ^ (activeBound * fuel)` in TV. -/
theorem runBehavioralFrom_withinTV_of_supported_active_choices
    (source target : ∀ who, M.BehavioralPolicy who)
    (factor : ℝ) (nonnegative : 0 ≤ factor) (small : factor ≤ 1) (start : E.History)
    (activeBound : ℕ)
    (activeCount : ∀ fuel history,
      history ∈ (M.runBehavioralFrom source fuel start).support →
        (Finset.univ.filter (E.active history.state)).card ≤ activeBound)
    (lower : ∀ fuel history,
      history ∈ (M.runBehavioralFrom source fuel start).support →
      ∀ who, E.active history.state who → ∀ choice,
      factor * ((source who (M.infoOf who history.trace)) choice).toReal ≤
        ((target who (M.infoOf who history.trace)) choice).toReal)
    (fuel : Nat) :
    PMF.WithinTV (1 - factor ^ (activeBound * fuel))
      (M.runBehavioralFrom source fuel start) (M.runBehavioralFrom target fuel start) := by
  apply PMF.WithinTV.of_domination _ _ _ (pow_le_one₀ nonnegative small)
  exact M.runBehavioralFrom_domination_of_supported_active_choices source target factor
    nonnegative small start activeBound activeCount lower fuel

end GameTheory.Protocol.InformationModel
