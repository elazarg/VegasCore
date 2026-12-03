module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.TotalVariation
public import GameTheory.Analysis.Protocol.RestrictionDomination

@[expose] public section

/-! # Continuations under choices dominated along the reference play

At a supported history, a lower bound on each player's choice probabilities
gives a lower bound on the one-step history law. The factors multiply over
active players. At a chance step the product is one. The final inequality
bounds the probability lost over repeated steps.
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

end GameTheory.Protocol.InformationModel

namespace GameTheory.Math.Probability

/-- The mass missing from a power of a fraction is at most the exponent times
the mass missing from the fraction. -/
theorem one_sub_pow_le_mul {factor : ℝ} (nonnegative : 0 ≤ factor) (count : ℕ) :
    1 - factor ^ count ≤ count * (1 - factor) := by
  have bernoulli := one_add_mul_le_pow (a := factor - 1) (by linarith) count
  rw [add_sub_cancel] at bernoulli
  linarith

end GameTheory.Math.Probability
