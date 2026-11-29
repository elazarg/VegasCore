module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerLimits
public import VegasExperiments.TickLedgerRefinement

@[expose] public section

/-! # Publication loss under full tick-ledger policies -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type}
  [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

/-- An extra publication failure is sampled after the builder has selected
its proposal. Subsequent slots still use their actual history and observations. -/
def Service.omissionPolicies (service : Service Player Builder Watcher Input Body)
    (loss : Set.Icc (0 : ℝ) 1) : Policies Player Builder Watcher Input Body :=
  { service.toPolicies with
    publishes := fun who clock chain proposal =>
      mix loss.val loss.property.1 loss.property.2 (PMF.pure false)
        (service.publishes who clock chain proposal) }

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher] in
theorem Service.omissionPolicies_canDrop (service : Service Player Builder Watcher Input Body)
    (loss : Set.Icc (0 : ℝ) 1) (positive : 0 < loss.val) :
    (service.withPolicies (service.omissionPolicies loss)).CanDrop := by
  intro who clock chain proposal
  apply pmf_toReal_pos_iff.mp
  change 0 < (mix loss.val loss.property.1 loss.property.2 (PMF.pure false)
    (service.publishes who clock chain proposal)
    false).toReal
  rw [mix_apply_toReal]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  exact add_pos_of_pos_of_nonneg positive (mul_nonneg (sub_nonneg.mpr loss.property.2)
    ENNReal.toReal_nonneg)

variable (service : Service Player Builder Watcher Input Body)
  (contract : Contract Player Watcher Input Body App)
  (loss : Set.Icc (0 : ℝ) 1) (retains : loss.val < 1)

include retains in
theorem omissionPolicies_retainsTransitions :
    RetainsTransitions service contract (service.omissionPolicies loss)
      ⟨1 - loss.val, sub_pos.mpr retains, by linarith [loss.property.1]⟩ := by
  intro state next joint
  unfold tick
  apply prob_bind_ge_mul
  intro closed
  unfold resolveSlot
  apply bind_same_initial_domination
  intro submitted _
  apply bind_same_initial_domination
  intro batch _
  apply bind_same_initial_domination
  intro who _
  apply bind_same_initial_domination
  intro nominations _
  apply map_prob_domination
  intro published
  apply mix_retains_right

end VegasExperiments.TickLedger
