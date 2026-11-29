module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerRefinement

@[expose] public section

/-! # Recipient-specific changes to tick-ledger transport -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type}

/-- At each submission batch the revised transport can sample another
delivery batch, with a probability depending on the entire transport view.
Both delivery laws can read ages and react to relays. -/
def Service.alternativeDelivery (service : Service Player Builder Watcher Input Body)
    (alternate : Transport Player Builder Watcher Body)
    (weight : TransportView Player Builder Watcher Body → Set.Icc (0 : ℝ) 1) :
    Policies Player Builder Watcher Input Body :=
  { service.toPolicies with
    transport := fun view =>
      mix (weight view).val (weight view).property.1 (weight view).property.2
        (alternate view) (service.transport view) }

variable [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

/-- A common retained fraction composes with arbitrary later decisions.
No agreement between the alternative and reference delivery batches is required. -/
theorem alternativeDelivery_retainsTransitions
    (service : Service Player Builder Watcher Input Body)
    (contract : Contract Player Watcher Input Body App)
    (alternate : Transport Player Builder Watcher Body)
    (weight : TransportView Player Builder Watcher Body → Set.Icc (0 : ℝ) 1)
    (retention : Set.Ioc (0 : ℝ) 1)
    (lower : ∀ view, retention.val ≤ 1 - (weight view).val) :
    RetainsTransitions service contract (service.alternativeDelivery alternate weight) retention :=
  by
    intro state next joint
    unfold tick
    apply prob_bind_ge_mul
    intro closed
    unfold resolveSlot
    apply bind_same_initial_domination
    intro submitted _
    apply prob_bind_ge_mul
    intro batch
    let view := submitted.networkView
    exact (mul_le_mul_of_nonneg_right (lower view) ENNReal.toReal_nonneg).trans
      (mix_retains_right (weight view) (alternate view) (service.transport view) batch)

end VegasExperiments.TickLedger
