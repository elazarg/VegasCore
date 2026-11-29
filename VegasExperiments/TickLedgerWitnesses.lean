module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedger
public import GameTheoryExtensions.Analysis.SignalRefinement
public import GameTheory.Math.Probability.Mixture

@[expose] public section

/-! # Relay-sensitive routing and rare visible signals -/

noncomputable section

namespace VegasExperiments.TickLedger

open Interaction GameTheory GameTheory.Math.Probability

namespace RelayWitness

abbrev World := State Bool Unit Unit Bool Unit

def opening : Id Bool Unit := (.inl true, 0)

def encode : AdmissionCodec Bool Unit Bool Bool Unit := fun app _ _ input => (app, input)

def sent : World := (State.start ()).request 2 none encode (.inl true) (.send 0 true)

def seen : World := sent.deliver (.player false, opening)

def forwarded : World := seen.request 2 none encode (.inl false) (.relay opening)

/-- A copy goes to the builder only after the peer who received it forwards
it. The network rule itself never inspects the body. -/
def transport : Transport Bool Unit Unit Bool := Transport.ofMetadata fun view =>
  PMF.pure (if view.offers.any Offer.relay then [(.builder (), opening)] else [])

theorem relay_changes_delivery :
    transport.ContentBlind ∧
      transport seen.networkView = PMF.pure [] ∧
      transport forwarded.networkView = PMF.pure [(.builder (), opening)] ∧
      forwarded.admissions = seen.admissions := by
  refine ⟨Transport.ofMetadata_contentBlind _, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact (seen.relay_preserves_identity 2 none encode (.inl false) opening).1

/-- The receiver can already cite the opening while this builder cannot
include it, even when it nominates the correct identifier. -/
theorem visible_opening_can_miss :
    (seen.inbox (.player false)).map Message.id = [opening] ∧
      seen.proposal () 1 [opening] = [] ∧
      ((forwarded.deliver (.builder (), opening)).proposal () 1 [opening]).map Message.id =
        [opening] := ⟨rfl, rfl, rfl⟩

end RelayWitness

/-- The gain from exploiting a rare observation is small at the root even
when the gain after seeing it stays at the full payoff range. -/
theorem rare_observation_root_and_local (probability : ℝ) (within : probability ≤ 1)
    (positive : 0 < probability) :
    let signals := mix probability positive.le within (PMF.pure true) (PMF.pure false)
    let law (signal action : Bool) := PMF.pure (signal && action)
    let utility (success : Bool) : ℝ := if success then 1 else 0
    let deviation := IncentiveComparison.signalComparison signals law false
      (Function.update (fun _ => false) true true)
    true ∈ signals.support ∧
      expect deviation.alternative utility - expect deviation.prescribed utility = probability ∧
      expect (law true true) utility - expect (law true false) utility = 1 := by
  dsimp only
  have mass : (mix probability positive.le within (PMF.pure true) (PMF.pure false) true).toReal =
      probability := by rw [mix_apply_toReal]; simp [PMF.pure_apply]
  have possible : true ∈ (mix probability positive.le within
      (PMF.pure true) (PMF.pure false)).support := pmf_toReal_pos_iff.mp (by rwa [mass])
  refine ⟨possible, ?_, ?_⟩
  · rw [IncentiveComparison.signalComparison_update_gain, mass]
    simp [expect_pure]
  · simp [expect_pure]

end VegasExperiments.TickLedger
