module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.IncentiveSimulation
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Stochastic terminal readouts

A common kernel applied after terminal play preserves an incentive
implication. Its pullback on utility takes conditional expectation. A
surjective utility pullback also reflects implication.
-/

noncomputable section

namespace GameTheory

open Math.Probability

variable {Outcome Readout : Type*} {Player : Type*}
  {Source Target : Player → Type*}
  {source : ∀ who, Source who → IncentiveComparison Outcome}
  {target : ∀ who, Target who → IncentiveComparison Outcome}

namespace IncentiveComparison

/-- Apply the same terminal kernel to the prescribed and deviating laws. -/
def bindReadout (comparison : IncentiveComparison Outcome) (readout : Outcome → PMF Readout) :
    IncentiveComparison Readout :=
  ⟨comparison.prescribed.bind readout, comparison.alternative.bind readout⟩

/-- Evaluating a stochastic terminal readout is equivalent to evaluating
its conditional expected utility on the original outcomes. -/
theorem holds_bindReadout_iff [Finite Outcome] [Finite Readout]
    (comparison : IncentiveComparison Outcome)
    (readout : Outcome → PMF Readout) (utility : Readout → ℝ) :
    (comparison.bindReadout readout).Holds utility ↔
      comparison.Holds (fun outcome => expect (readout outcome) utility) := by
  let _ := Fintype.ofFinite Outcome
  let _ := Fintype.ofFinite Readout
  rw [holds_iff, holds_iff]
  simp only [bindReadout, expect_bind_of_finite]

/-- Families that transfer incentives also transfer them after a shared
stochastic terminal readout. -/
theorem Implies.bindReadout [Finite Outcome] [Finite Readout]
    (implies : Implies source target) (readout : Outcome → PMF Readout) :
    Implies (fun who original => (source who original).bindReadout readout)
      (fun who deviation => (target who deviation).bindReadout readout) := by
  intro utility holds who deviation
  let pullback : Outcome → Player → ℝ :=
    fun outcome player => expect (readout outcome) (utility · player)
  exact (holds_bindReadout_iff _ _ _).mpr (implies pullback
    (fun player original => (holds_bindReadout_iff _ _ _).mp (holds player original))
    who deviation)

/-- If every original utility is the conditional expectation of a readout
utility, the readout also reflects utility-uniform implication. -/
theorem implies_bindReadout_iff_of_surjective [Finite Outcome] [Finite Readout]
    (readout : Outcome → PMF Readout)
    (surjective : Function.Surjective
      (fun utility : Readout → ℝ => fun outcome => expect (readout outcome) utility)) :
    Implies (fun who original => (source who original).bindReadout readout)
      (fun who deviation => (target who deviation).bindReadout readout) ↔
      Implies source target := by
  refine ⟨?_, fun implies => implies.bindReadout readout⟩
  intro reflected utility holds who deviation
  choose observed pullback using fun player : Player => surjective (utility · player)
  change ∀ player, (fun outcome => expect (readout outcome) (observed player)) =
    (utility · player) at pullback
  have sourceHolds (player : Player) (original : Source player) :
      ((source player original).bindReadout readout).Holds
        (observed player) := by
    rw [holds_bindReadout_iff, pullback player]
    exact holds player original
  have compared := reflected (fun result player => observed player result)
    sourceHolds who deviation
  rw [holds_bindReadout_iff, pullback who] at compared
  exact compared

/-- Recovering each original outcome is one way to make the utility
pullback surjective. -/
theorem implies_bindReadout_iff_of_recovers [Finite Outcome] [Finite Readout]
    (readout : Outcome → PMF Readout) (decode : Readout → Outcome)
    (recovers : ∀ outcome, (readout outcome).map decode = PMF.pure outcome) :
    Implies (fun who original => (source who original).bindReadout readout)
      (fun who deviation => (target who deviation).bindReadout readout) ↔
      Implies source target := by
  apply implies_bindReadout_iff_of_surjective readout
  intro utility
  refine ⟨utility ∘ decode, funext fun outcome => ?_⟩
  change expect (readout outcome) (utility ∘ decode) = utility outcome
  rw [← expect_map, recovers, expect_pure]

end IncentiveComparison

namespace IncentiveSimulation

/-- The same mixture of source comparisons witnesses simulation after a
common stochastic terminal readout. -/
def bindReadout (simulation : IncentiveSimulation source target)
    (readout : Outcome → PMF Readout) :
    IncentiveSimulation
      (fun who original => (source who original).bindReadout readout)
      (fun who deviation => (target who deviation).bindReadout readout) where
  mixing := simulation.mixing
  prescribed who deviation := by
    simp only [IncentiveComparison.bindReadout, simulation.prescribed, PMF.bind_bind]
  alternative who deviation := by
    simp only [IncentiveComparison.bindReadout, simulation.alternative, PMF.bind_bind]

end IncentiveSimulation

end GameTheory
