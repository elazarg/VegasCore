module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.TimingChoice
public import GameTheoryExtensions.Analysis.Protocol.CrossSiteBeliefs

@[expose] public section

/-! # Common perturbations at the native late-opening receipts -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)
local notation "protocol" q => menu.protocol initial horizon (scheduler q)

private theorem positive_label_history (q : Chance) (a : (model q).BehavioralAssessment)
    (site : (model q).InformationSite bob) (i : Fin 3)
    (mass : 0 < (((a.belief bob site).map fun h => stateLabel h.1.state) i).toReal) :
    ∃ h : (model q).InformationHistory bob site.1, stateLabel h.1.state = i ∧
      h ∈ (a.belief bob site).support := by
  obtain ⟨h, supported, reads⟩ := (PMF.mem_support_map_iff ..).1
    ((PMF.mem_support_iff ..).2 (ENNReal.toReal_pos_iff.mp mass).1.ne')
  exact ⟨h, reads, supported⟩

/-- For each pair of labels, a preserving assessment puts positive mass on two
crossed histories. From any pair of their ancestral histories, if each matching
receipt can be reached under the incumbent policy, then the crossed continuation
to the first receipt must itself have positive probability. -/
theorem preserving_crossed_continuation (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (profitable : reward / 2 < q.1 * reward - (1 - q.1) * forfeit)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (preserves : (app.roundsFrom initial (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
      (fun e => sourceReadout setup deadlines leaks (app.finished e)) =
        prior.map fun d => some (finalConfig d.1 d.2 true safe true))
    (bit : Bool) (early late : Fin 3) (first second : (model q).InformationSite bob)
    (seen : first.1 = some ([bobObservationRecord bit early true],
      (afterExpiry bit early 0 true).observe app bob))
    (blind : second.1 = some ([bobObservationRecord bit late false],
      (afterExpiry bit late 1 true).observe app bob)) :
    let reaches := fun h k : (protocol q).History => k ∈ ((model q).runBehavioralFrom
      a.strategy (k.trace.length - h.trace.length) h).support
    ∃ (yf : (model q).InformationHistory bob first.1)
      (xs : (model q).InformationHistory bob second.1),
      stateLabel yf.1.state = late ∧ stateLabel xs.1.state = early ∧
      ∀ (x y : (protocol q).History) (xf : (model q).InformationHistory bob first.1)
        (ys : (model q).InformationHistory bob second.1),
        (protocol q).HistoryReaches y yf.1 → (protocol q).HistoryReaches x xs.1 →
        reaches x xf.1 → reaches y ys.1 → reaches y yf.1 := by
  intro reaches
  have bounds := preserving_posterior_bounds q offers drops reward forfeit positive penalty
    profitable deposit funded strict a equilibrium preserves bit
  obtain ⟨yf, labelY, supportY⟩ := positive_label_history q a first late
    ((by norm_num : (0 : ℝ) < 1/5).trans_le (bounds early 0 first seen late).1)
  obtain ⟨xs, labelX, supportX⟩ := positive_label_history q a second early
    ((by norm_num : (0 : ℝ) < 1/5).trans_le (bounds late 1 second blind early).1)
  refine ⟨yf, xs, labelY, labelX, ?_⟩
  intro x y xf ys ayf axs possibleX possibleY
  by_contra bad
  have pathX := (model q).runBehavioralFrom_reachesWithin a.strategy _ x xf.1 possibleX
  have pathY := (model q).runBehavioralFrom_reachesWithin a.strategy _ y ys.1 possibleY
  have either := (model q).cross_site_belief_zero (.of_finite_history) a
    (menu.decisionInformationAntichain initial horizon (scheduler q)) equilibrium.2 bob
    first second x y xf yf xs ys ⟨_, pathX⟩ ayf axs ⟨_, pathY⟩ possibleX possibleY bad
  exact either.elim ((PMF.mem_support_iff ..).1 supportY) ((PMF.mem_support_iff ..).1 supportX)

end Vegas.Examples.LateOpeningLedger
