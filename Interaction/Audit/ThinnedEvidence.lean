module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Audit.ChallengeWindow
public import GameTheory.Math.Probability.ExpectationMixture
public import GameTheory.Math.Probability.Uniform

@[expose] public section

/-! # Authentic evidence collector with imperfect capture and delivery

Each stage retains its whole input list or loses it. Capture and delivery are
separate kernels; within a stage the fates of distinct items are correlated.
These kernels specify an evidence backend, not a ledger-only implementation.
-/

noncomputable section

namespace Interaction.EvidenceCollector

open GameTheory.Math.Probability

variable {Evidence : Type*}

def erase {α : Type*} (rate : Set.Icc (0 : ℝ) 1) (values : List α) :
    PMF (List α) :=
  mix rate.val rate.property.1 rate.property.2 (PMF.pure values) (PMF.pure [])

theorem erase_support {α : Type*} (rate : Set.Icc (0 : ℝ) 1)
    (values result : List α) (supported : result ∈ (erase rate values).support) :
    result = values ∨ result = [] := by
  have member := support_mix_subset rate.val rate.property.1 rate.property.2
    (PMF.pure values) (PMF.pure []) supported
  simpa only [PMF.support_pure, Set.mem_union, Set.mem_singleton_iff] using member

private theorem erase_mass {α : Type*} (rate : Set.Icc (0 : ℝ) 1)
    (values : List α) (event : Set (List α)) (present : values ∈ event)
    (absent : [] ∉ event) :
    ((erase rate values).toOuterMeasure event).toReal = rate.val := by
  classical
  rw [← expect_indicator]
  change expect (erase rate values) (event.indicator (fun _ => (1 : ℝ))) = rate.val
  rw [erase, expect_mix rate.val rate.property.1 rate.property.2 _ _ _
    (payoffIntegrable_indicator event (payoffIntegrable_constant _ 1))
    (payoffIntegrable_indicator event (payoffIntegrable_constant _ 1))]
  simp [expect_pure, Set.indicator_of_mem present, Set.indicator_of_notMem absent]

/-- Retain evidence with the stated capture rate and retain timely reports with
the stated conditional delivery rate. Reports take one time unit to arrive. -/
def thinned (capture delivery : Set.Icc (0 : ℝ) 1) : EvidenceCollector Evidence where
  window := ⟨0, 1, 1, by omega⟩
  observations := erase capture
  reports := fun seen => erase delivery (seen.map fun evidence => ⟨evidence, 0, 1⟩)
  observations_authentic := by
    intro actual seen supported
    rcases erase_support capture actual seen supported with rfl | rfl
    · exact List.Subset.refl _
    · exact List.nil_subset _
  reports_authentic := by
    intro seen delivered supported report member
    rcases erase_support delivery _ delivered supported with rfl | rfl
    · obtain ⟨evidence, present, rfl⟩ := List.mem_map.mp member
      exact present
    · simp at member
  reports_timelySubmitted := by
    intro seen delivered supported report member
    rcases erase_support delivery _ delivered supported with rfl | rfl
    · obtain ⟨evidence, _, rfl⟩ := List.mem_map.mp member
      exact ⟨le_rfl, Nat.zero_le 1⟩
    · simp at member

private theorem delivered_map (seen : List Evidence) :
    EvidenceReport.deliveredEvidence 1
      (seen.map fun evidence => (⟨evidence, 0, 1⟩ : EvidenceReport Evidence)) = seen := by
  induction seen with
  | nil => rfl
  | cons first rest ih =>
      simpa [EvidenceReport.deliveredEvidence] using congrArg (first :: ·) ih

/-- At settlement the batch channel has either delivered its input list or
lost the entire batch, with the specified delivery rate. -/
theorem thinned_delivered_distribution (capture delivery : Set.Icc (0 : ℝ) 1)
    (seen : List Evidence) :
    ((thinned capture delivery).reports seen).map
      (EvidenceReport.deliveredEvidence
        ((thinned (Evidence := Evidence) capture delivery).window.settlementTime)) =
      erase delivery seen := by
  change (erase delivery (seen.map fun item => (⟨item, 0, 1⟩ : EvidenceReport Evidence))).map
    (EvidenceReport.deliveredEvidence 1) = erase delivery seen
  simp only [erase, mix_map, PMF.pure_map, delivered_map]
  rfl

theorem thinned_observation_mass (capture delivery : Set.Icc (0 : ℝ) 1)
    (actual : List Evidence) (evidence : Evidence) (member : evidence ∈ actual) :
    (((thinned capture delivery).observations actual).toOuterMeasure
      {seen | evidence ∈ seen}).toReal = capture.val :=
  erase_mass capture actual _ member (by simp)

theorem thinned_delivery_mass (capture delivery : Set.Icc (0 : ℝ) 1)
    (seen : List Evidence) (evidence : Evidence) (member : evidence ∈ seen) :
    (((thinned capture delivery).reports seen).toOuterMeasure {reports |
      evidence ∈ EvidenceReport.deliveredEvidence
        ((thinned (Evidence := Evidence) capture delivery).window.reportCutoff +
          (thinned (Evidence := Evidence) capture delivery).window.inclusionBound)
        reports}).toReal = delivery.val := by
  apply erase_mass delivery _ _
  · change evidence ∈ EvidenceReport.deliveredEvidence 1 _
    simpa only [delivered_map] using member
  · simp [thinned, EvidenceReport.deliveredEvidence]

/-- A batch property that requires evidence survives both erasures with exactly the
product probability whenever the actual batch has that property. This includes the
existence of any violation in a batch containing several distinct violations. -/
theorem thinned_event_mass (capture delivery : Set.Icc (0 : ℝ) 1)
    (actual : List Evidence) (event : Set (List Evidence)) (present : actual ∈ event)
    (empty : [] ∉ event) :
    (((thinned capture delivery).sample actual).toOuterMeasure event).toReal =
      capture.val * delivery.val := by
  classical
  let collector := thinned (Evidence := Evidence) capture delivery
  let delivered := fun seen => (collector.reports seen).map
    (EvidenceReport.deliveredEvidence collector.window.settlementTime)
  change ((collector.sample actual).toOuterMeasure event).toReal = _
  rw [sample, toReal_toOuterMeasure_bind]
  change expect (erase capture actual) (fun seen =>
    ((delivered seen).toOuterMeasure event).toReal) = _
  rw [erase, expect_mix _ _ _ _ _ _
    (payoffIntegrable_toReal_toOuterMeasure _ delivered event)
    (payoffIntegrable_toReal_toOuterMeasure _ delivered event)]
  simp only [expect_pure]
  have hit : ((delivered actual).toOuterMeasure event).toReal = delivery.val := by
    change (((collector.reports actual).map _).toOuterMeasure event).toReal = _
    rw [thinned_delivered_distribution]
    exact erase_mass delivery actual event present empty
  have miss : ((delivered []).toOuterMeasure event).toReal = 0 := by
    change (((collector.reports []).map _).toOuterMeasure event).toReal = _
    rw [thinned_delivered_distribution, erase, mix_self, PMF.toOuterMeasure_pure_apply]
    simp [empty]
  rw [hit, miss]
  ring

/-- Each actual evidence item is collected with exactly the product probability. -/
theorem thinned_collection_mass (capture delivery : Set.Icc (0 : ℝ) 1)
    (actual : List Evidence) (evidence : Evidence) (member : evidence ∈ actual) :
    (((thinned capture delivery).sample actual).toOuterMeasure
      {collected | evidence ∈ collected}).toReal = capture.val * delivery.val :=
  thinned_event_mass capture delivery actual _ member (by simp)

end Interaction.EvidenceCollector
