module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OffPathAudit.Service
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # A rational count-evidence service that implements the continuation scores -/

noncomputable section

namespace Vegas.Examples.OffPathAudit

open EventGraphRuntime Interaction GameTheory.Math.Probability

/-- A second packet of any kind sets its author's bit. -/
def trafficBits (actual : List (CountEvidence graph)) (who : Player) : Bool :=
  actual.any fun e => decide (e.2.sender = who ∧ e.2.id.2 = 1)

/-- Ticket zero always observes. Ticket three never observes. -/
def retain (s : Int) (ticket : Fin 4) : Bool :=
  decide (ticket.val = 0 ∨ (ticket.val = 1 ∧ s ≤ 0) ∨ (ticket.val = 2 ∧ s < 0))

def selected (actual : List (CountEvidence graph)) (ticket : Fin 4) :=
  actual.filter fun e => retain (score (trafficBits actual) e.2.sender) ticket

def reports : EvidenceReportService (CountEvidence graph) where
  __ := EvidenceReportService.thinned 1 1
  observations actual := (uniformLaw (Fin 4)).map (selected actual)
  observations_authentic := by
    rintro actual seen supported
    obtain ⟨t, _, rfl⟩ := PMF.support_map .. ▸ supported
    intro e h
    exact (List.mem_filter.mp h).1

private theorem delivery (seen : List (CountEvidence graph)) :
    (reports.reports seen).map (EvidenceReport.deliveredEvidence 1) = PMF.pure seen := by
  exact (EvidenceReportService.thinned_delivered_distribution 1 1 seen).trans (mix_one ..)

theorem sampled (actual : List (CountEvidence graph)) :
    reports.sample actual = (uniformLaw (Fin 4)).map (selected actual) := by
  unfold EvidenceReportService.sample
  change (reports.observations actual).bind (fun seen =>
    (reports.reports seen).map (EvidenceReport.deliveredEvidence 1)) = _
  simp only [delivery, PMF.bind_pure]
  rfl

theorem violation_iff (actual : List (CountEvidence graph)) (who : Player)
    (bad : actual ∈ countViolation who) (t : Fin 4) :
    selected actual t ∈ countViolation who ↔ retain (score (trafficBits actual) who) t := by
  constructor
  · rintro ⟨e, present, rfl, _⟩
    exact (List.mem_filter.mp present).2
  · rintro keep
    obtain ⟨e, present, rfl, bad⟩ := bad
    exact ⟨e, List.mem_filter.mpr ⟨present, keep⟩, rfl, bad⟩

private theorem score_cases (b : Player → Bool) (i : Player) :
    score b i = -1 ∨ score b i = 0 ∨ score b i = 1 := by
  cases x : b .first <;> cases y : b .second <;> cases c : b .productCheck <;>
    cases d : b .equalityCheck <;> cases i <;> simp [score, x, y, c, d]

private theorem ticket_mass (s : Int) (range : s = -1 ∨ s = 0 ∨ s = 1) :
    ((uniformLaw (Fin 4)).toOuterMeasure {t | retain s t = true}).toReal = (2 - s) / 4 := by
  have tickets : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rcases range with rfl | rfl | rfl <;> rw [uniformLaw_toOuterMeasure_apply] <;>
    norm_num [tickets, retain, Finset.filter_insert]

theorem observed_charge (actual : List (CountEvidence graph)) (i : Player)
    (bad : actual ∈ countViolation i) :
    ((reports.observations actual).toOuterMeasure (countViolation i)).toReal =
      (2 - score (trafficBits actual) i) / 4 := by
  change (((uniformLaw (Fin 4)).map _).toOuterMeasure _).toReal = _
  rw [PMF.toOuterMeasure_map_apply]
  have event : selected actual ⁻¹' countViolation i =
      {t | retain (score (trafficBits actual) i) t = true} :=
    Set.ext (violation_iff actual i bad)
  rw [event]
  exact ticket_mass _ (score_cases _ _)

theorem coverage : CountEvidenceCoverage reports (fun _ => 1 / 4) (fun _ => 1) := by
  intro actual i bad
  constructor
  · rw [observed_charge actual i bad]
    rcases score_cases (trafficBits actual) i with h | h | h <;> rw [h] <;> norm_num
  · intro seen _ member
    have mass := congrArg (fun law : PMF (List (CountEvidence graph)) =>
      (law.toOuterMeasure (countViolation i)).toReal) (delivery seen)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply] at mass
    change 1 ≤ ((reports.reports seen).toOuterMeasure
      (EvidenceReport.deliveredEvidence 1 ⁻¹' countViolation i)).toReal
    simpa [member] using mass.ge

/-- One certified deterministic roster, unit deposits and quarter observation coverage. -/
def auditedSpec := specification reports (fun _ => 1 / 4) (fun _ => 1)
  (fun _ => by norm_num) (fun _ => zero_le_one) coverage

/-- The actual terminal count verdict charges a marked player according to the table. -/
theorem count_charge (traffic : List app.TrafficRecord) (i : Player)
    (bad : traffic.map (countEvidence deadlines leaks traffic) ∈ countViolation i) :
    (((countAudit deadlines leaks reports.sample traffic).map (fun verdict => verdict i))
      true).toReal = (2 - score (trafficBits (traffic.map (countEvidence deadlines leaks traffic)))
        i) / 4 := by
  rw [countAudit, ReactiveApplication.sampledTrafficAudit_collection]
  change ((reports.sample _).toOuterMeasure (countViolation i)).toReal = _
  rw [sampled]
  exact observed_charge _ _ bad

end Vegas.Examples.OffPathAudit
