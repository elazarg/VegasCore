module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.Equilibrium

@[expose] public section

/-! # Realizing bounded four-player binary payoff tables by authenticated collection -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open Ledger Interaction GameTheory.Math.Probability Player

abbrev PayoffTable := (Player → Bool) → Player → Set.Icc (0 : ℝ) 1

namespace PayoffTable

local instance : Nonempty Player := ⟨first⟩

def withoutSender (who : Player) (actual : List (CountEvidence graph)) :=
  actual.filter fun e => decide (e.2.sender ≠ who)

def draw (table : PayoffTable) (actual : List (CountEvidence graph)) (i : Player) :=
  (lottery (table (trafficBits actual) i)).map fun skip =>
    if skip then withoutSender i actual else actual

/-- Choose one sender uniformly. Suppress that sender's evidence with the probability
specified by the table and always report the other three senders' evidence. -/
def collector (table : PayoffTable) : EvidenceCollector (CountEvidence graph) where
  __ := EvidenceCollector.thinned 1 1
  observations actual := (uniformLaw Player).bind (draw table actual)
  observations_authentic := by
    intro actual seen h
    obtain ⟨i, _, h⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    cases b
    · exact List.Subset.refl _
    · intro e hit; exact (List.mem_filter.mp hit).1

private theorem omit_violation (actual : List (CountEvidence graph)) (i j : Player)
    (bad : actual ∈ countViolation i) : withoutSender j actual ∈ countViolation i ↔ i ≠ j := by
  constructor
  · rintro ⟨e, hit, rfl, _⟩
    exact of_decide_eq_true (List.mem_filter.mp hit).2
  · rintro different
    obtain ⟨e, hit, rfl, forbidden⟩ := bad
    exact ⟨e, List.mem_filter.mpr ⟨hit, decide_eq_true different⟩, rfl, forbidden⟩

private theorem observed (table : PayoffTable) (actual : List (CountEvidence graph)) (i : Player)
    (bad : actual ∈ countViolation i) :
    (((collector table).observations actual).toOuterMeasure (countViolation i)).toReal =
      1 - (table (trafficBits actual) i).val / 4 := by
  classical
  change (((uniformLaw Player).bind _).toOuterMeasure _).toReal = _
  rw [toReal_toOuterMeasure_bind]
  have draw_mass (j : Player) :
      ((draw table actual j).toOuterMeasure (countViolation i)).toReal =
        if i = j then 1 - (table (trafficBits actual) i).val else 1 := by
    rw [draw, PMF.toOuterMeasure_map_apply, ← expect_indicator, lottery_mean]
    by_cases eq : i = j
    · subst j; simp [omit_violation actual i i bad, bad]
    · simp [eq, omit_violation actual i j bad, bad]
  simp_rw [draw_mass]
  rw [expect_eq_sum]
  have card : Fintype.card Player = 4 := by decide
  have all : (Finset.univ : Finset Player) = {first, second, productCheck, equalityCheck} := by
    decide
  simp only [toReal_uniformDistribution_apply, card, all]
  cases i <;> norm_num <;> ring

private theorem delivered (table : PayoffTable) (seen : List (CountEvidence graph)) :
    ((collector table).reports seen).map (EvidenceReport.deliveredEvidence 1) = PMF.pure seen :=
  (EvidenceCollector.thinned_delivered_distribution 1 1 seen).trans (mix_one ..)

theorem coverage (table : PayoffTable) :
    CountEvidenceCoverage (collector table) (fun _ => 3 / 4) (fun _ => 1) := by
  intro actual i bad
  constructor
  · rw [observed table actual i bad]
    linarith [(table (trafficBits actual) i).2.2]
  · intro seen _ member
    have mass := congrArg (fun law : PMF (List (CountEvidence graph)) =>
      (law.toOuterMeasure (countViolation i)).toReal) (delivered table seen)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply] at mass
    change 1 ≤ (((collector table).reports seen).toOuterMeasure
      (EvidenceReport.deliveredEvidence 1 ⁻¹' countViolation i)).toReal
    simpa [member] using mass.ge

def spec (table : PayoffTable) := specification (collector table) (fun _ => 3 / 4) (fun _ => 1)
  (fun _ => by norm_num) (fun _ => zero_le_one) (coverage table)

private theorem collected (table : PayoffTable) (actual : List (CountEvidence graph)) :
    (collector table).sample actual = (collector table).observations actual := by
  change ((collector table).observations actual).bind (fun seen =>
    ((collector table).reports seen).map (EvidenceReport.deliveredEvidence 1)) = _
  simp only [delivered, PMF.bind_pure]

private theorem payoff (table : PayoffTable) (i : Player) (state : app.ProtocolState)
    (witness : ∃ r ∈ app.stateTraffic state, r.envelope.sender = i ∧
      r.envelope.payload.packet = marker i) :
    (spec table).game.payoff i state = (table (trafficBits ((app.stateTraffic state).map
      (countEvidence deadlines leaks (app.stateTraffic state)))) i).val / 4 - 1 := by
  obtain ⟨r, hit, sender, packet⟩ := witness
  have bad : ((app.stateTraffic state).map (countEvidence deadlines leaks (app.stateTraffic state)))
      ∈ countViolation i := ⟨_, List.mem_map_of_mem hit, sender, marker_forbidden _ _ i packet⟩
  have base := disqualificationBase_mem_Icc setup deadlines (fun _ => ()) (fun _ _ => 0)
      (fun _ => 0)
    leaks (fun _ => 0) (fun _ => 0) state (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) i
  simp only [min_self, max_self, Set.mem_Icc] at base
  change disqualificationBase _ _ _ _ _ _ state i - _ * 1 = _
  rw [le_antisymm base.2 base.1, mul_one]
  change 0 - (((countAudit deadlines leaks (collector table).sample (app.stateTraffic state)).map
    (fun verdict => verdict i)) true).toReal = _
  rw [countAudit, ReactiveApplication.sampledTrafficAudit_collection, collected]
  change 0 - (((collector table).observations _).toOuterMeasure (countViolation i)).toReal = _
  rw [observed table _ i bad]
  ring

/-- Every certified completion passes both pure best-response tests for any bounded
table on the four send bits. The deterministic source and ledger activations are fixed. -/
theorem pure_comparisons (table : PayoffTable)
    (compiled : ClientCompilation (spec table) assessment)
    (i : Player) (b : Bool) :
    expect (choices (probability (Function.update compiled.clients i (fixedBit i b))))
      (fun bits => (table bits i).val) ≤
    expect (choices (probability compiled.clients)) (fun bits => (table bits i).val) := by
  have value (p : Player → app.Policy) :
      expect (app.finish (initialDistribution setup) horizon builder p markedControl)
          ((spec table).game.payoff i) =
        (1 / 4) * expect (choices (probability p)) (fun bits => (table bits i).val) - 1 := by
    have law := marked_terminalConfig_law p i ((spec table).game.payoff i)
      (fun bits => (table bits i).val / 4 - 1) (payoff table i)
    rw [marked_bits_law] at law
    have eq := congrArg (fun μ : PMF ℝ => expect μ id) law
    rw [expect_map, expect_map] at eq
    change expect _ _ = expect _ (fun bits => (table bits i).val / 4 - 1) at eq
    refine eq.trans ?_
    rw [expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_constant ..),
      expect_constant]
    simp only [div_eq_inv_mul, mul_one, expect_const_mul]
  have best := marked_best_response compiled i b
  rw [value, value] at best
  linarith

end PayoffTable
end Vegas.Examples.OffPathAudit
