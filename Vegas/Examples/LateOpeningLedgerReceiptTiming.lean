module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerOptimalGuess

@[expose] public section

/-! # The effect of pending observation on the receiver's terminal bit guess -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Math.Probability
  GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

/-- Terminal public answer conditional on a specified native expiry execution. -/
def expiryAnswers (q : Chance) (players : Player → app.Policy) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) : PMF (PublicationResult Answer) :=
  (app.runRounds (scheduler q) players 15 (afterExpiry bit label slot false)).map
    (publicAnswer ∘ app.finished)

private theorem expiry_history (q : Chance) (drops : q.1 < 1) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) :
    ∃ site : (model q).InformationSite bob, site.1 = some ([bobObservationRecord bit label
      (slot == 0)], (afterExpiry bit label slot false).observe app bob) ∧
      ∃ h : (model q).InformationHistory bob site.1, ∀ players,
        (app.finish initial horizon (scheduler q) players h.1.state).map publicAnswer =
          expiryAnswers q players bit label slot := by
  let e := afterExpiry bit label slot false
  obtain ⟨idle⟩ := omitted_trace q drops bit label slot
  obtain ⟨site, viewed, h, state⟩ := receiver_site_at_eleven q e idle (by change 3 ≠ 1; decide)
  refine ⟨site, viewed.trans (by rw [show e.logs bob = _ from expiry_bob_log ..]), h, ?_⟩
  intro players
  have time := command_budget q _ (menu.toRawTrace _ _ _ idle)
  change 15 + e.environmentRecall.length = 26 at time
  unfold expiryAnswers
  rw [state, ← PMF.map_comp]
  congr 1
  change _ = (app.runRounds (scheduler q) players 15 e).map app.finished
  rw [ReactiveApplication.runRounds, fixed_round q players e
    (recorded e (.activate bob) e.application) 11 (.activate bob) (by omega) rfl
    (bob_activation_no_sample e (by change 3 ≠ 1; decide))]
  rfl

/-- After the second late send expires, neither the hidden label nor the bit
affects the distribution of the receiver's final packet answer. -/
theorem unseen_expiry_answers (q : Chance) (drops : q.1 < 1) (players : Player → app.Policy)
    (bit other : Bool) (label next : Fin 3) :
    expiryAnswers q players bit label 1 = expiryAnswers q players other next 1 := by
  obtain ⟨site, info, h, law⟩ := expiry_history q drops bit label 1
  obtain ⟨site', info', k, law'⟩ := expiry_history q drops other next 1
  have same := receiver_record_eq bit other label next 1 false (by simp)
  have eq : site = site' := Subtype.ext (info.trans ((congrArg some same).trans info'.symm))
  subst site'
  exact (law players).symm.trans
    ((receipt_answer_law_eq q players bit label 1 false site info h k).trans (law' players))

/-- Some private bit gains at least one half in probability of a matching terminal
answer when Bob saw the pending opening before expiry. The bit works for all labels. -/
theorem observed_expiry_advantage (q : Chance) (drops : q.1 < 1)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who)) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    ∃ bit : Bool, ∀ label : Fin 3,
      let correct := PublicationResult.success (answerValue (if bit then 5 else 4))
      expiryAnswers q players bit label 0 = PMF.pure correct ∧
        ((expiryAnswers q players bit label 1) correct).toReal ≤ 1 / 2 := by
  classical
  intro players
  let common := expiryAnswers q players false 0 1
  let guess := fun b : Bool => PublicationResult.success (answerValue (if b then 5 else 4))
  have diff : guess false ≠ guess true := by decide
  have total := (pmf_weight_summable common).sum_le_tsum {guess false, guess true}
    (fun _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_pair diff, pmf_weight_tsum_one] at total
  obtain ⟨bit, small⟩ : ∃ b : Bool, (common (guess b)).toReal ≤ 1 / 2 := by
    by_cases small : (common (guess false)).toReal ≤ 1 / 2
    · exact ⟨false, small⟩
    · exact ⟨true, by linarith⟩
  refine ⟨bit, fun label => ⟨?_, ?_⟩⟩
  · obtain ⟨site, info, h, law⟩ := expiry_history q drops bit label 0
    rw [← law players]
    apply pmf_eq_pure_of_support_subset_singleton
    rintro ans present
    obtain ⟨s, member, rfl⟩ := (PMF.mem_support_map_iff ..).1 present
    exact answer_after_observed_expiry q bit label reward forfeit deposit penalty funded
      a equilibrium site info h s member
  · rw [unseen_expiry_answers q drops players bit false label 0]
    exact small

end Vegas.Examples.LateOpeningLedger
