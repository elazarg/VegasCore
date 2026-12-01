module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiverDecision

@[expose] public section

/-! # The effect of pending observation on the receiver's terminal bit guess -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Math.Probability
  GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

/-- Terminal public answer conditional on a specified native expiry execution. -/
def receiptAnswers (q : Chance) (players : Player → app.Policy) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) (published : Bool) : PMF (PublicationResult Answer) :=
  (app.runRounds (scheduler q) players 15 (afterExpiry bit label slot published)).map
    (publicAnswer ∘ app.finished)

theorem receipt_history (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool)
    (possible : if published then 0 < q.1 else q.1 < 1) :
    ∃ site : (model q).InformationSite bob, site.1 = some ([bobObservationRecord bit label
      (slot == 0)], (afterExpiry bit label slot published).observe app bob) ∧
      ∃ h : (model q).InformationHistory bob site.1, ∀ players,
        (app.finish initial horizon (scheduler q) players h.1.state).map publicAnswer =
          receiptAnswers q players bit label slot published := by
  let e := afterExpiry bit label slot published
  obtain ⟨site, info, h, state⟩ : ∃ site : (model q).InformationSite bob,
      site.1 = some ([bobObservationRecord bit label (slot == 0)], e.observe app bob) ∧
        ∃ h : (model q).InformationHistory bob site.1,
          h.1.state = some ⟨14, some bob, recorded e (.activate bob) e.application⟩ := by
    cases published
    · obtain ⟨idle⟩ := omitted_trace q possible bit label slot
      obtain ⟨site, view, h, state⟩ := receiver_site_at_eleven q _ idle (by change 3 ≠ 1; decide)
      exact ⟨site, view.trans (by rw [expiry_bob_log]), h, state⟩
    · exact successful_publication_history q possible bit label slot
  refine ⟨site, info, h, fun players => ?_⟩
  unfold receiptAnswers
  rw [state, ← PMF.map_comp]
  congr 1
  change _ = (app.runRounds (scheduler q) players 15 e).map app.finished
  have cursor : e.environmentRecall.length = 11 := by cases published <;> fin_cases slot <;> rfl
  have clock : e.application.clock = 3 := by
    rw [show e.application = _ from expiry_physical ..]
    rfl
  rw [ReactiveApplication.runRounds, fixed_round q players e
    (recorded e (.activate bob) e.application) 11 (.activate bob) cursor rfl
    (bob_activation_no_sample e (by omega))]
  rfl

/-- Varying hidden data while keeping the same receipt leaves the public reply law fixed. -/
theorem receipt_answers_eq (q : Chance) (bit other : Bool) (label next : Fin 3) (slot : Fin 2)
    (published : Bool) (possible : if published then 0 < q.1 else q.1 < 1)
    (known : slot = 0 ∨ published = true → bit = other) (players : Player → app.Policy) :
    receiptAnswers q players bit label slot published =
      receiptAnswers q players other next slot published := by
  obtain ⟨site, info, h, law⟩ := receipt_history q bit label slot published possible
  obtain ⟨site', info', k, law'⟩ := receipt_history q other next slot published possible
  have same := receiver_record_eq bit other label next slot published known
  have eq : site = site' := Subtype.ext (info.trans ((congrArg some same).trans info'.symm))
  subst site'
  exact (law players).symm.trans
    ((receipt_answer_law_eq q players bit label slot published site info h k).trans (law' players))

theorem observed_expiry_answer_law (q : Chance) (drops : q.1 < 1)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (bit : Bool) (label : Fin 3) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    receiptAnswers q players bit label 0 false =
      PMF.pure (.success (answerValue (if bit then 5 else 4))) := by
  intro players
  obtain ⟨site, info, h, law⟩ := receipt_history q bit label 0 false drops
  rw [← law players]
  apply pmf_eq_pure_of_support_subset_singleton
  rintro ans present
  obtain ⟨s, member, rfl⟩ := (PMF.mem_support_map_iff ..).1 present
  exact answer_after_observed_expiry q bit label reward forfeit deposit penalty funded
    a equilibrium site info h s member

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
      receiptAnswers q players bit label 0 false = PMF.pure correct ∧
        ((receiptAnswers q players bit label 1 false) correct).toReal ≤ 1 / 2 := by
  classical
  intro players
  let common := receiptAnswers q players false 0 1 false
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
  · exact observed_expiry_answer_law q drops reward forfeit deposit penalty funded
      a equilibrium bit label
  · rw [receipt_answers_eq q bit false label 0 1 false drops (by simp) players]
    exact small

end Vegas.Examples.LateOpeningLedger
