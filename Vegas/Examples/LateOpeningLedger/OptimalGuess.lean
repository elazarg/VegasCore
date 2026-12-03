module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiverDecision

@[expose] public section

/-! # Optimal receiver answers at off-path late receipt records -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private theorem label_reward_expectation (posterior : PMF Parameter) (i : Fin 3)
    (ans : Answer) (named : ans.val = (i.val : Int) + 1) :
    expect posterior (fun d => receiptReward true d (.success ans)) =
      ((posterior.map Prod.snd) i).toReal := by
  calc
    _ = expect (posterior.map Prod.snd) (fun l => if i = l then (1 : ℝ) else 0) := by
      rw [expect_map]
      congr 1
      funext d
      simp only [Function.comp_apply, receiptReward, ↓reduceIte, named,
        ite_eq_right (by omega : (i.val : Int) + 1 ≠ 0)]
      congr 1
      exact propext ⟨fun eq => Fin.ext (by omega), fun eq => by rw [eq]⟩
    _ = _ := by rw [expect_ite_eq, mul_one]

/-- Project the receipt posterior onto labels after a successful opening.
If a label guess beats Safe's reward, every supported reply at each compatible
history guesses a label of maximal posterior probability. -/
theorem optimal_answer_after_success (q : Chance) (bit : Bool) (representative : Fin 3)
    (slot : Fin 2) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit representative (slot == 0)],
      (afterExpiry bit representative slot true).observe app bob))
    (likely : ∃ i, 2 / 5 < (((a.belief bob site).map fun h => stateLabel h.1.state) i).toReal)
    (h : (model q).InformationHistory bob site.1) (s : app.ProtocolState)
    (reached : s ∈ (app.finish initial horizon (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) h.1.state).support) :
    let labels := (a.belief bob site).map fun k => stateLabel k.1.state
    ∃ ans i, publicAnswer s = .success ans ∧ ans.val = ((i : Fin 3).val : Int) + 1 ∧
      ∀ j, (labels j).toReal ≤ (labels i).toReal := by
  intro labels
  let posterior := (a.belief bob site).map fun h => stateParameter h.1.state
  have labelsEq : posterior.map Prod.snd = labels := by
    dsimp only [posterior, labels]
    rw [PMF.map_comp]
    congr 1
    funext h
    change (stateParameter h.1.state).2 = stateLabel h.1.state
    cases h.1.state <;> rfl
  have value (i : Fin 3) (ans : Answer) (named : ans.val = (i.val : Int) + 1) :
      expect posterior (fun d => receiptReward true d (.success ans)) = (labels i).toReal := by
    rw [label_reward_expectation posterior i ans named, labelsEq]
  let namedAnswer (i : Fin 3) : Fin 6 := ⟨i.val + 1, by have := i.isLt; omega⟩
  have identifies (i : Fin 3) : (answerValue (namedAnswer i)).val = (i.val : Int) + 1 := by
    change ((i.val + 1 : Nat) : Int) = _
    omega
  have best := equilibrium_receipt_best_reply q bit representative slot true reward forfeit
    deposit penalty funded a equilibrium site info h s reached
  change ∀ x : Fin 6,
    expect posterior (fun d => receiptReward true d (.success (answerValue x))) ≤
      expect posterior (fun d => receiptReward true d (publicAnswer s)) at best
  obtain ⟨x, published, range⟩ := best_reply_shape posterior true (publicAnswer s) best
  change x.val < 4 at range
  have nonzero : x.val ≠ 0 := by
    intro zero
    obtain ⟨better, more⟩ := likely
    change 2 / 5 < (labels better).toReal at more
    have dominates := best (namedAnswer better)
    rw [value better _ (identifies better), published] at dominates
    have zeroAnswer : (answerValue x).val = 0 := by
      change (x.val : Int) = 0
      omega
    simp only [receiptReward, ↓reduceIte, zeroAnswer, expect_constant] at dominates
    linarith
  let guessed : Fin 3 := ⟨x.val - 1, by omega⟩
  have read : (answerValue x).val = (guessed.val : Int) + 1 := by
    change (x.val : Int) = ((x.val - 1 : ℕ) : Int) + 1
    omega
  refine ⟨answerValue x, guessed, published, read, fun other => ?_⟩
  have dominates := best (namedAnswer other)
  rw [value other _ (identifies other), published, value guessed _ read] at dominates
  exact dominates

/-- Observing a certified bit and its subsequent expiry determines the receiver's
terminal publication, including at compatible histories outside the posterior support. -/
theorem answer_after_observed_expiry (q : Chance) (bit : Bool) (label : Fin 3)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit label true],
      (afterExpiry bit label 0 false).observe app bob))
    (h : (model q).InformationHistory bob site.1) (s : app.ProtocolState)
    (reached : s ∈ (app.finish initial horizon (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) h.1.state).support) :
    publicAnswer s = .success (answerValue (if bit then 5 else 4)) := by
  let plays := menu.decodeProfile initial horizon (scheduler q) a.strategy
  let runs := fun k : (model q).InformationHistory bob site.1 =>
    app.finish initial horizon (scheduler q) plays k.1.state
  obtain ⟨anchor, positive⟩ := (a.belief bob site).support_nonempty
  have transfer : publicAnswer s ∈ ((runs anchor).map publicAnswer).support := by
    rw [show (runs anchor).map publicAnswer = (runs h).map publicAnswer from
      receipt_answer_law_eq q plays bit label 0 false site info anchor h]
    exact (PMF.mem_support_map_iff ..).2 ⟨s, reached, rfl⟩
  obtain ⟨z, supported, eq⟩ := (PMF.mem_support_map_iff ..).1 transfer
  have joint := (PMF.mem_support_bind_iff (a.belief bob site) runs z).2
    ⟨anchor, positive, supported⟩
  obtain ⟨_, source, read, guess⟩ := equilibrium_observed_expiry_reply q bit label reward
    forfeit deposit penalty funded a equilibrium site info z joint
  obtain ⟨before, _, _, _, _, finish⟩ :=
    receiver_history_origin q bit label 0 false site info anchor
  change z ∈ (app.finish initial horizon (scheduler q) plays anchor.1.state).support at supported
  rw [finish] at supported
  obtain ⟨final, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 supported
  exact eq.symm.trans ((publicAnswer_of_decode final source read).trans guess)

end Vegas.Examples.LateOpeningLedger
