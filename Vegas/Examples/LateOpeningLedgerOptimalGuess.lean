module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerReceiverPrivacy
public import Vegas.Examples.LateOpeningLedgerPosteriorBound

@[expose] public section

/-! # Optimal receiver answers at off-path late receipt records -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private def score (label : Fin 3) : PublicationResult Answer → ℝ
  | .failure => 0
  | .success ans =>
    if ans.val = 0 then 2 / 5 else if ans.val = (label.val : Int) + 1 then 1 else 0

private theorem bounded (l : Fin 3) (x : PublicationResult Answer) :
    0 ≤ score l x ∧ score l x ≤ 1 := by
  cases x with
  | failure => norm_num [score]
  | success ans => simp only [score]; split <;> first | (solve | norm_num) | split <;> norm_num

private theorem score_upper (q : Chance) (bit : Bool) (representative : Fin 3) (slot : Fin 2)
    (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit representative (slot == 0)],
      (afterExpiry bit representative slot true).observe app bob))
    (h : (model q).InformationHistory bob site.1) (players : Player → app.Policy)
    (s : app.ProtocolState)
    (reached : s ∈ (app.finish initial horizon (scheduler q) players h.1.state).support)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit bob) :
    payoff reward forfeit deposit s bob ≤ score (stateLabel h.1.state) (publicAnswer s) := by
  obtain ⟨before, _, view, _, atSite, finish⟩ :=
    receiver_history_origin q bit representative slot true site info h
  rw [finish] at reached
  obtain ⟨final, visited, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
  unfold payoff TerminalAudit.utility
  apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  change (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ ≤ _
  cases read : sourceReadout setup deadlines leaks (app.finished final) with
  | none => exact (bounded ..).1
  | some source =>
    apply le_trans (sub_le_self _ (mul_nonneg penalty (Nat.cast_nonneg _)))
    have opened := terminal_publication q before bit representative slot view players 15 final
      visited source read
    have label := terminal_label q players 15 before final visited source read
    rw [publicAnswer_of_decode final source read, atSite]
    change grossUtility reward (setup.parameterOutcome parameter source) bob ≤
      score (executionLabel before) (bobResult (publicOutcome program source))
    change aliceResult (setup.parameterOutcome parameter source).2 = .success bit at opened
    unfold grossUtility
    change _ ≤ score (executionLabel before) (bobResult (setup.parameterOutcome parameter source).2)
    cases r : bobResult (setup.parameterOutcome parameter source).2 with
    | failure => rfl
    | success ans =>
      simp only [show bob ≠ alice by decide, ↓reduceIte, opened, PublicationResult.isSuccess, label]
      rfl

private theorem score_of_guess (labels : PMF (Fin 3)) (i : Fin 3) (ans : Answer)
    (named : ans.val = (i.val : Int) + 1) :
    expect labels (fun l => score l (.success ans)) = (labels i).toReal := by
  have point (l : Fin 3) : score l (.success ans) = (if i = l then 1 else 0) := by
    have pos : 0 < (i.val : Int) + 1 := by omega
    simp only [score, named, ite_eq_right (by omega : (i.val : Int) + 1 ≠ 0)]
    congr 1
    exact propext ⟨fun eq => Fin.ext (by omega), fun eq => by rw [eq]⟩
  simp only [point, expect_ite_eq, mul_one]

/-- A label more likely than Safe's reward excludes Safe, forfeiture, and both bit
guesses at *every* compatible history. Only posterior-maximizing label guesses occur. -/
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
  classical
  intro labels
  let plays := menu.decodeProfile initial horizon (scheduler q) a.strategy
  let runs := fun k : (model q).InformationHistory bob site.1 =>
    app.finish initial horizon (scheduler q) plays k.1.state
  let replies := (runs h).map publicAnswer
  let belief := a.belief bob site
  let tag := fun k : (model q).InformationHistory bob site.1 => stateLabel k.1.state
  let value := fun z => payoff reward forfeit deposit z bob
  let mean := fun ans => expect labels (fun l => score l ans)
  obtain ⟨i, _, max⟩ := Finset.exists_max_image Finset.univ
    (fun l : Fin 3 => (labels l).toReal) Finset.univ_nonempty
  have top (j) : (labels j).toReal ≤ (labels i).toReal := max j (Finset.mem_univ _)
  obtain ⟨j, high⟩ := likely
  have beats : 2 / 5 < (labels i).toReal := high.trans_le (top j)
  have lower := equilibrium_success_value_ge_label q bit representative slot reward forfeit deposit
    a equilibrium site info i
  change (labels i).toReal ≤ expect (belief.bind runs) value at lower
  have good : PayoffIntegrable (belief.bind runs) value := by
    by_contra bad
    rw [expect_of_not_payoffIntegrable bad] at lower
    linarith
  let joint := bindPairLaw belief runs
  have integrable := (payoffIntegrable_map_iff Prod.snd joint value).mp
    (by rwa [bindPairLaw_map_snd])
  let gross := fun pair : (model q).InformationHistory bob site.1 × app.ProtocolState =>
    score (tag pair.1) (publicAnswer pair.2)
  have limit (u : (model q).InformationHistory bob site.1 × app.ProtocolState) : |gross u| ≤ 1 :=
    (abs_of_nonneg (bounded ..).1).trans_le (bounded ..).2
  have comparison : expect (belief.bind runs) value ≤ expect joint gross := by
    rw [← bindPairLaw_map_snd, expect_map]
    apply expect_mono _ integrable (payoffIntegrable_of_bounded _ _ limit)
    rintro ⟨k, z⟩ member
    obtain ⟨k', _, mapped⟩ := (PMF.mem_support_bind_iff ..).mp member
    obtain ⟨z', member', eq⟩ := (PMF.mem_support_map_iff ..).mp mapped
    cases eq
    exact score_upper q bit representative slot site info k plays z member' reward forfeit
      deposit penalty funded
  have factor : expect joint gross = expect replies mean := by
    rw [show joint = belief.bind (fun k => (runs k).map fun z => (k, z)) from rfl,
      expect_bind_tower_bounded _ _ _ limit]
    simp only [expect_map, Function.comp_def, gross]
    have replace (k) : expect (runs k) (fun z => score (tag k) (publicAnswer z)) =
        expect replies (score (tag k)) := by
      change expect (runs k) (score (tag k) ∘ publicAnswer) = _
      rw [← expect_map]
      exact congrArg (fun law => expect law (score (tag k)))
        (receipt_answer_law_eq q plays bit representative slot true site info k h)
    simp only [replace]
    change expect belief (fun k => expect replies (score (tag k))) = _
    calc
      _ = expect labels (fun l => expect replies (score l)) :=
        (expect_map tag belief (fun l => expect replies (score l))).symm
      _ = _ := expect_comm labels replies score (payoffIntegrable_of_bounded _ _
        (fun pair => (abs_of_nonneg (bounded ..).1).trans_le (bounded ..).2))
  have analyze (x : PublicationResult Answer) :
      (∃ actual l, x = .success actual ∧ actual.val = ((l : Fin 3).val : Int) + 1 ∧
        mean x = (labels l).toReal) ∨ mean x ≤ 2 / 5 := by
    cases x with
    | failure => right; norm_num [mean, score, expect_constant]
    | success ans =>
      by_cases named : ∃ l : Fin 3, ans.val = (l.val : Int) + 1
      · obtain ⟨l, eq⟩ := named
        exact Or.inl ⟨ans, l, rfl, eq, score_of_guess labels l ans eq⟩
      · right
        apply expect_le_const labels _ (payoffIntegrable_of_finite ..)
        intro l _
        simp only [score, ite_eq_right (fun eq => named ⟨l, eq⟩)]
        split <;> norm_num
  have ceiling (x) (_ : x ∈ replies.support) : mean x ≤ (labels i).toReal := by
    rcases analyze x with ⟨_, l, _, _, eq⟩ | small
    · exact eq.trans_le (top l)
    · exact small.trans beats.le
  have intMean : PayoffIntegrable replies mean := payoffIntegrable_of_bounded _ _ (C := 1)
    (fun x => expect_abs_le_of_bounded (by norm_num) (fun l =>
      (abs_of_nonneg (bounded l x).1).trans_le (bounded l x).2))
  have eq := expect_eq_const_of_le_on_support replies mean _ intMean ceiling
    ((expect_le_const _ _ intMean _ ceiling).antisymm (lower.trans (comparison.trans_eq factor)))
  have chosen := eq (publicAnswer s) ((PMF.mem_support_map_iff ..).2 ⟨s, reached, rfl⟩)
  rcases analyze (publicAnswer s) with ⟨actual, l, ack, named, mass⟩ | impossible
  · exact ⟨actual, l, ack, named, fun k => (top k).trans_eq (chosen.symm.trans mass)⟩
  · linarith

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
