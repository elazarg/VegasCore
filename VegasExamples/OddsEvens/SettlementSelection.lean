module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.LedgerValue
public import GameTheoryExtensions.Analysis.Protocol.Security.OutcomeSelection

@[expose] public section

/-! # Disqualification-free sequential equilibrium without deposits -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw
open SourceProgram Interaction GameTheory GameTheory.Protocol GameTheory.Math.Probability
  OddsEvens OddsEvensLedger

local notation "rt" => OddsEvensLedger.deadlines
local notation "wire" => OddsEvensLedger.builder
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "ledgerModel" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon wire
local notation "pay" => disqualificationBase setup rt (fun _ => ()) sourceUtility (fun _ => 0) leaks

private theorem paid_publications (s : app.ProtocolState) (floor : ∀ who, 74 ≤ pay s who) :
    ∃ t e o, sourceConfig? setup rt leaks s = some t ∧ t.disqualified = ∅ ∧
      (publicOutcome program t).values.get (.there .here) = .success e ∧
      (publicOutcome program t).values.get .here = .success o ∧
      pay s = fun who => (cash (.success e) (.success o) who : ℝ) := by
  have decoded (who : Bool) := unauditedLedger.zeroDisqualifiedPayoff_eq_terminalConfig
      (fun _ => ())
    sourceUtility s who
  change ∀ who, pay s who = (sourceConfig? setup rt leaks s).elim 0 (fun t =>
    disqualificationTerminalUtility setup (fun _ => ()) sourceUtility (fun _ => 0) t who) at decoded
  cases read : sourceConfig? setup rt leaks s with
  | none =>
    have := floor even
    rw [decoded even, read] at this
    norm_num at this
  | some t =>
    simp only [read, Option.elim_some] at decoded
    have active (who : Bool) : who ∉ t.disqualified := by
      intro stopped
      have lo := floor who
      rw [decoded, disqualificationTerminalUtility_of_disqualified setup (fun _ => ()) sourceUtility
        (fun _ => 0) stopped] at lo
      norm_num at lo
    have cashEq (who : Bool) : pay s who =
        (cash ((publicOutcome program t).values.get (.there .here))
          ((publicOutcome program t).values.get .here) who : ℝ) :=
      (decoded who).trans (disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ())
        sourceUtility (fun _ => 0) (active who))
    generalize he : (publicOutcome program t).values.get (.there .here) = re at cashEq ⊢
    generalize ho : (publicOutcome program t).values.get .here = ro at cashEq ⊢
    cases re with
    | failure =>
      have lo := floor even
      rw [cashEq] at lo
      cases ro <;> norm_num [cash, even, odd] at lo
    | success e =>
      cases ro with
      | failure =>
        have lo := floor odd
        rw [cashEq] at lo
        norm_num [cash, even, odd] at lo
      | success o =>
        exact ⟨t, e, o, rfl, Finset.eq_empty_iff_forall_notMem.mpr active, he, ho, funext cashEq⟩

private def winnerPayout (matched : Bool) (who : Bool) : ℝ :=
  if matched = !who then 126 else 74

private theorem winner_cash (e o who : Bool) :
    (cash (.success e) (.success o) who : ℝ) = winnerPayout (e == o) who := by
  cases e <;> cases o <;> cases who <;> rfl

private theorem fair_winner {α : Type*} (law : PMF α) (winner : α → Bool)
    (mean : expect law (fun x => winnerPayout (winner x) even) = 100) :
    law.map winner = uniformLaw Bool := by
  let coin := law.map winner
  have avg : expect coin (fun b => winnerPayout b even) = 100 :=
    (expect_map winner law (fun b => winnerPayout b even)).trans mean
  have mass := pmf_weight_tsum_one coin
  rw [tsum_fintype, Fintype.sum_bool] at mass
  rw [expect_eq_sum, Fintype.sum_bool] at avg
  norm_num [winnerPayout, even] at avg
  change coin = _
  apply PMF.ext
  intro bit
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  cases bit <;> norm_num [uniformLaw_apply] <;> linarith

private theorem reference_payouts :
    uniformJointDistribution.map Prod.snd = (uniformLaw Bool).map winnerPayout := by
  let pairs := (uniformLaw Bool).bind fun e => (uniformLaw Bool).map fun o => (e, o)
  let winner := fun pair : Bool × Bool => pair.1 == pair.2
  let read := fun pair : Bool × Bool => (some (bitConfig pair.1 pair.2),
    fun who => (cash (.success pair.1) (.success pair.2) who : ℝ))
  have eq : (Prod.snd ∘ read) = winnerPayout ∘ winner := by
    funext pair who
    exact winner_cash _ _ _
  have avg := uniformJointDistribution_expected_payoff even
  change expect (pairs.map read) _ = _ at avg
  rw [expect_map] at avg
  have fair := fair_winner pairs winner (by
    apply Eq.trans _ avg
    apply expect_congr_on_support
    intro pair _
    exact (winner_cash _ _ _).symm)
  change (pairs.map read).map Prod.snd = _
  rw [PMF.map_comp, eq, ← PMF.map_comp, fair]

/-- At zero deposit some raw sequential equilibrium completes both openings, disqualifies
neither player, and has the exact joint monetary settlement law of the fair clients. -/
theorem exists_fair_settlement_without_disqualification :
    ∃ assessment : (ledgerModel).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon wire)
        ((raw).bounded initial horizon wire).wellFoundedHistories (fun who h => pay h.state who) ∧
      ((raw).run initial horizon wire assessment.strategy).map (fun h => pay h.state) =
        uniformJointDistribution.map Prod.snd ∧
      ∀ h ∈ ((raw).run initial horizon wire assessment.strategy).support,
        ∃ t e o, sourceConfig? setup rt leaks h.state = some t ∧ t.disqualified = ∅ ∧
          (publicOutcome program t).values.get (.there .here) = .success e ∧
          (publicOutcome program t).values.get .here = .success o := by
  classical
  obtain ⟨a, eqm, safe⟩ := (ledgerModel).exists_sequentialEquilibrium_of_secure_conditions
    ((raw).decisionRecall initial horizon wire) (fun _ _ => Classical.arbitrary _)
    ((raw).bounded initial horizon wire) (fun h who => pay h.state who) (fun _ => 100)
    (fun who h => 74 ≤ pay h.state who) (fun h => by
      norm_num
      exact pot_ceiling h.state)
    (fun profile who => ⟨_, unilateral_security profile who⟩)
  let law := (raw).run initial horizon wire a.strategy
  let winner := fun h : ((raw).protocol initial horizon wire).History =>
    decide (pay h.state even = 126)
  have reports (h) (reached : h ∈ law.support) : pay h.state = winnerPayout (winner h) := by
    obtain ⟨_, e, o, _, _, _, _, cashEq⟩ := paid_publications h.state (safe h reached)
    have settle := cashEq.trans (funext (winner_cash e o))
    have signal : winner h = (e == o) := by
      unfold winner
      rw [settle]
      cases e <;> cases o <;> norm_num [winnerPayout, even]
    rw [signal]
    exact settle
  have mean := (raw_sequential_value a eqm).1 even
  have fair := fair_winner law winner ((expect_congr_on_support (fun h hm =>
    (congrFun (reports h hm) even).symm)).trans mean)
  refine ⟨a, eqm, ?_, ?_⟩
  · calc
      _ = law.map (winnerPayout ∘ winner) := map_congr_on_support law reports
      _ = (uniformLaw Bool).map winnerPayout := by rw [← PMF.map_comp, fair]
      _ = _ := reference_payouts.symm
  · intro h reached
    obtain ⟨t, e, o, read, active, aOpens, bOpens, _⟩ :=
      paid_publications h.state (safe h reached)
    exact ⟨t, e, o, read, active, aOpens, bOpens⟩

end Vegas.Examples.OddsEvensRaw
