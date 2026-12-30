module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Coordination.CertifiedBinding
public import VegasExamples.OddsEvens.UnauditedNash
public import Vegas.Game.Client.DeviationFunding

@[expose] public section

/-! # Disclosure incentives on the periodic venue ledger -/

noncomputable section
namespace Vegas.Examples.CoordinationLedger
open SourceProgram Ledger Interaction GameTheory GameTheory.Enforcement
  GameTheory.Protocol GameTheory.Math.Probability OddsEvens OddsEvensLedger

local notation "rt" => OddsEvensLedger.deadlines
local notation "wire" => OddsEvensLedger.builder
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" => ReactiveApplication.ResponseMenu.information (raw) initial horizon wire
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceCollector.sample

/-- The mixed venue clients form an unaudited Nash equilibrium against every ledger
packet policy, including policies that disclose certificates. -/
theorem compiled_unaudited_nash :
    let ledger := OddsEvensRaw.unauditedLedger
    let admission := AdmissionRules.values program
    IsεNash ledger.unrestrictedGame (base) 0 (ledger.unrestrictedClients admission horizon
      (setup.abstractSourceProfile admission assessment.strategy)) := by
  have equilibrium := source_sequential.isNash
  rw [isNash_iff_isεNash_zero] at equilibrium
  exact OddsEvensRaw.unauditedLedger.abstract_unaudited_nash (fun _ => ()) utility
    wellFormed specification.disqualifiedPayoff_le assessment.strategy horizon 0 equilibrium

theorem ledger_payout_mem (s : app.ProtocolState) (who : Bool) : base s who ∈ Set.Icc 0 20 := by
  have read := OddsEvensRaw.unauditedLedger.zeroDisqualifiedPayoff_eq_terminalConfig
    (fun _ => ()) utility s who
  change base s who = (sourceConfig? setup rt leaks s).elim 0 (fun t =>
    disqualificationTerminalUtility setup (fun _ => ()) utility (fun _ => 0) t who) at read
  rw [read]
  cases sourceConfig? setup rt leaks s with
  | none => norm_num
  | some t =>
    by_cases stopped : who ∈ t.disqualified
    · rw [Option.elim_some, disqualificationTerminalUtility_of_disqualified setup (fun _ => ())
        utility (fun _ => 0) stopped]
      exact ⟨le_rfl, by norm_num⟩
    · rw [Option.elim_some, disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ())
        utility (fun _ => 0) stopped]
      exact bounds_utility _ who

/-- The sender chooses opera, attaches its certificate, then follows any given admissible
continuation. The receiver uses the assessed policy. All raw Nash profiles cap the
deviating sender's expected gross proceeds at the incumbent's net payoff plus one quarter
of her nominal deposit. -/
theorem disclosure_gross_bound (deposit : Player → ℝ)
    (profile : Profile (model).behavioralSignature)
    (nash : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h who => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state who)
      0 profile)
    (continuation : app.Policy)
    (admitted : (raw).Admissible initial horizon wire even continuation) :
    let p := (raw).decodeProfile initial horizon wire profile
    let background := Function.update p even continuation
    let run := app.roundsFrom initial wire (discloseAtFirst true background) horizon
    expect run (fun e => base (app.finished e) even) ≤
      expect ((raw).run initial horizon wire profile) (fun h =>
        TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state even) +
          deposit even / 4 := by
  intro p background run
  let plays := discloseAtFirst true background
  let net := TerminalAudit.utility (base) app.stateTraffic (audit) deposit
  have covered (i) : (raw).Admissible initial horizon wire i (background i) := by
    by_cases same : i = even
    · subst i; simpa only [background, Function.update_self] using admitted
    · simpa only [background, Function.update_of_ne same] using
        (raw).decodeProfile_admissible initial horizon wire profile i
  have law : Function.update p even (plays even) = plays := by
    funext i past view
    by_cases same : i = even
    · subst i; rw [Function.update_self]
    · simp [plays, discloseAtFirst, same, background]
  let := specification.finiteNature
  have upper := ledger_deviation_gross_le profile audit deposit 0 nash even (plays even)
    (disclose_admitted true background covered even)
  change expect (app.finish initial horizon wire (Function.update p even (plays even)) none) _ ≤
    _ + _ * expect (app.finish initial horizon wire (Function.update p even (plays even)) none) _ +
    0 at upper
  have finish : app.finish initial horizon wire plays none = run.map app.finished := by
    simp only [run, ReactiveApplication.finish, ReactiveApplication.roundsFrom, PMF.map_bind]
    rfl
  rw [law, finish, expect_map, expect_map, add_zero] at upper
  have charged : expect run (fun e => TerminalAudit.charge app.stateTraffic audit
      (app.finished e) even) = 1 / 4 := by
    rw [expect_congr_on_support (fun e member =>
      disclosure_terminal_charge true background e member),
      expect_constant]
  dsimp only [Function.comp_def] at upper
  rw [charged] at upper
  simp only [OddsEvensLedger.initial, application, div_eq_mul_inv, one_mul] at upper ⊢
  exact upper

/-- Matching the selected typed outcome caps the sender's net equilibrium payoff even if
the ledger incurs audit charges on path. -/
theorem preserving_sender_payoff_le (deposit : Player → ℝ) (funded : 0 ≤ deposit even)
    (profile : Profile (model).behavioralSignature)
    (preserves : ((raw).run initial horizon wire profile).map
      (fun h => sourceConfig? setup rt leaks h.state) =
      (setup.abstractModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.terminalConfig? h.state)) :
    expect ((raw).run initial horizon wire profile) (fun h =>
      TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state even) ≤ 7 / 2 := by
  let : Finite ((raw).protocol initial horizon wire).History := (raw).finite_history ..
  have gross := expected_base_eq_of_source_law (parameter := fun _ => ())
    (utility := utility) (disqualifiedPayoff := fun _ => 0) wellFormed assessment profile preserves
      even
  refine (expect_mono (fun h _ => ?_) (payoffIntegrable_of_finite ..)
    (payoffIntegrable_of_finite ..)).trans_eq (gross.trans (abstract_expected_payoff even))
  exact sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc ..).1 funded)

/-- In any raw Nash profile reproducing the abstract terminal configuration, the certified-opera
deviation can yield gross proceeds of sixteen or more with probability at most
(7/2 + deposit/4)/16. Gross proceeds include the survivor's payout of twenty. -/
theorem disclosure_high_payment_probability (deposit : Player → ℝ)
    (profile : Profile (model).behavioralSignature)
    (nash : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h who => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state who)
      0 profile)
    (funded : 0 ≤ deposit even)
    (preserves : ((raw).run initial horizon wire profile).map
      (fun h => sourceConfig? setup rt leaks h.state) =
      (setup.abstractModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.terminalConfig? h.state))
    (continuation : app.Policy)
    (admitted : (raw).Admissible initial horizon wire even continuation) :
    let p := (raw).decodeProfile initial horizon wire profile
    let run := app.roundsFrom initial wire
      (discloseAtFirst true (Function.update p even continuation)) horizon
    (run.toOuterMeasure {e | 16 ≤ base (app.finished e) even}).toReal ≤
      (7 / 2 + deposit even / 4) / 16 := by
  intro p run
  have cap := disclosure_gross_bound deposit profile nash continuation admitted
  have mass := markov_inequality run (fun e => base (app.finished e) even)
    (threshold := 16) (by norm_num) (payoffIntegrable_of_bounded _ _ (C := 20) fun e =>
      (abs_of_nonneg (ledger_payout_mem ..).1).trans_le (ledger_payout_mem ..).2)
    (fun e _ => (ledger_payout_mem ..).1)
  have abstract := preserving_sender_payoff_le deposit funded profile preserves
  exact mass.trans (div_le_div_of_nonneg_right
    (cap.trans (add_le_add_left abstract _)) (by norm_num))

/-- If the certified opera continuation secures at least sixteen on every supported
execution, preserving the selected outcome requires a nominal sender deposit of fifty. -/
theorem deposit_ge_of_sure_opera_payment (deposit : Player → ℝ)
    (profile : Profile (model).behavioralSignature)
    (nash : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h who => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state who)
      0 profile)
    (funded : 0 ≤ deposit even)
    (preserves : ((raw).run initial horizon wire profile).map
      (fun h => sourceConfig? setup rt leaks h.state) =
      (setup.abstractModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.terminalConfig? h.state))
    (continuation : app.Policy)
    (admitted : (raw).Admissible initial horizon wire even continuation)
    (sure : let p := (raw).decodeProfile initial horizon wire profile
      let run := app.roundsFrom initial wire
        (discloseAtFirst true (Function.update p even continuation)) horizon
      ∀ e ∈ run.support, 16 ≤ base (app.finished e) even) :
    50 ≤ deposit even := by
  let p := (raw).decodeProfile initial horizon wire profile
  let run := app.roundsFrom initial wire
    (discloseAtFirst true (Function.update p even continuation)) horizon
  have cap := disclosure_gross_bound deposit profile nash continuation admitted
  have incumbent := preserving_sender_payoff_le deposit funded profile preserves
  have upper : expect run (fun e => base (app.finished e) even) ≤ 7 / 2 + deposit even / 4 :=
    cap.trans (add_le_add_left incumbent _)
  dsimp only at sure
  dsimp only [run, p] at upper
  generalize eq : app.roundsFrom initial wire
    (discloseAtFirst true (Function.update ((raw).decodeProfile initial horizon wire profile)
      even continuation)) horizon = law at sure upper
  have lower := expect_mono (μ := law) (f := fun _ => (16 : ℝ))
    (g := fun e => base (app.finished e) even) sure (payoffIntegrable_constant ..)
    (payoffIntegrable_of_bounded _ _ (C := 20) fun e =>
      (abs_of_nonneg (ledger_payout_mem ..).1).trans_le (ledger_payout_mem ..).2)
  rw [expect_constant] at lower
  linarith

end Vegas.Examples.CoordinationLedger
