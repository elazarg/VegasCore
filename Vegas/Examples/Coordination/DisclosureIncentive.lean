module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.CertifiedBinding
public import Vegas.Examples.OddsEvens.UnauditedNash
public import Interaction.ReactiveMenuRationality

@[expose] public section

/-! # Disclosure incentives on the periodic venue ledger -/

noncomputable section
namespace Vegas.Examples.CoordinationService
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Protocol GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "wire" => OddsEvensService.scheduler
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" => ReactiveApplication.ResponseMenu.information (raw) initial horizon wire
local notation "base" => exclusionBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- The mixed venue clients form an unaudited Nash equilibrium against every physical
packet policy, including policies that disclose certificates. -/
theorem compiled_unaudited_nash :
    let service := OddsEvensRaw.physicalService
    let admission := CommitmentInterface.values program
    IsεNash service.physicalGame (base) 0 (service.physicalClients admission horizon
      (setup.intendedSourceProfile admission assessment.strategy)) := by
  have equilibrium := source_sequential.isNash
  rw [isNash_iff_isεNash_zero] at equilibrium
  exact OddsEvensRaw.physicalService.intended_unaudited_physicalNash (fun _ => ()) utility
    wellFormed specification.exitBelow assessment.strategy horizon 0 equilibrium

theorem native_payment_mem (s : app.ProtocolState) (who : Bool) : base s who ∈ Set.Icc 0 20 := by
  have read := OddsEvensRaw.physicalService.zeroExit_eq_readout (fun _ => ()) utility s who
  change base s who = (sourceReadout setup rt leaks s).elim 0
    (fun t => exclusionTerminalUtility setup (fun _ => ()) utility (fun _ => 0) t who) at read
  rw [read]
  cases sourceReadout setup rt leaks s with
  | none => norm_num
  | some t =>
    by_cases stopped : who ∈ t.defaulted
    · rw [Option.elim_some, exclusionTerminalUtility_of_defaulted setup (fun _ => ())
        utility (fun _ => 0) stopped]
      exact ⟨le_rfl, by norm_num⟩
    · rw [Option.elim_some, exclusionTerminalUtility_of_not_defaulted setup (fun _ => ())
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
    by_cases eq : i = even
    · subst i
      simpa only [background, Function.update_self] using admitted
    · simpa only [background, Function.update_of_ne eq] using
        (raw).decodeProfile_admissible initial horizon wire profile i
  let selected := (raw).restrictPolicy initial horizon wire even (plays even)
  let updated := Profile.update (sig := (model).behavioralSignature) profile even selected
  have restriction :
      (fun i => (raw).restrictPolicy initial horizon wire i (plays i)) = updated := by
    funext i
    by_cases eq : i = even
    · subst i
      exact (Profile.update_same (sig := (model).behavioralSignature) ..).symm
    · have same : plays i = p i := by
        funext past view
        simp only [plays, discloseAtFirst, eq, false_and, ↓reduceIte, background,
          Function.update_of_ne eq]
      rw [same, show updated i = profile i from Profile.update_of_ne _ _ eq]
      exact (raw).restrict_decode_embedPolicy initial horizon wire i (profile i)
  have physical := (raw).run_restrict_eq_roundsFrom initial horizon wire plays
    (disclose_admitted true background covered)
  change ((raw).run initial horizon wire _).map (fun h => h.state) = _ at physical
  rw [restriction] at physical
  have projected := congrArg (fun law : PMF app.ProtocolState => expect law (net · even)) physical
  simp only [expect_map, Function.comp_def] at projected
  let game := (model).toBehavioralGameForm (2 * horizon + 1)
  have : Finite game.sig.Outcome := (raw).finite_history initial horizon wire
  change IsεNash game _ 0 profile at nash
  have best := (isεNash_iff_expect_le_of_finite _).1 nash even selected
  rw [add_zero] at best
  change expect ((raw).run initial horizon wire updated) (fun h => net h.state even) ≤ _ at best
  rw [projected] at best
  have amount : expect run (fun e => net (app.finished e) even) =
      expect run (fun e => base (app.finished e) even) - deposit even / 4 := by
    let gross := fun e => base (app.finished e) even
    calc
      _ = expect run (fun e => gross e - deposit even / 4) := by
        apply expect_congr_on_support
        intro e visited
        change gross e - _ * deposit even = _
        rw [disclosure_terminal_charge true background e visited]
        ring
      _ = _ := by
        rw [expect_sub (payoffIntegrable_of_bounded run gross (C := 20) fun e =>
          (abs_of_nonneg (native_payment_mem ..).1).trans_le (native_payment_mem ..).2)
          (payoffIntegrable_constant ..),
          expect_constant]
  change expect run (fun e => net (app.finished e) even) ≤ _ at best
  rw [amount] at best
  exact sub_le_iff_le_add.mp best

private theorem net_le_readout (deposit : Player → ℝ) (funded : 0 ≤ deposit even)
    (s : app.ProtocolState) :
    TerminalAudit.utility (base) app.stateTraffic (audit) deposit s even ≤
      (sourceReadout setup rt leaks s).elim 0 (fun t =>
        utility (setup.parameterOutcome (fun _ => ()) t) even) := by
  apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  have read := OddsEvensRaw.physicalService.zeroExit_eq_readout (fun _ => ()) utility s even
  change base s even = (sourceReadout setup rt leaks s).elim 0
    (fun t => exclusionTerminalUtility setup (fun _ => ()) utility (fun _ => 0) t even) at read
  rw [read]
  cases sourceReadout setup rt leaks s with
  | none => rfl
  | some t =>
    simp only [Option.elim_some]
    by_cases stop : even ∈ t.defaulted
    · rw [exclusionTerminalUtility_of_defaulted setup (fun _ => ()) utility (fun _ => 0) stop]
      exact (bounds_utility _ even).1
    · exact (exclusionTerminalUtility_of_not_defaulted setup (fun _ => ()) utility
        (fun _ => 0) stop).le

/-- Matching the selected typed outcome caps the sender's net equilibrium payoff even if
the runtime incurs audit charges on path. -/
theorem preserving_sender_payoff_le (deposit : Player → ℝ) (funded : 0 ≤ deposit even)
    (profile : Profile (model).behavioralSignature)
    (preserves : ((raw).run initial horizon wire profile).map
      (fun h => sourceReadout setup rt leaks h.state) =
      (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state)) :
    expect ((raw).run initial horizon wire profile) (fun h =>
      TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state even) ≤ 7 / 2 := by
  let f := fun c : Option (Config Player simpleExpr program.terminalCtx) =>
    c.elim 0 (fun t => utility (setup.parameterOutcome (fun _ => ()) t) even)
  have mean := congrArg (fun law => expect law f) preserves
  simp only [expect_map, Function.comp_def] at mean
  let : Finite ((raw).protocol initial horizon wire).History := (raw).finite_history ..
  exact (expect_mono (fun h _ => net_le_readout deposit funded h.state)
    (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)).trans_eq
      (mean.trans (intended_expected_payoff even))

/-- In any raw Nash profile reproducing the intended typed readout, the certified-opera
deviation can yield gross proceeds of sixteen or more with probability at most
(7/2 + deposit/4)/16. Gross proceeds include the survivor's payment of twenty. -/
theorem disclosure_high_payment_probability (deposit : Player → ℝ)
    (profile : Profile (model).behavioralSignature)
    (nash : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h who => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state who)
      0 profile)
    (funded : 0 ≤ deposit even)
    (preserves : ((raw).run initial horizon wire profile).map
      (fun h => sourceReadout setup rt leaks h.state) =
      (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state))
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
      (abs_of_nonneg (native_payment_mem ..).1).trans_le (native_payment_mem ..).2)
    (fun e _ => (native_payment_mem ..).1)
  have intended := preserving_sender_payoff_le deposit funded profile preserves
  exact mass.trans (div_le_div_of_nonneg_right
    (cap.trans (add_le_add_left intended _)) (by norm_num))

/-- If the certified opera continuation secures at least sixteen on every supported
execution, preserving the selected outcome requires a nominal sender deposit of fifty. -/
theorem deposit_ge_of_sure_opera_payment (deposit : Player → ℝ)
    (profile : Profile (model).behavioralSignature)
    (nash : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h who => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state who)
      0 profile)
    (funded : 0 ≤ deposit even)
    (preserves : ((raw).run initial horizon wire profile).map
      (fun h => sourceReadout setup rt leaks h.state) =
      (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state))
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
      (abs_of_nonneg (native_payment_mem ..).1).trans_le (native_payment_mem ..).2)
  rw [expect_constant] at lower
  linarith

end Vegas.Examples.CoordinationService
