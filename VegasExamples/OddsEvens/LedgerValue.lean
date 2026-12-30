module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.SilentPlay
public import VegasExamples.OddsEvens.Security
public import Vegas.Game.Nash.UnilateralSettlement
public import Interaction.Equilibrium.MenuRationality

@[expose] public section

/-! # The equilibrium value of the unaudited raw Odds–Evens ledger -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw
open SourceProgram Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens OddsEvensLedger

local notation "rt" => OddsEvensLedger.deadlines
local notation "wire" => OddsEvensLedger.builder
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "ledgerModel" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon wire
local notation "pay" => disqualificationBase setup rt (fun _ => ()) sourceUtility (fun _ => 0) leaks
local notation "coins" => sourceBitProfile (uniformLaw Bool) (uniformLaw Bool)

def fairOpeningClients : Bool → app.Policy :=
  compiledClient setup setup.programOrderDependencies (rt).duration leaks
    (fun _ => 2) horizon firstTurnTiming
    (normalizeAttemptProfile program coins)

theorem fairOpening_admitted (who : Bool) :
    (raw).AdmitsPlay initial horizon wire who (fairOpeningClients who) := by
  have covered : OddsEvens.bounds.CoversBindingValues := by
    intro event
    have values := outputValues event
    cases layout : compiled.outputLayout event <;>
      first | trivial | simpa only [layout] using values
  exact rawMenu_admits_compiledClient_of_bindingCount (deadlines := (rt)) (leaks := leaks)
    (bound := fun _ => 2) covered (candidateValues_initial (setup := setup) inputValues)
    candidateCapacity firstTurnTiming _ who

private theorem fairOpening_payouts (who : Bool) (alternative : app.Policy) :
    ∃ profile : BehavioralProfile program, profile who = (coins) who ∧
      (app.roundsFrom initial wire (Function.update fairOpeningClients (!who) alternative)
        horizon).map (fun e => pay (app.finished e)) = (setup.run profile).map
          (disqualificationTerminalUtility setup (fun _ => ()) sourceUtility (fun _ => 0)) := by
  obtain ⟨policy, law⟩ := asyncClientDeviation_settlement setup rt leaks timely
    specification.meets (fun _ => ()) sourceUtility (fun _ => 0) horizon (coins) (!who) alternative
  have honest : (Function.update (coins) (!who) policy) who = (coins) who :=
    Function.update_of_ne (by cases who <;> decide) _ _
  exact ⟨_, honest, law⟩

/-- A single ledger client secures 100 against any packet policy of its opponent. -/
theorem fairOpening_security (who : Bool) (alternative : app.Policy) :
    100 ≤ expect (app.roundsFrom initial wire
      (Function.update fairOpeningClients (!who) alternative) horizon)
      (fun e => pay (app.finished e) who) := by
  obtain ⟨profile, honest, law⟩ := fairOpening_payouts who alternative
  have lower := fair_bit_security _ who honest
  have expected := congrArg (fun dist : PMF (Bool → ℝ) => expect dist (fun value => value who)) law
  simp only [expect_map, Function.comp_def] at expected
  exact lower.trans_eq expected.symm

theorem pot_ceiling (s : app.ProtocolState) : pay s even + pay s odd ≤ 200 := by
  have decoded (who : Bool) := unauditedLedger.zeroDisqualifiedPayoff_eq_terminalConfig
      (fun _ => ())
    sourceUtility s who
  change ∀ who, pay s who = (sourceConfig? setup rt leaks s).elim 0 (fun terminal =>
    disqualificationTerminalUtility setup
      (fun _ => ()) sourceUtility (fun _ => 0) terminal who) at decoded
  rw [decoded, decoded]
  cases read : sourceConfig? setup rt leaks s with
  | none => norm_num
  | some terminal =>
    let outcome := setup.parameterOutcome (fun _ => ()) terminal
    have dominated (who : Bool) :
        disqualificationTerminalUtility setup (fun _ => ()) sourceUtility (fun _ => 0) terminal who
          ≤
          sourceUtility outcome who := by
      by_cases stopped : who ∈ terminal.disqualified
      · rw [disqualificationTerminalUtility_of_disqualified setup (fun _ => ()) sourceUtility
          (fun _ => 0) stopped]
        exact (sourceUtility_bounds outcome who).1
      · exact (disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ()) sourceUtility
          (fun _ => 0) stopped).le
    apply (add_le_add (dominated even) (dominated odd)).trans
    have total : ∀ a b : PublicationResult Bool, cash a b even + cash a b odd ≤ 200 := by decide
    unfold sourceUtility
    exact_mod_cast total (outcome.2.values.get (.there .here)) (outcome.2.values.get .here)

/-- Either player can secure its expected share while keeping its realized payout
at least 74 on every terminal path, against arbitrary raw opponents. -/
theorem unilateral_security (profile : (who : Bool) → (ledgerModel).BehavioralPolicy who)
    (who : Bool) :
    let replacement := (raw).restrictPolicy initial horizon wire who (fairOpeningClients who)
    let updated := Profile.update (sig := (ledgerModel).behavioralSignature) profile who replacement
    let law := (raw).run initial horizon wire updated
    100 ≤ expect law (fun h => pay h.state who) ∧ ∀ h ∈ law.support, 74 ≤ pay h.state who := by
  intro replacement updated law
  let opponent := ((raw).decodeProfile initial horizon wire profile) (!who)
  let players := Function.update fairOpeningClients (!who) opponent
  have allowed (p : Bool) : (raw).AdmitsPlay initial horizon wire p (players p) := by
    by_cases same : p = !who
    · subst p
      simpa only [players, Function.update_self] using
        ((raw).decodeProfile_admissible initial horizon wire profile (!who)).admitsPlay
    · simpa only [players, Function.update_of_ne same] using fairOpening_admitted p
  have agrees : (fun p => (raw).restrictPolicy initial horizon wire p (players p)) = updated := by
    funext p
    by_cases same : p = who
    · subst p
      rw [show players who = fairOpeningClients who from
        Function.update_of_ne (by cases who <;> decide) _ _]
      exact (Profile.update_same (sig := (ledgerModel).behavioralSignature) ..).symm
    · have opposite : p = !who := by cases p <;> cases who <;> simp_all
      subst p
      simp only [players, Function.update_self, updated, Profile.update_of_ne _ _ same]
      exact (raw).restrict_decode_embedPolicy initial horizon wire (!who) (profile (!who))
  have path := (raw).run_restrict_eq_roundsFrom initial horizon wire players allowed
  change ((raw).run initial horizon wire _).map (fun h => h.state) = _ at path
  rw [agrees] at path
  have expected := congrArg (fun law : PMF app.ProtocolState => expect law (pay · who)) path
  simp only [expect_map, Function.comp_def] at expected
  refine ⟨(fairOpening_security who opponent).trans_eq expected.symm, ?_⟩
  obtain ⟨source, honest, payouts⟩ := fairOpening_payouts who opponent
  have mapped := congrArg (PMF.map (pay)) path
  simp only [PMF.map_comp, Function.comp_def] at mapped
  have joint : law.map (fun h => pay h.state) = (setup.run source).map
      (disqualificationTerminalUtility setup (fun _ => ()) sourceUtility (fun _ => 0)) :=
    mapped.trans payouts
  intro h reached
  have present := (PMF.mem_support_map_iff (fun k => pay k.state) law _).2 ⟨h, reached, rfl⟩
  rw [joint] at present
  obtain ⟨terminal, visited, payoffEq⟩ := (PMF.mem_support_map_iff ..).mp present
  exact (fair_bit_minimum source who honest terminal visited).trans_eq (congrFun payoffEq who)

/-- Every raw Nash equilibrium gives each player 100 in expectation. Every supported terminal
history pays out the entire pot, so joint disqualification has zero equilibrium probability. -/
theorem raw_nash_value (profile : (who : Bool) → (ledgerModel).BehavioralPolicy who)
    (nash : IsεNash ((ledgerModel).toBehavioralGameForm (2 * horizon + 1))
      (fun h who => pay h.state who) 0 profile) :
    let law := (raw).run initial horizon wire profile
    (∀ who, expect law (fun h => pay h.state who) = 100) ∧
      ∀ h ∈ law.support, pay h.state even + pay h.state odd = 200 := by
  intro law
  let game := (ledgerModel).toBehavioralGameForm (2 * horizon + 1)
  have : Finite game.sig.Outcome := (raw).finite_history initial horizon wire
  have lower (who : Bool) : 100 ≤ expect law (fun h => pay h.state who) := by
    change IsεNash game _ 0 profile at nash
    have best := (isεNash_iff_expect_le_of_finite _).1 nash who
      ((raw).restrictPolicy initial horizon wire who (fairOpeningClients who))
    rw [add_zero] at best
    exact (unilateral_security profile who).1.trans best
  let pot := fun h : ((raw).protocol initial horizon wire).History => pay h.state even +
    pay h.state odd
  have bounded (h) (_ : h ∈ law.support) : pot h ≤ 200 := pot_ceiling h.state
  have top := expect_le_const law pot (payoffIntegrable_of_finite ..) 200 bounded
  have total : expect law pot = expect law (fun h => pay h.state even) +
      expect law (fun h => pay h.state odd) :=
    expect_add (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
  have e := lower even
  have o := lower odd
  refine ⟨?_,
    expect_eq_const_of_le_on_support law pot 200 (payoffIntegrable_of_finite ..) bounded
      (by linarith)⟩
  intro who
  cases who
  · change expect law (fun h => pay h.state even) = 100
    linarith
  · change expect law (fun h => pay h.state odd) = 100
    linarith

/-- At zero deposit, sequential rationality gives the fair expected payoff to both
players and excludes every terminal history with a shortfall in the total pot. -/
theorem raw_sequential_value (assessment : (ledgerModel).BehavioralAssessment)
    (equilibrium : assessment.IsSequentialEquilibrium ((raw).decisionInformationAntichain
      initial horizon wire) ((raw).bounded initial horizon wire).wellFoundedHistories
      (fun who h => pay h.state who)) :
    let law := (raw).run initial horizon wire assessment.strategy
    (∀ who, expect law (fun h => pay h.state who) = 100) ∧
      ∀ h ∈ law.support, pay h.state even + pay h.state odd = 200 := by
  classical
  let game := (ledgerModel).toBehavioralGameForm (2 * horizon + 1)
  let payoff := fun (h : ((raw).protocol initial horizon wire).History) who => pay h.state who
  let bounded := (raw).bounded initial horizon wire
  have truncated := (assessment.isSequentialEquilibrium_iff_truncated_of_bounded _
    ((raw).decisionInformationAntichain initial horizon wire) bounded.wellFoundedHistories
    bounded (fun who h => payoff h who)).mp equilibrium
  have root := ((assessment.isSequentialEquilibriumFor_iff_nash_and_unreached _
    ((raw).decisionRecall initial horizon wire) bounded payoff).mp truncated).2.1
  exact raw_nash_value _ ((isNash_iff_isεNash_zero game payoff).mp root)

end Vegas.Examples.OddsEvensRaw
