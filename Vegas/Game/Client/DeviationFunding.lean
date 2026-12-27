module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.UtilityComparison
public import Interaction.Equilibrium.MenuRationality
public import Vegas.Game.Client.Specification

@[expose] public section

/-! # Necessary audit funding against whole ledger deviations -/

noncomputable section
namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) Initial horizon builder

local notation "base" => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
  leaks
local notation "sourceRun" => setup.abstractModel.runBehavioral

/-- Reproducing the source's complete typed outcome distribution fixes the
incumbent's expected gross payoff, including for utilities of the initial draw.
Charges on equilibrium paths are accounted for separately. -/
theorem expected_base_eq_of_source_law (formed : setup.WellFormed)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (profile : Profile (model).behavioralSignature)
    (preserves : ((raw).run Initial horizon builder profile).map
      (fun h => sourceReadout setup deadlines leaks h.state) =
      (sourceRun abstract.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.protocolReadout h.state)) (who : Player) :
    expect ((raw).run Initial horizon builder profile) (fun h => base h.state who) =
      expect (sourceRun abstract.strategy (instructionCount setup.program + 1))
        (fun h => (setup.protocolReadout h.state).elim 0
          (fun t => utility (setup.parameterOutcome parameter t) who)) := by
  let read := fun s => sourceReadout setup deadlines leaks s
  let val := fun o => disqualificationReadoutUtility setup parameter utility disqualifiedPayoff o
      who
  have projected := congrArg (fun law => expect law val) preserves
  simp only [expect_map, Function.comp_def] at projected
  refine Eq.trans (expect_congr_on_support ?_) (projected.trans (expect_congr_on_support ?_))
  · intro h reached
    have image : read h.state ∈ (((raw).run Initial horizon builder profile).map
        (fun j => sourceReadout setup deadlines leaks j.state)).support :=
      (PMF.mem_support_map_iff ..).2 ⟨h, reached, rfl⟩
    rw [preserves] at image
    obtain ⟨j, source, same⟩ := (PMF.mem_support_map_iff ..).1 image
    rw [← setup.abstractModel.runBehavioralTerminalFrom_initHistory
      setup.abstract_bounded.wellFoundedHistories _ setup.abstract_bounded] at source
    have stopped := setup.abstractModel.runBehavioralTerminalFrom_support_terminal _ _ _ j source
    obtain ⟨t, actual⟩ := setup.exists_protocolReadout_of_terminal
      (AdmissionRules.values setup.program) stopped
    exact disqualificationBase_eq_readout_of_readout setup deadlines parameter utility
      disqualifiedPayoff
      leaks h.state t (same.symm.trans actual) who
  · intro h _
    cases readout : setup.protocolReadout h.state with
    | none => rfl
    | some t =>
      exact disqualificationTerminalUtility_of_not_disqualified setup parameter utility
        disqualifiedPayoff
        (setup.not_disqualified_of_regularState (setup.regularState_trace formed h.trace)
          who readout)

omit [Fintype Player] in
private theorem expected_audited_payoff {Outcome : Type} [Finite Outcome]
    (law : PMF Outcome) (state : Outcome → (app).ProtocolState)
    (audit : List (app).TrafficRecord → PMF (Player → Bool)) (deposit : Player → ℝ) (who : Player) :
    expect law (fun h =>
      TerminalAudit.utility (base) (app).stateTraffic audit deposit (state h) who) =
      expect law (fun h => base (state h) who) - deposit who *
        expect law (fun h => TerminalAudit.charge (app).stateTraffic audit (state h) who) := by
  simp only [TerminalAudit.utility, mul_comm _ (deposit who)]
  rw [expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..),
    expect_const_mul]

/-- Root optimality bounds the gross payoff of every admissible ledger replacement
by the incumbent net payoff plus the replacement's expected charge of the audit and Nash error. -/
theorem ledger_deviation_gross_le [(app).FiniteNature Initial builder]
    (profile : Profile (model).behavioralSignature)
    (audit : List (app).TrafficRecord → PMF (Player → Bool)) (deposit : Player → ℝ) (error : ℝ)
    (optimal : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h i => TerminalAudit.utility (base) (app).stateTraffic audit deposit h.state i)
      error profile)
    (who : Player) (alternative : (app).Policy)
    (admitted : (raw).Admissible Initial horizon builder who alternative) :
    let players := (raw).decodeProfile Initial horizon builder profile
    let deviating := (app).finish Initial horizon builder
      (Function.update players who alternative) none
    expect deviating (fun s => base s who) ≤
      expect ((raw).run Initial horizon builder profile) (fun h =>
        TerminalAudit.utility (base) (app).stateTraffic audit deposit h.state who) +
      deposit who * expect deviating
        (fun s => TerminalAudit.charge (app).stateTraffic audit s who) + error := by
  intro players deviating
  let game := (model).toBehavioralGameForm (2 * horizon + 1)
  let : Finite game.sig.Outcome := (raw).finite_history Initial horizon builder
  let alt := (raw).restrictPolicy Initial horizon builder who alternative
  let updated := Profile.update (sig := (model).behavioralSignature) profile who alt
  have compared := (isεNash_iff_expect_le_of_finite _).mp optimal who alt
  have onLedger := (raw).run_deviation_eq_finish Initial horizon builder profile players
    ((raw).decodeProfile_admissible Initial horizon builder profile)
    (fun _ i => congrFun ((raw).restrict_decode_embedPolicy Initial horizon builder i
      (profile i)) _) who alternative admitted
    ((raw).protocol Initial horizon builder).initHistory
  change (((raw).run Initial horizon builder updated).map History.state) = deviating at onLedger
  change expect ((raw).run Initial horizon builder updated) _ ≤
    expect ((raw).run Initial horizon builder profile) _ + error at compared
  rw [← onLedger, expect_map, expect_map]
  simp only [Function.comp_def]
  rw [expected_audited_payoff] at compared
  linarith

/-- For every admissible ledger deviation, its gain over the selected source
payoff is bounded by the extra expected audit probability times the candidate
deposit, plus the allowed root Nash error. Both audit probabilities use the
actual ledger histories. -/
theorem ledger_deviation_gain_le_audit [(app).FiniteNature Initial builder]
    (formed : setup.WellFormed) (abstract : setup.abstractModel.BehavioralAssessment)
    (profile : Profile (model).behavioralSignature)
    (audit : List (app).TrafficRecord → PMF (Player → Bool)) (deposit : Player → ℝ) (error : ℝ)
    (optimal : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h i => TerminalAudit.utility (base) (app).stateTraffic audit deposit h.state i)
      error profile)
    (preserves : ((raw).run Initial horizon builder profile).map
      (fun h => sourceReadout setup deadlines leaks h.state) =
      (sourceRun abstract.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.protocolReadout h.state)) (who : Player) (alternative : (app).Policy)
    (admitted : (raw).Admissible Initial horizon builder who alternative) :
    let players := (raw).decodeProfile Initial horizon builder profile
    let deviating := (app).finish Initial horizon builder
      (Function.update players who alternative) none
    let charge := fun s => TerminalAudit.charge (app).stateTraffic audit s who
    expect deviating (fun s => base s who) -
        expect (sourceRun abstract.strategy (instructionCount setup.program + 1))
          (fun h => (setup.protocolReadout h.state).elim 0
            (fun t => utility (setup.parameterOutcome parameter t) who)) ≤
      (expect deviating charge -
        expect ((raw).run Initial horizon builder profile) (fun h => charge h.state)) *
        deposit who + error := by
  intro players deviating charge
  let : Finite ((raw).protocol Initial horizon builder).History := (raw).finite_history ..
  have compared := ledger_deviation_gross_le profile audit deposit error optimal who
    alternative admitted
  dsimp only at compared
  rw [expected_audited_payoff, expected_base_eq_of_source_law
    (disqualifiedPayoff := disqualifiedPayoff)
    formed abstract profile preserves who] at compared
  change expect deviating _ ≤ _ at compared
  dsimp only [charge]
  linarith

end Vegas
