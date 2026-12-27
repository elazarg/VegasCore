module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.UtilityComparison
public import Interaction.ReactiveMenuRationality
public import Vegas.Game.Client.Specification

@[expose] public section

/-! # Necessary audit funding against whole physical deviations -/

noncomputable section
namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "model" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu timeouts leaks) Initial horizon scheduler

local notation "base" => disqualificationBase setup timeouts parameter utility disqualifiedPayoff
  leaks
local notation "sourceRun" => setup.intendedModel.runBehavioral

/-- Reproducing the source's complete typed outcome distribution fixes the
incumbent's expected gross payoff, including for utilities of the initial draw.
Charges on equilibrium paths are accounted for separately. -/
theorem expected_base_eq_of_source_law (formed : setup.WellFormed)
    (intended : setup.intendedModel.BehavioralAssessment)
    (profile : Profile (model).behavioralSignature)
    (preserves : ((raw).run Initial horizon scheduler profile).map
      (fun h => sourceReadout setup timeouts leaks h.state) =
      (sourceRun intended.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.protocolReadout h.state)) (who : Player) :
    expect ((raw).run Initial horizon scheduler profile) (fun h => base h.state who) =
      expect (sourceRun intended.strategy (instructionCount setup.program + 1))
        (fun h => (setup.protocolReadout h.state).elim 0
          (fun t => utility (setup.parameterOutcome parameter t) who)) := by
  let read := fun s => sourceReadout setup timeouts leaks s
  let val := fun o => disqualificationReadoutUtility setup parameter utility disqualifiedPayoff o
      who
  have projected := congrArg (fun law => expect law val) preserves
  simp only [expect_map, Function.comp_def] at projected
  refine Eq.trans (expect_congr_on_support ?_) (projected.trans (expect_congr_on_support ?_))
  · intro h reached
    have image : read h.state ∈ (((raw).run Initial horizon scheduler profile).map
        (fun j => sourceReadout setup timeouts leaks j.state)).support :=
      (PMF.mem_support_map_iff ..).2 ⟨h, reached, rfl⟩
    rw [preserves] at image
    obtain ⟨j, source, same⟩ := (PMF.mem_support_map_iff ..).1 image
    rw [← setup.intendedModel.runBehavioralTerminalFrom_initHistory
      setup.intended_bounded.wellFoundedHistories _ setup.intended_bounded] at source
    have stopped := setup.intendedModel.runBehavioralTerminalFrom_support_terminal _ _ _ j source
    obtain ⟨t, actual⟩ := setup.exists_protocolReadout_of_terminal
      (CommitmentInterface.values setup.program) stopped
    exact disqualificationBase_eq_readout_of_readout setup timeouts parameter utility
      disqualifiedPayoff
      leaks h.state t (same.symm.trans actual) who
  · intro h _
    cases readout : setup.protocolReadout h.state with
    | none => rfl
    | some t =>
      exact disqualificationTerminalUtility_of_not_disqualified setup parameter utility
        disqualifiedPayoff
        (setup.not_disqualified_of_intendedState (setup.intendedState_trace formed h.trace)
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

/-- Root optimality bounds the gross payoff of every admissible physical replacement
by the incumbent net payoff plus the replacement's expected audit payment and Nash error. -/
theorem native_deviation_gross_le [(app).FiniteNature Initial scheduler]
    (profile : Profile (model).behavioralSignature)
    (audit : List (app).TrafficRecord → PMF (Player → Bool)) (deposit : Player → ℝ) (error : ℝ)
    (optimal : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h i => TerminalAudit.utility (base) (app).stateTraffic audit deposit h.state i)
      error profile)
    (who : Player) (alternative : (app).Policy)
    (admitted : (raw).Admissible Initial horizon scheduler who alternative) :
    let players := (raw).decodeProfile Initial horizon scheduler profile
    let deviating := (app).finish Initial horizon scheduler
      (Function.update players who alternative) none
    expect deviating (fun s => base s who) ≤
      expect ((raw).run Initial horizon scheduler profile) (fun h =>
        TerminalAudit.utility (base) (app).stateTraffic audit deposit h.state who) +
      deposit who * expect deviating
        (fun s => TerminalAudit.charge (app).stateTraffic audit s who) + error := by
  intro players deviating
  let game := (model).toBehavioralGameForm (2 * horizon + 1)
  let : Finite game.sig.Outcome := (raw).finite_history Initial horizon scheduler
  let alt := (raw).restrictPolicy Initial horizon scheduler who alternative
  let updated := Profile.update (sig := (model).behavioralSignature) profile who alt
  have compared := (isεNash_iff_expect_le_of_finite _).mp optimal who alt
  have physical := (raw).run_deviation_eq_finish Initial horizon scheduler profile players
    ((raw).decodeProfile_admissible Initial horizon scheduler profile)
    (fun _ i => congrFun ((raw).restrict_decode_embedPolicy Initial horizon scheduler i
      (profile i)) _) who alternative admitted
    ((raw).protocol Initial horizon scheduler).initHistory
  change (((raw).run Initial horizon scheduler updated).map History.state) = deviating at physical
  change expect ((raw).run Initial horizon scheduler updated) _ ≤
    expect ((raw).run Initial horizon scheduler profile) _ + error at compared
  rw [← physical, expect_map, expect_map]
  simp only [Function.comp_def]
  rw [expected_audited_payoff] at compared
  linarith

/-- For every admissible physical deviation, its gain over the selected source
payoff is bounded by the extra expected audit probability times the candidate
deposit, plus the allowed root Nash error. Both audit probabilities use the
actual native histories. -/
theorem native_deviation_gain_le_audit [(app).FiniteNature Initial scheduler]
    (formed : setup.WellFormed) (intended : setup.intendedModel.BehavioralAssessment)
    (profile : Profile (model).behavioralSignature)
    (audit : List (app).TrafficRecord → PMF (Player → Bool)) (deposit : Player → ℝ) (error : ℝ)
    (optimal : IsεNash ((model).toBehavioralGameForm (2 * horizon + 1))
      (fun h i => TerminalAudit.utility (base) (app).stateTraffic audit deposit h.state i)
      error profile)
    (preserves : ((raw).run Initial horizon scheduler profile).map
      (fun h => sourceReadout setup timeouts leaks h.state) =
      (sourceRun intended.strategy (instructionCount setup.program + 1)).map
        (fun h => setup.protocolReadout h.state)) (who : Player) (alternative : (app).Policy)
    (admitted : (raw).Admissible Initial horizon scheduler who alternative) :
    let players := (raw).decodeProfile Initial horizon scheduler profile
    let deviating := (app).finish Initial horizon scheduler
      (Function.update players who alternative) none
    let charge := fun s => TerminalAudit.charge (app).stateTraffic audit s who
    expect deviating (fun s => base s who) -
        expect (sourceRun intended.strategy (instructionCount setup.program + 1))
          (fun h => (setup.protocolReadout h.state).elim 0
            (fun t => utility (setup.parameterOutcome parameter t) who)) ≤
      (expect deviating charge -
        expect ((raw).run Initial horizon scheduler profile) (fun h => charge h.state)) *
        deposit who + error := by
  intro players deviating charge
  let : Finite ((raw).protocol Initial horizon scheduler).History := (raw).finite_history ..
  have compared := native_deviation_gross_le profile audit deposit error optimal who
    alternative admitted
  dsimp only at compared
  rw [expected_audited_payoff, expected_base_eq_of_source_law
    (disqualifiedPayoff := disqualifiedPayoff)
    formed intended profile preserves who] at compared
  change expect deviating _ ≤ _ at compared
  dsimp only [charge]
  linarith

end Vegas
