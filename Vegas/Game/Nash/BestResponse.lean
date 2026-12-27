module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Setup
public import Vegas.Game.Ledger.TurnSettlement
public import Vegas.Game.Ledger.ClientPolicy
public import Vegas.Game.Ledger.ChoiceSupport
public import Interaction.ReactiveRawRoundTrace
public import GameTheory.Core.Approximate
public import Vegas.Game.Program.Information
public import Vegas.Game.Ledger.FirstTurnCompletion

@[expose] public section

/-! # Best-response errors of each player

The turn-counted clients of a source profile use the canonical source model
and an admitting response menu. If the builder is timely, their joint
law of typed outcome and realized settlement is within product deferral error
`δ` of the first-turn law in total variation. A realized audited payoff range
`R` for a given player therefore gives that player an expectation error `δ * R`.

A ledger approximate Nash equilibrium reflects to source approximate best
responses with each player's own audited payoff range. Conversely, a source
approximate Nash equilibrium yields client approximate best responses when
every first-turn ledger deviation is bounded by a source deviation. Both
bounds retain the same actual clients, full deviations, and expectation guards.
The payoff interval is required only for supported realized settlements at
initialized raw protocol histories.
-/

noncomputable section

namespace Vegas

section

/-! ## Source law of the first-turn compiler

First-turn clients preserve the complete source configuration under the
timeliness contract on the source information graph.
-/

open SourceProgram GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- First-turn clients preserve the source's full terminal configuration under
a timely builder whose bounds fit the deadlines. -/
theorem firstTurn_readout_distribution
    (setup : Setup (Player := Player) (L := L))
    {duration : setup.informationGraph.EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon : Nat} {builder : (application setup ⟨duration⟩ leaks).Builder}
    {delay bound : setup.informationGraph.EventId → Nat}
    (timely : TimelyBuilder ⟨duration⟩ leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines ⟨duration⟩ delay bound) (turns : Nat)
    (profile : BehavioralProfile setup.program)
    (authentic : ∀ who, (profile who).AuthenticDisclosures setup.program) :
    FirstTurnSourceAgreement setup setup.informationDependencies duration leaks horizon builder
      bound
      turns profile :=
  FirstTurnSourceMatches_of_async ⟨duration⟩ leaks builder delay bound profile timely meets
    authentic

end

section

open SourceProgram
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Ledger
variable {Player : Type} [DecidableEq Player] [Finite Player]
  {L : IExpr} [IExpr.ResultTypes L]
namespace LedgerSetup
omit [Finite Player] in
private theorem bestResponse_self_iff (form : GameForm Player)
    (utility : form.sig.Outcome → Player → ℝ) (error : ℝ)
    (profile : Profile form.sig) (who : Player) :
    IsεBestResponse form utility error who profile (profile who) ↔
      ∀ replacement,
        UtilityHasExpectation utility who (form.play profile) ∧
        UtilityHasExpectation utility who (form.play (Profile.update profile who replacement)) ∧
        extendedExpectedUtility utility who (form.play (Profile.update profile who replacement)) ≤
          extendedExpectedUtility utility who (form.play profile) + error := by
  unfold IsεBestResponse IsBestResponse
  simp only [Profile.update, Function.update_eq_self]
  rfl

variable (ledger : LedgerSetup Player L)

/-- Supported realized settlement payoffs at initialized raw protocol histories
lie in the declared player-specific intervals. -/
def SettlementRange {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (deposit : Player → ℝ) (low width : Player → ℝ) : Prop :=
  let app := ledgerApplication ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks
  let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks
    (fun config => utility (ledger.setup.parameterOutcome parameter config))
  let settle := TerminalAudit.settlement base
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample) deposit
  ∀ control, (app.protocol (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.horizon
    ledger.builder).Trace (some control) →
    ∀ payoffs ∈ (settle (some control)).support, ∀ who,
      low who ≤ payoffs who ∧ payoffs who ≤ low who + width who

/-- Supported realized settlement payoffs at initialized raw protocol histories
lie, through the supplied reader, in the declared player-specific intervals. -/
def ReadoutSettlementRange {Parameter : Type}
    (reader : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).ProtocolState → Option (Config Player L ledger.setup.program.terminalCtx))
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (deposit : Player → ℝ) (low width : Player → ℝ) : Prop :=
  let app := ledgerApplication ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks
  let base := readoutBaseUtility reader
    (fun config => utility (ledger.setup.parameterOutcome parameter config))
  let settle := TerminalAudit.settlement base
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample) deposit
  ∀ control, (app.protocol (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.horizon
    ledger.builder).Trace (some control) →
    ∀ payoffs ∈ (settle (some control)).support, ∀ who,
      low who ≤ payoffs who ∧ payoffs who ≤ low who + width who

omit [Finite Player] in
private theorem ReadoutSettlementRange.expected {Parameter : Type}
    (reader : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).ProtocolState → Option (Config Player L ledger.setup.program.terminalCtx))
    {parameter : State L ledger.setup.context → Parameter}
    {utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ}
    {sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies))}
    {deposit low width : Player → ℝ}
    (within : ledger.ReadoutSettlementRange reader parameter utility sample deposit low width)
    (control : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).Control)
    (trace : ((ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).protocol
      (ledgerInitialDistribution ledger.setup ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder).Trace (some control)) (who : Player) :
    let base := readoutBaseUtility reader
      (fun config => utility (ledger.setup.parameterOutcome parameter config))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    low who ≤ payoff (some control) who ∧
      payoff (some control) who ≤ low who + width who := by
  intro base payoff
  let settle := TerminalAudit.settlement base
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample) deposit
  have integrable : PayoffIntegrable (settle (some control)) (fun payoffs => payoffs who) := by
    apply payoffIntegrable_of_bounded_on_support _ _ (C := |low who| + |width who|)
    intro payoffs supported
    obtain ⟨lower, upper⟩ := within control trace payoffs supported who
    exact abs_le.mpr ⟨by linarith [neg_abs_le (low who), abs_nonneg (width who)],
      by linarith [le_abs_self (low who), le_abs_self (width who)]⟩
  have lower := expect_mono
    (fun payoffs supported => (within control trace payoffs supported who).1)
    (payoffIntegrable_constant (settle (some control)) (low who)) integrable
  have upper := expect_le_const (settle (some control)) _ integrable (low who + width who)
    (fun payoffs supported => (within control trace payoffs supported who).2)
  simpa only [expect_constant, settle, TerminalAudit.settlement_expect] using And.intro lower upper

variable (admission : CommitmentInterface ledger.setup.program)

private theorem clientProfile_value_close {Parameter : Type}
    (reader : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).ProtocolState → Option (Config Player L ledger.setup.program.terminalCtx))
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (menu : (ledgerApplication ledger.setup
      ledger.setup.informationDependencies ledger.duration
      ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (covered : ∀ (source : Profile (ledger.sourceModel admission).behavioralSignature) who,
      menu.Admissible (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder who
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing
          (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
            admission source)) who))
    (low : Player → ℝ) (range : Player → ℝ)
    (within : ledger.ReadoutSettlementRange reader parameter utility sample deposit low range)
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (terminal : FirstTurnReadoutAgreement ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks reader
      ledger.horizon ledger.builder ledger.bound turns
      (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
        admission source))) (who : Player) :
    let base := readoutBaseUtility reader
      (fun state => utility (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let onLedger := ledger.run menu (ledger.clientProfile admission menu timing source)
    let original := (ledger.sourceModel admission).runBehavioral source
      (instructionCount ledger.setup.program + 1)
    let sourcePayoff := fun final : (ledger.setup.executionProtocol
        admission).History =>
      (ledger.setup.protocolReadout final.state).elim 0
        (fun state => utility (ledger.setup.parameterOutcome parameter state) who)
    PayoffIntegrable onLedger (fun final => payoff final.state who) ∧
      PayoffIntegrable original sourcePayoff ∧
      expect onLedger (fun final => payoff final.state who) - expect original sourcePayoff ≤
        timing.deferralError * range who ∧
      expect original sourcePayoff - expect onLedger (fun final => payoff final.state who) ≤
        timing.deferralError * range who := by
  let : Fintype Player := Fintype.ofFinite Player
  intro base payoff onLedger original sourcePayoff
  classical
  let app := ledgerApplication ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks
  let decoded := ledger.setup.decodeBehavioralProfile admission source
  let normalized := normalizeDisclosureProfile ledger.setup.program decoded
  let pairUtility := fun result : State L ledger.setup.program.terminalCtx ×
      Disqualifications Player =>
    utility (parameter (initialState ledger.setup.program result.1),
      ⟨sourcePublicEnv result.1, result.2⟩)
  let settle := TerminalAudit.settlement base
    ((auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration))
      ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks sample) deposit
  let readPair := fun state : app.ProtocolState =>
    (reader state).map
      (fun config => (config.state, config.disqualifications))
  let ledgerJoint := onLedger.bind fun final =>
    (settle final.state).map fun payoffs => (readPair final.state, payoffs)
  let sourceJoint := (ledger.setup.run decoded).map fun config =>
    (some (config.state, config.disqualifications),
      pairUtility (config.state, config.disqualifications))
  have close : PMF.WithinTV timing.deferralError ledgerJoint sourceJoint :=
    compiledClients_clientPolicy_settlement_distributionError_readout
      (fun event => (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
      reader ledger.timely timing
      decoded terminal
      menu (covered source) sample authentic pairUtility deposit
  have rawRange (players : Player → app.Policy) (execution : app.Execution)
      (reached : execution ∈ (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.builder players ledger.horizon).support) :
      ∀ payoffs ∈ (settle (app.finished execution)).support,
        low who ≤ payoffs who ∧ payoffs who ≤ low who + range who := by
    obtain ⟨trace⟩ := app.raw_trace_roundsFrom (ledgerInitialDistribution ledger.setup
      ledger.setup.informationDependencies)
      ledger.horizon ledger.builder players ledger.horizon le_rfl execution reached
    exact fun payoffs drawn => within ⟨0, none, execution⟩
      (by simpa only [Nat.sub_self] using trace)
      payoffs drawn who
  have states : onLedger.map (fun final => final.state) =
      (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.builder
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing normalized) ledger.horizon).map app.finished := by
    exact menu.run_restrict_eq_roundsFrom _ _ _ _ (covered source)
  have initialized (final) (supported : final ∈ onLedger.support) :
      ∃ execution, execution ∈ (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.builder (compiledClient ledger.setup ledger.setup.informationDependencies
          ledger.duration
          ledger.leaks ledger.bound turns timing normalized) ledger.horizon).support ∧
        app.finished execution = final.state := by
    have mapped : final.state ∈ (onLedger.map (fun current => current.state)).support := by
      rw [PMF.support_map]
      exact ⟨final, supported, rfl⟩
    rw [states, PMF.support_map] at mapped
    exact mapped
  have realized : (app.roundsFrom (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies) ledger.builder
      (compiledTurnPolicy ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks ledger.bound
        turns firstTurnTiming
          normalized) ledger.horizon).bind
        (fun execution => (settle (app.finished execution)).map fun payoffs =>
          (readPair (app.finished execution), payoffs)) = sourceJoint := by
    have exactLaw := firstTurn_settlement_distribution_readout
      (fun event => (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
      reader ledger.timely
      normalized terminal
      sample authentic (fun config => pairUtility (config.state, config.disqualifications)) deposit
    have mapped := congrArg (PMF.map fun outcome =>
      (outcome.1.map (fun config => (config.state, config.disqualifications)), outcome.2)) exactLaw
    have normalizedLaw := congrArg
      (PMF.map fun result => (some result, pairUtility result))
      (ledger.setup.run_normalizeDisclosures_eq decoded)
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
      Option.map_some] at mapped normalizedLaw
    exact mapped.trans normalizedLaw
  have bounded : ∀ pair, pair ∈ ledgerJoint.support ∨ pair ∈ sourceJoint.support →
      low who ≤ pair.2 who ∧ pair.2 who ≤ low who + range who := by
    rintro pair (member | member)
    · obtain ⟨final, supported, drawn⟩ := PMF.mem_support_bind_iff _ _ _ |>.mp member
      obtain ⟨execution, reached, same⟩ := initialized final supported
      obtain ⟨payoffs, selected, rfl⟩ := PMF.support_map .. ▸ drawn
      rw [← same] at selected
      exact rawRange _ execution reached payoffs selected
    · rw [← realized] at member
      obtain ⟨execution, reached, drawn⟩ := PMF.mem_support_bind_iff _ _ _ |>.mp member
      obtain ⟨payoffs, selected, rfl⟩ := PMF.support_map .. ▸ drawn
      exact rawRange _ execution reached payoffs selected
  have jointIntegrable : PayoffIntegrable ledgerJoint (fun pair => pair.2 who) :=
    payoffIntegrable_of_bounded_on_support ledgerJoint _ (C := |low who| + |range who|)
      fun pair member => by
        obtain ⟨lower, upper⟩ := bounded pair (Or.inl member)
        exact abs_le.mpr ⟨by linarith [neg_abs_le (low who), abs_nonneg (range who)],
          by linarith [le_abs_self (low who), le_abs_self (range who)]⟩
  have ledgerIntegrable : PayoffIntegrable onLedger (fun final => payoff final.state who) := by
    apply payoffIntegrable_of_bounded_on_support onLedger _ (C := |low who| + |range who|)
    intro final supported
    obtain ⟨execution, reached, same⟩ := initialized final supported
    obtain ⟨trace⟩ := app.raw_trace_roundsFrom (ledgerInitialDistribution ledger.setup
      ledger.setup.informationDependencies)
      ledger.horizon ledger.builder _ ledger.horizon le_rfl execution reached
    have bounds := ReadoutSettlementRange.expected ledger reader within ⟨0, none, execution⟩
      (by simpa only [Nat.sub_self] using trace) who
    change low who ≤ payoff (app.finished execution) who ∧
      payoff (app.finished execution) who ≤ low who + range who at bounds
    rw [same] at bounds
    exact abs_le.mpr ⟨by linarith [bounds.1, neg_abs_le (low who), abs_nonneg (range who)],
      by linarith [bounds.2, le_abs_self (low who), le_abs_self (range who)]⟩
  have ledgerValue : expect onLedger (fun final => payoff final.state who) =
      expect ledgerJoint (fun pair => pair.2 who) := by
    rw [expect_bind_tower _ _ _ jointIntegrable]
    apply expect_congr_on_support
    intro final _
    rw [expect_map]
    exact (TerminalAudit.settlement_expect base _ _ deposit final.state who).symm
  have readoutLaw : original.map (fun final => ledger.setup.protocolReadout final.state) =
      (ledger.setup.run decoded).map some :=
    ledger.setup.runBehavioralFrom_readout admission source
      (instructionCount ledger.setup.program + 1)
      (ledger.setup.executionProtocol admission).initHistory (Nat.le_refl _)
  have sourceValue : expect original sourcePayoff =
      expect sourceJoint (fun pair => pair.2 who) := by
    have mapped := congrArg (fun law => expect law (fun output => output.elim 0
      (fun config => pairUtility (config.state, config.disqualifications) who))) readoutLaw
    simp only [expect_map] at mapped
    refine mapped.trans ?_
    rw [expect_map]
    rfl
  have := ledger.setup.finite_history
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values) admission
  refine ⟨ledgerIntegrable, payoffIntegrable_of_finite _ _, ?_, ?_⟩
  · rw [ledgerValue, sourceValue]
    exact close.expect_sub_le _ (low who) (range who) bounded
  · rw [ledgerValue, sourceValue]
    exact close.symm.expect_sub_le _ (low who) (range who) fun pair member =>
      bounded pair member.symm

theorem isεBestResponse_of_clientProfile {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (menu : (ledgerApplication ledger.setup
      ledger.setup.informationDependencies ledger.duration
      ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (covered : ∀ (source : Profile (ledger.sourceModel admission).behavioralSignature) who,
      menu.Admissible (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder who
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing
          (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
            admission source)) who))
    (low : Player → ℝ) (range : Player → ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low range)
    (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      (fun state => utility (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    IsεNash (ledger.gameForm menu)
        (fun history who => payoff history.state who) ε
        (ledger.clientProfile admission menu timing source) →
      ∀ who, IsεBestResponse ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final player => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) player))
        (ε + 2 * timing.deferralError * range who) who source (source who) := by
  let : Fintype Player := Fintype.ofFinite Player
  intro base payoff onLedger
  rw [isεNash_iff] at onLedger
  intro who
  rw [bestResponse_self_iff]
  intro alternative
  obtain ⟨_, _, compared⟩ :=
    onLedger who (ledger.clientProfile admission menu timing (Profile.update source who
      alternative) who)
  rw [ledger.clientProfile_update admission] at compared
  obtain ⟨honestLedger, honestSource, honestAbove, honestBelow⟩ :=
    ledger.clientProfile_value_close admission
    (ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks)
    parameter utility sample authentic deposit menu timing covered low range within source
    (firstTurn_readout_distribution ledger.setup ledger.leaks ledger.timely ledger.meets
      turns _ (fun who => BehavioralPolicy.normalizeDisclosures_authentic _ _)) who
  obtain ⟨deviationLedger, deviationSource, deviationAbove, deviationBelow⟩ :=
    ledger.clientProfile_value_close admission
    (ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks) parameter
      utility sample authentic deposit menu
      timing
      covered low range within (Profile.update source who alternative)
      (firstTurn_readout_distribution ledger.setup ledger.leaks ledger.timely ledger.meets
        turns _ (fun who => BehavioralPolicy.normalizeDisclosures_authentic _ _)) who
  let ledgerUtility := fun (history : (menu.protocol (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.horizon
      ledger.builder).History) (who : Player) => payoff history.state who
  let sourceUtility := fun (final : (ledger.setup.executionProtocol
      admission).History) (who : Player) =>
    (ledger.setup.protocolReadout final.state).elim 0
      (fun state => utility (ledger.setup.parameterOutcome parameter state) who)
  change expect _ (fun final => ledgerUtility final who) - _ ≤ _ at honestAbove deviationAbove
  change _ - expect _ (fun final => ledgerUtility final who) ≤ _ at honestBelow deviationBelow
  have honestLedger': UtilityIntegrable ledgerUtility who
      (ledger.run menu
        (ledger.clientProfile admission menu timing source)) :=
          honestLedger
  have deviationLedger' : UtilityIntegrable ledgerUtility who
      (ledger.run menu
        (ledger.clientProfile admission menu timing (Profile.update source who alternative))) :=
    deviationLedger
  have honestSource' : UtilityIntegrable sourceUtility who
      ((ledger.sourceModel admission).runBehavioral source (instructionCount
        ledger.setup.program + 1)) :=
    honestSource
  have deviationSource' : UtilityIntegrable sourceUtility who
      ((ledger.sourceModel admission).runBehavioral (Profile.update source who alternative)
        (instructionCount ledger.setup.program + 1)) := deviationSource
  change extendedExpectedUtility ledgerUtility who
      (ledger.run menu
        (ledger.clientProfile admission menu timing (Profile.update source who alternative))) ≤
    extendedExpectedUtility ledgerUtility who
      (ledger.run menu (ledger.clientProfile admission menu timing source)) + _
    at compared
  rw [extendedExpectedUtility_eq deviationLedger', extendedExpectedUtility_eq honestLedger',
    ← EReal.coe_add, EReal.coe_le_coe_iff] at compared
  refine ⟨honestSource'.hasExpectation, deviationSource'.hasExpectation, ?_⟩
  change extendedExpectedUtility sourceUtility who _ ≤
    extendedExpectedUtility sourceUtility who _ + _
  rw [extendedExpectedUtility_eq deviationSource', extendedExpectedUtility_eq honestSource',
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  change expect _ _ ≤ expect _ _ + _ at compared
  change expect _ _ ≤ expect _ _ + _
  simp only [LedgerSetup.run, ReactiveApplication.ResponseMenu.run,
    ReactiveApplication.ResponseMenu.runFrom, InformationModel.runBehavioral,
    ledgerUtility] at compared honestAbove honestBelow deviationAbove deviationBelow ⊢
  linarith

theorem isεBestResponse_clientProfile_of_firstTurn_bounds_readout {Parameter : Type}
    (reader : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).ProtocolState → Option (Config Player L ledger.setup.program.terminalCtx))
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (menu : (ledgerApplication ledger.setup
      ledger.setup.informationDependencies ledger.duration
      ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (covered : ∀ (source : Profile (ledger.sourceModel admission).behavioralSignature) who,
      menu.Admissible (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder who
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing
          (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
            admission source)) who))
    (low : Player → ℝ) (range : Player → ℝ)
    (within : ledger.ReadoutSettlementRange reader parameter utility sample deposit low range)
    (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (terminal : FirstTurnReadoutAgreement ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks reader
      ledger.horizon ledger.builder ledger.bound turns
      (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
        admission source))) :
    let base := readoutBaseUtility reader
      (fun state => utility (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let clients := normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission
        source)
    (∀ who (alternative : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).Policy),
      ∃ deviation : (ledger.sourceModel admission).BehavioralPolicy who,
        expect (((ledgerApplication ledger.setup ledger.setup.informationDependencies
          ledger.duration
          ledger.leaks).roundsFrom (ledgerInitialDistribution ledger.setup
            ledger.setup.informationDependencies)
            ledger.builder (deviatedTurnProfile ledger.bound turns
              firstTurnTiming clients
                who alternative)
            ledger.horizon).map (ledgerApplication ledger.setup
              ledger.setup.informationDependencies ledger.duration
              ledger.leaks).finished)
          (fun final => payoff final who) ≤
        expect ((ledger.sourceModel admission).runBehavioral (Profile.update source who deviation)
          (instructionCount ledger.setup.program + 1))
          (fun final => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => utility (ledger.setup.parameterOutcome parameter state) who))) →
    IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source →
      ∀ who, IsεBestResponse
        (ledger.gameForm menu)
        (fun history player => payoff history.state player)
        (ε + 2 * timing.deferralError * range who) who
        (ledger.clientProfile admission menu timing source)
        (ledger.clientProfile admission menu timing source who) := by
  let : Fintype Player := Fintype.ofFinite Player
  intro base payoff clients firstTurn equilibrium
  classical
  let app := ledgerApplication ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks
  let model := menu.information (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies) ledger.horizon
    ledger.builder
  let sourceUtility := fun (final : (ledger.setup.executionProtocol
      admission).History) (who : Player) =>
    (ledger.setup.protocolReadout final.state).elim 0
      (fun state => utility (ledger.setup.parameterOutcome parameter state) who)
  let ledgerUtility := fun (history : (menu.protocol (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.horizon
      ledger.builder).History) (who : Player) => payoff history.state who
  have rawWithin (players : Player → app.Policy) (execution : app.Execution)
      (supported : execution ∈ (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.builder players ledger.horizon).support) (player : Player) :
      low player ≤ payoff (app.finished execution) player ∧
        payoff (app.finished execution) player ≤ low player + range player := by
    obtain ⟨trace⟩ := app.raw_trace_roundsFrom (ledgerInitialDistribution ledger.setup
      ledger.setup.informationDependencies)
      ledger.horizon ledger.builder players ledger.horizon le_rfl execution supported
    exact ReadoutSettlementRange.expected ledger reader within ⟨0, none, execution⟩
      (by simpa only [Nat.sub_self] using trace) player
  rw [isεNash_iff] at equilibrium
  intro who
  rw [bestResponse_self_iff]
  intro replacement
  let alternative := app.decodePolicy (menu.embedPolicy (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.horizon ledger.builder who replacement)
  let players := Function.update (compiledClient ledger.setup
    ledger.setup.informationDependencies ledger.duration
    ledger.leaks
    ledger.bound turns timing clients) who alternative
  let turnPlayers := deviatedTurnProfile ledger.bound turns timing clients who alternative
  have completed : app.roundsFrom (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies) ledger.builder
    players
      ledger.horizon =
      app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.builder turnPlayers
        ledger.horizon :=
    compiledClient_deviation_roundsFrom ledger.builder ledger.bound turns timing
      clients who alternative ledger.horizon
  have deviationLaw :
      ((model.runBehavioral (Profile.update (ledger.clientProfile admission menu timing source)
        who replacement) (2 * ledger.horizon + 1)).map History.state) =
      (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies) ledger.builder players ledger.horizon).map
          app.finished :=
    menu.run_restrict_update_eq_roundsFrom
      (ledgerInitialDistribution ledger.setup ledger.setup.informationDependencies)
      ledger.horizon ledger.builder
      (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks ledger.bound turns timing clients) (covered source) who replacement
  rw [completed] at deviationLaw
  -- The turn-counted and first-turn deviations are close.
  have coupled := turnPolicy_update_roundsFrom_bind_within
    (ledgerInitialDistribution ledger.setup ledger.setup.informationDependencies)
      ledger.builder
      ledger.horizon ledger.bound
    timing (compileEventProfile ledger.setup.program clients) who alternative PMF.pure
  simp only [PMF.bind_pure] at coupled
  let limit := deviatedTurnProfile ledger.bound turns firstTurnTiming
    clients who alternative
  have deviationGap : expect (app.roundsFrom (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.builder
        turnPlayers ledger.horizon) (fun execution => payoff (app.finished execution) who) -
      expect (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies) ledger.builder limit
        ledger.horizon)
        (fun execution => payoff (app.finished execution) who) ≤
      timing.deferralError * range who :=
    by
      apply coupled.expect_sub_le (fun execution => payoff (app.finished execution) who)
        (low who) (range who)
      intro execution supported
      rcases supported with supported | supported
      · exact rawWithin turnPlayers execution supported who
      · exact rawWithin limit execution supported who
  obtain ⟨deviation, firstBound⟩ := firstTurn who alternative
  rw [expect_map] at firstBound
  have firstBound' : expect (app.roundsFrom (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies)
    ledger.builder limit
        ledger.horizon) (fun execution => payoff (app.finished execution) who) ≤
      expect ((ledger.sourceModel admission).runBehavioral (Profile.update source who deviation)
        (instructionCount ledger.setup.program + 1)) (fun final => sourceUtility final who) :=
    firstBound
  obtain ⟨sourceHonest, sourceDeviation, sourceCompared⟩ := equilibrium who deviation
  -- Honest closeness.
  have honestClose := ledger.clientProfile_value_close admission reader parameter utility sample
    authentic
    deposit menu timing covered low range within source terminal who
  obtain ⟨honestIntegrable, sourceIntegrable, _, honestBelow⟩ := honestClose
  have finiteHistory := ledger.setup.finite_history
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
    admission
  have deviationIntegrable : UtilityIntegrable sourceUtility who
      ((ledger.sourceModel admission).runBehavioral (Profile.update source who deviation)
        (instructionCount ledger.setup.program + 1)) := payoffIntegrable_of_finite _ _
  have sourceIntegrable' : UtilityIntegrable sourceUtility who
      ((ledger.sourceModel admission).runBehavioral source (instructionCount
        ledger.setup.program + 1)) :=
    sourceIntegrable
  change extendedExpectedUtility sourceUtility who _ ≤
    extendedExpectedUtility sourceUtility who _ + _ at sourceCompared
  rw [extendedExpectedUtility_eq deviationIntegrable, extendedExpectedUtility_eq sourceIntegrable',
    ← EReal.coe_add, EReal.coe_le_coe_iff] at sourceCompared
  have ledgerDeviationIntegrable : UtilityIntegrable ledgerUtility who
      (model.runBehavioral (Profile.update (ledger.clientProfile admission menu timing source) who
        replacement) (2 * ledger.horizon + 1)) :=
    by
      apply payoffIntegrable_of_bounded_on_support _ _ (C := |low who| + |range who|)
      intro history supported
      have mapped : history.state ∈ ((model.runBehavioral
          (Profile.update (ledger.clientProfile admission menu timing source) who replacement)
          (2 * ledger.horizon + 1)).map History.state).support := by
        rw [PMF.support_map]
        exact ⟨history, supported, rfl⟩
      rw [deviationLaw, PMF.support_map] at mapped
      obtain ⟨execution, reached, same⟩ := mapped
      obtain ⟨lower, upper⟩ := rawWithin turnPlayers execution reached who
      change |payoff history.state who| ≤ _
      rw [← same]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (low who), abs_nonneg (range who)],
        by linarith [le_abs_self (low who), le_abs_self (range who)]⟩
  have ledgerHonestIntegrable : UtilityIntegrable ledgerUtility who
      (model.runBehavioral (ledger.clientProfile admission menu timing source)
        (2 * ledger.horizon + 1)) := honestIntegrable
  refine ⟨ledgerHonestIntegrable.hasExpectation, ledgerDeviationIntegrable.hasExpectation, ?_⟩
  change extendedExpectedUtility ledgerUtility who _ ≤
    extendedExpectedUtility ledgerUtility who _ + _
  rw [extendedExpectedUtility_eq ledgerDeviationIntegrable,
    extendedExpectedUtility_eq ledgerHonestIntegrable, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have deviationValue : expectedUtility ledgerUtility who
      (model.runBehavioral (Profile.update (ledger.clientProfile admission menu timing source) who
        replacement) (2 * ledger.horizon + 1)) =
      expect (app.roundsFrom (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies) ledger.builder
        turnPlayers
        ledger.horizon) (fun execution => payoff (app.finished execution) who) := by
    unfold expectedUtility
    have mapped := congrArg (fun law => expect law (fun state => payoff state who)) deviationLaw
    simp only [expect_map] at mapped
    exact mapped
  change expect _ _ - expect _ _ ≤ _ at honestBelow
  change expect ((ledger.sourceModel admission).runBehavioral source _) (fun final =>
    sourceUtility final who)
    - expect (model.runBehavioral (ledger.clientProfile admission menu timing source) _)
      (fun history => ledgerUtility history who) ≤ _ at honestBelow
  change expectedUtility ledgerUtility who _ ≤ expectedUtility ledgerUtility who _ + _
  rw [deviationValue]
  unfold expectedUtility
  change expect _ (fun final => sourceUtility final who) ≤
    expect _ (fun final => sourceUtility final who) + ε at sourceCompared
  linarith

/-- The ledger-reader instance of `isεBestResponse_clientProfile_of_firstTurn_bounds_readout`. -/
theorem isεBestResponse_clientProfile_of_firstTurn_bounds {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (menu : (ledgerApplication ledger.setup
      ledger.setup.informationDependencies ledger.duration
      ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (covered : ∀ (source : Profile (ledger.sourceModel admission).behavioralSignature) who,
      menu.Admissible (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder who
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing
          (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
            admission source)) who))
    (low : Player → ℝ) (range : Player → ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low range)
    (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (terminal : FirstTurnSourceAgreement ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      ledger.horizon ledger.builder ledger.bound turns
      (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
        admission source))) :
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      (fun state => utility (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let clients := normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission
        source)
    (∀ who (alternative : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).Policy),
      ∃ deviation : (ledger.sourceModel admission).BehavioralPolicy who,
        expect (((ledgerApplication ledger.setup ledger.setup.informationDependencies
          ledger.duration
          ledger.leaks).roundsFrom (ledgerInitialDistribution ledger.setup
            ledger.setup.informationDependencies)
            ledger.builder (deviatedTurnProfile ledger.bound turns
              firstTurnTiming clients
                who alternative)
            ledger.horizon).map (ledgerApplication ledger.setup
              ledger.setup.informationDependencies ledger.duration
              ledger.leaks).finished)
          (fun final => payoff final who) ≤
        expect ((ledger.sourceModel admission).runBehavioral (Profile.update source who deviation)
          (instructionCount ledger.setup.program + 1))
          (fun final => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => utility (ledger.setup.parameterOutcome parameter state) who))) →
    IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source →
      ∀ who, IsεBestResponse
        (ledger.gameForm menu)
        (fun history player => payoff history.state player)
        (ε + 2 * timing.deferralError * range who) who
        (ledger.clientProfile admission menu timing source)
        (ledger.clientProfile admission menu timing source who) :=
  ledger.isεBestResponse_clientProfile_of_firstTurn_bounds_readout admission
    (ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks)
    parameter utility sample authentic deposit menu timing covered low range within ε source
      terminal

end LedgerSetup

end

end Vegas
