module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.IntendedNash
public import Vegas.Game.Ledger.TurnSettlement
public import Vegas.Game.Nash.BestResponse

@[expose] public section

/-! # Approximate Nash equilibria of the intended game under a timely builder

Composing Nash preservation for the intended game
(`Vegas.SourceProgram.Setup.intended_forfeit_isεNash_preserved`) with the forward
transfer to turn-counted clients
(`Vegas.LedgerSetup.isεBestResponse_clientProfile_of_firstTurn_bounds`) and their
honest execution (`Vegas.compiledClients_clientPolicy_settlement_distributionError`), at the
forfeited utility: if every ledger policy against the first-turn clients is
bounded by a source deviation, the turn-counted clients of every source profile
extending an `ε`-Nash equilibrium of the intended game are an
`(ε + 2 * δ * R)`-Nash equilibrium of every admitting response menu, and their
joint law of typed outcome and realized settlement is within `δ` of the
intended joint law of typed cells, record of disqualifications and payoff.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Finite Player]
  {L : IExpr} [IExpr.ResultTypes L]

namespace LedgerSetup

variable (ledger : LedgerSetup Player L)

/-- **Intended approximate Nash equilibria under a timely builder, from the
first-turn bound.** For a well-formed setup and a forfeit no smaller than the
payoff range, if every ledger policy of one player against the first-turn
clients is bounded in audited expected payoff by a source deviation, the
turn-counted clients of a source profile extending an `ε`-Nash equilibrium of
the intended game are an `(ε + 2 * δ * R)`-Nash equilibrium of every admitting
response menu under the forfeit pass, and their joint law of typed outcome and
realized settlement is within `δ` in total variation of the intended joint law
of terminal store and payoff. The supplied reader replaces the ledger readout. -/
theorem intended_clientProfile_isεNash_of_firstTurn_bounds_readout {Parameter : Type}
    (reader : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).ProtocolState → Option (Config Player L ledger.setup.program.terminalCtx))
    (wellFormed : ledger.setup.WellFormed)
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (forfeit : ℝ)
    (range : ledger.setup.TerminalPayoffSpread (CommitmentInterface.values
      ledger.setup.program) parameter utility forfeit)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (menu : (ledgerApplication ledger.setup
      ledger.setup.informationDependencies ledger.duration
      ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (covered : ∀ (source : Profile (ledger.sourceModel (CommitmentInterface.values
      ledger.setup.program)).behavioralSignature) who,
      menu.Admissible (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder who
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing
          (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
            (CommitmentInterface.values ledger.setup.program) source)) who))
    (low : Player → ℝ) (spread : ℝ)
    (within : ledger.ReadoutSettlementRange reader parameter
      (forfeitUtility ledger.setup.program forfeit utility) sample deposit low (fun _ => spread))
    (intended : Profile ledger.setup.intendedModel.behavioralSignature)
    (source : Profile (ledger.sourceModel (CommitmentInterface.values
      ledger.setup.program)).behavioralSignature)
    (agrees : (ledger.setup.intendedRestriction (CommitmentInterface.values
      ledger.setup.program)).ExtendsProfile intended source)
    (terminal : FirstTurnReadoutAgreement ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks reader
      ledger.horizon ledger.builder ledger.bound turns
      (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
        (CommitmentInterface.values ledger.setup.program) source))) (ε : ℝ)
    (equilibrium : IsεNash (ledger.setup.intendedModel.toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
      (fun final who => (ledger.setup.protocolReadout final.state).elim 0
        (fun state => utility (ledger.setup.parameterOutcome parameter state) who)) ε
      intended) :
    let forfeited := forfeitUtility ledger.setup.program forfeit utility
    let base := readoutBaseUtility reader
      (fun state => forfeited (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let settle := TerminalAudit.settlement base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let clients := normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile (CommitmentInterface.values ledger.setup.program)
        source)
    (∀ who (alternative : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).Policy),
      ∃ deviation : (ledger.sourceModel (CommitmentInterface.values
        ledger.setup.program)).BehavioralPolicy who,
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
        expect ((ledger.sourceModel (CommitmentInterface.values
          ledger.setup.program)).runBehavioral (Profile.update source who deviation)
          (instructionCount ledger.setup.program + 1))
          (fun final => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => forfeited (ledger.setup.parameterOutcome parameter state) who))) →
    IsεNash (ledger.gameForm menu)
        (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * spread)
        (ledger.clientProfile (CommitmentInterface.values ledger.setup.program) menu timing
          source) ∧
      PMF.WithinTV timing.deferralError
        ((ledger.run menu (ledger.clientProfile (CommitmentInterface.values
            ledger.setup.program) menu timing source)).bind (fun final =>
              (settle final.state).map fun payoffs =>
                (
                  (reader
                    final.state).map (fun config => (config.state, config.disqualifications)),
                      payoffs)))
        ((ledger.setup.intendedModel.runBehavioral intended
            (instructionCount ledger.setup.program + 1)).map
          (fun final => ((ledger.setup.protocolReadout final.state).map
              (fun config => (config.state, config.disqualifications)),
            fun who => (ledger.setup.protocolReadout final.state).elim 0
              (fun state => utility (ledger.setup.parameterOutcome parameter state) who)))) := by
  let : Fintype Player := Fintype.ofFinite Player
  intro forfeited base payoff settle clients firstTurn
  obtain ⟨sourceNash, _, sourceDistribution⟩ := ledger.setup.intended_forfeit_isεNash_preserved
    (CommitmentInterface.values ledger.setup.program)
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
    wellFormed parameter utility forfeit range intended source agrees ε equilibrium
  refine ⟨(isεNash_iff_εBestResponse _ _).mpr
    (ledger.isεBestResponse_clientProfile_of_firstTurn_bounds_readout (CommitmentInterface.values
      ledger.setup.program) reader parameter forfeited sample authentic deposit menu timing
        covered low
      (fun _ => spread) within ε source terminal firstTurn sourceNash), ?_⟩
  let decoded := ledger.setup.decodeBehavioralProfile
    (CommitmentInterface.values ledger.setup.program) source
  let pairUtility := fun result : State L ledger.setup.program.terminalCtx ×
      Disqualifications Player =>
    forfeited (parameter (initialState ledger.setup.program result.1),
      ⟨sourcePublicEnv result.1, result.2⟩)
  have close := compiledClients_clientPolicy_settlement_distributionError_readout
    (fun event => (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary) reader
    ledger.timely
    timing decoded terminal menu (covered source) sample authentic pairUtility
    deposit
  have readoutLaw : ((ledger.sourceModel (CommitmentInterface.values
    ledger.setup.program)).runBehavioral source
      (instructionCount ledger.setup.program + 1)).map
        (fun final => ledger.setup.protocolReadout final.state) =
      (ledger.setup.run decoded).map some :=
    ledger.setup.runBehavioralFrom_readout (CommitmentInterface.values ledger.setup.program)
      source (instructionCount ledger.setup.program + 1)
      (ledger.setup.executionProtocol
        (CommitmentInterface.values ledger.setup.program)).initHistory
      (Nat.le_refl _)
  have sourceJoint : (ledger.setup.run decoded).map (fun config =>
      (some (config.state, config.disqualifications),
        pairUtility (config.state, config.disqualifications))) =
      ((ledger.sourceModel (CommitmentInterface.values ledger.setup.program)).runBehavioral
        source (instructionCount ledger.setup.program + 1)).map
        (fun final => ((ledger.setup.protocolReadout final.state).map
          (fun config => (config.state, config.disqualifications)),
          fun who => (ledger.setup.protocolReadout final.state).elim 0
            (fun config => forfeited (ledger.setup.parameterOutcome parameter config) who))) := by
    have mapped := congrArg (PMF.map fun output :
        Option (Config Player L ledger.setup.program.terminalCtx) =>
      (output.map (fun config => (config.state, config.disqualifications)), fun who => output.elim 0
        (fun config => forfeited (ledger.setup.parameterOutcome parameter config) who))) readoutLaw
    simpa only [PMF.map_comp, Function.comp_def, Option.map_some, Option.elim_some,
      pairUtility, Setup.parameterOutcome, publicOutcome] using mapped.symm
  have projectedLaw := congrArg (PMF.map fun outcome =>
    (outcome.1.map (fun config => (config.state, config.disqualifications)), outcome.2))
      sourceDistribution
  simp only [PMF.map_comp, Function.comp_def] at projectedLaw
  rw [sourceJoint, projectedLaw] at close
  exact close

/-- The ledger-reader instance of `intended_clientProfile_isεNash_of_firstTurn_bounds_readout`. -/
theorem intended_clientProfile_isεNash_of_firstTurn_bounds {Parameter : Type}
    (wellFormed : ledger.setup.WellFormed)
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (forfeit : ℝ)
    (range : ledger.setup.TerminalPayoffSpread (CommitmentInterface.values
      ledger.setup.program) parameter utility forfeit)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (menu : (ledgerApplication ledger.setup
      ledger.setup.informationDependencies ledger.duration
      ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (covered : ∀ (source : Profile (ledger.sourceModel (CommitmentInterface.values
      ledger.setup.program)).behavioralSignature) who,
      menu.Admissible (ledgerInitialDistribution ledger.setup
        ledger.setup.informationDependencies)
        ledger.horizon
        ledger.builder who
        (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks
          ledger.bound turns timing
          (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
            (CommitmentInterface.values ledger.setup.program) source)) who))
    (low : Player → ℝ) (spread : ℝ)
    (within : ledger.SettlementRange parameter
      (forfeitUtility ledger.setup.program forfeit utility) sample deposit low (fun _ => spread))
    (intended : Profile ledger.setup.intendedModel.behavioralSignature)
    (source : Profile (ledger.sourceModel (CommitmentInterface.values
      ledger.setup.program)).behavioralSignature)
    (agrees : (ledger.setup.intendedRestriction (CommitmentInterface.values
      ledger.setup.program)).ExtendsProfile intended source)
    (terminal : FirstTurnSourceAgreement ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      ledger.horizon ledger.builder ledger.bound turns
      (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
        (CommitmentInterface.values ledger.setup.program) source))) (ε : ℝ)
    (equilibrium : IsεNash (ledger.setup.intendedModel.toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
      (fun final who => (ledger.setup.protocolReadout final.state).elim 0
        (fun state => utility (ledger.setup.parameterOutcome parameter state) who)) ε
      intended) :
    let forfeited := forfeitUtility ledger.setup.program forfeit utility
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      (fun state => forfeited (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let settle := TerminalAudit.settlement base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let clients := normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile (CommitmentInterface.values ledger.setup.program)
        source)
    (∀ who (alternative : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).Policy),
      ∃ deviation : (ledger.sourceModel (CommitmentInterface.values
        ledger.setup.program)).BehavioralPolicy who,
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
        expect ((ledger.sourceModel (CommitmentInterface.values
          ledger.setup.program)).runBehavioral (Profile.update source who deviation)
          (instructionCount ledger.setup.program + 1))
          (fun final => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => forfeited (ledger.setup.parameterOutcome parameter state) who))) →
    IsεNash (ledger.gameForm menu)
        (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * spread)
        (ledger.clientProfile (CommitmentInterface.values ledger.setup.program) menu timing
          source) ∧
      PMF.WithinTV timing.deferralError
        ((ledger.run menu (ledger.clientProfile (CommitmentInterface.values
            ledger.setup.program) menu timing source)).bind (fun final =>
              (settle final.state).map fun payoffs =>
                (
                  (ledgerReadout ledger.setup ledger.setup.informationDependencies
                    ledger.duration ledger.leaks
                    final.state).map (fun config => (config.state, config.disqualifications)),
                      payoffs)))
        ((ledger.setup.intendedModel.runBehavioral intended
            (instructionCount ledger.setup.program + 1)).map
          (fun final => ((ledger.setup.protocolReadout final.state).map
              (fun config => (config.state, config.disqualifications)),
            fun who => (ledger.setup.protocolReadout final.state).elim 0
              (fun state => utility (ledger.setup.parameterOutcome parameter state) who)))) :=
  ledger.intended_clientProfile_isεNash_of_firstTurn_bounds_readout
    (ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks)
    wellFormed parameter utility forfeit range sample authentic deposit menu timing covered low
    spread within intended source agrees terminal ε equilibrium

end LedgerSetup

end Vegas
