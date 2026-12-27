module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveFiniteAssessment
public import Vegas.Game.Nash.DeviationBound
public import Vegas.Game.Ledger.TurnSettlement
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Approximate Nash correspondence on the bounded raw ledger

The source commitment interface may independently admit failed binding choices
at each site. The bounded raw response menu (`Vegas.LedgerSetup.rawMenu`) admits every
ledger response within the ledger's message bounds, including every packet
error. It admits the turn-counted clients of every source profile
(`Vegas.LedgerSetup.rawMenu_admits`): each client completes its
turn-counted policy by silence after its own off-policy responses
(`Vegas.compiledClient`), and on every bounded raw history where its
own responses follow that policy, its canonical decisions fit the bounds
(`Vegas.compiledClient_raw_admissible`). This uses only the
ledger's own fields: binding-value coverage, initial candidate values and
candidate capacity.

Hence the approximate Nash correspondence holds on the audited bounded raw
ledger for every timely builder, with no admissibility premise
(`Vegas.LedgerSetup.isεNash_rawClientProfile_approximate`). With first-turn
timing, prescribed payoffs agree, each source deviation compiles with the same
payoff, and each raw deviation is bounded by a source deviation. The
correspondence preserves the same `ε`
(`Vegas.LedgerSetup.isεNash_firstTurnClientProfile_iff`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]

namespace LedgerSetup

variable (ledger : LedgerSetup Player L)
  (admission : CommitmentInterface ledger.setup.program)

theorem isεNash_rawClientProfile_approximate {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (low : Player → ℝ) (range : ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => range))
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
    (IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source →
      IsεNash (ledger.gameForm ledger.rawMenu)
        (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * range)
        (ledger.clientProfile admission ledger.rawMenu timing source)) ∧
    (IsεNash (ledger.gameForm ledger.rawMenu)
        (fun history who => payoff history.state who) ε
        (ledger.clientProfile admission ledger.rawMenu timing source) →
      IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        (ε + 2 * timing.deferralError * range) source) :=
  ledger.isεNash_clientProfile_approximate admission parameter utility sample authentic
    deposit nonnegative
    ledger.rawMenu timing (ledger.rawMenu_admits admission timing) low range within ε source

/-- Every commitment interface preserves the exact joint law of typed terminal
store and realized settlement when clients act at their first opportunities.
Every admitted binding choice incurs no audit charge on the prescribed execution. -/
theorem firstTurnClientProfile_settlement_distribution {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      (fun state => utility (ledger.setup.parameterOutcome parameter state))
    let settle := TerminalAudit.settlement base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    ((ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).bind
          fun final =>
        (settle final.state).map fun payoffs =>
          ((ledgerReadout ledger.setup ledger.setup.informationDependencies
            ledger.duration ledger.leaks
            final.state).map (fun config => (config.state, config.disqualifications)), payoffs)) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile
        admission source)).map
        (fun config => (some (config.state, config.disqualifications),
          utility (ledger.setup.parameterOutcome parameter config))) := by
  intro base settle
  have close := compiledClients_clientPolicy_settlement_distributionError
    (fun event => (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
    ledger.timely
    firstTurnTiming
    (ledger.setup.decodeBehavioralProfile admission
      source)
    (firstTurn_readout_distribution ledger.setup ledger.leaks ledger.timely ledger.meets
      turns _ (fun _ => BehavioralPolicy.normalizeDisclosures_authentic _ _))
    ledger.rawMenu
    (ledger.rawMenu_admits admission (firstTurnTiming (turns := turns)) source)
    sample authentic (fun result => utility
      (parameter (initialState ledger.setup.program result.1),
        ⟨sourcePublicEnv result.1, result.2⟩)) deposit
  simp only [firstTurnTiming_deferralError] at close
  exact close.eq_of_zero

/-- Prescribed first-turn play has the source expected payoff, including authentic settlement. -/
theorem firstTurnClientProfile_value {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ)
    (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) (who : Player) :
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      (fun state => utility (ledger.setup.parameterOutcome parameter state))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    expect (ledger.run ledger.rawMenu (ledger.clientProfile admission ledger.rawMenu
      (firstTurnTiming (turns := turns)) source))
      (fun history => payoff history.state who) =
      expect ((ledger.sourceModel admission).runBehavioral source
        (instructionCount ledger.setup.program + 1)) (fun history =>
          (ledger.setup.protocolReadout history.state).elim 0
            (fun final => utility (ledger.setup.parameterOutcome parameter final) who)) := by
  intro base payoff
  let auditView := (auditObservation (ledgerTimeouts ledger.setup
    ledger.setup.informationDependencies ledger.duration)) ledger.leaks
  let audit := compiledAudit ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks sample
  have : Finite ((ledger.rawMenu.protocol (initialDistribution ledger.setup)
      ledger.horizon ledger.builder).History) :=
    ledger.rawMenu.finite_history _ _ _
  have settled := congrArg (PMF.map Prod.snd)
    (ledger.firstTurnClientProfile_settlement_distribution admission parameter utility sample
      authentic deposit turns source)
  have law : (ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
          (firstTurnTiming (turns := turns)) source)).bind
      (fun final => TerminalAudit.settlement base auditView audit deposit final.state) =
    (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
      (fun final => utility (ledger.setup.parameterOutcome parameter final)) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
      show (fun p : Player → ℝ => p) = id from rfl, PMF.map_id] at settled
    exact settled
  have value := congrArg (fun distribution => expect distribution (fun p => p who)) law
  rw [TerminalAudit.expect_bind_settlement _ (Set.toFinite _) _, expect_map] at value
  have original := ledger.setup.runBehavioralFrom_readout admission source
    (instructionCount ledger.setup.program + 1)
    (ledger.setup.executionProtocol admission).initHistory le_rfl
  have sourceValue := congrArg (fun distribution => expect distribution (fun readout =>
    readout.elim 0 fun config => utility (ledger.setup.parameterOutcome parameter config)
      who)) original
  simp only [expect_map] at sourceValue
  exact value.trans sourceValue.symm

/-- **Exact Nash correspondence on the bounded raw ledger, for every timely
builder.** For every authentic audit and every
nonnegative deposit, the first-turn clients of a source profile, which make
each source decision at the owner's first opportunity, are an `ε`-Nash
equilibrium of the bounded raw response menu for the audited payoff exactly when
the source profile is an `ε`-Nash equilibrium of the source protocol model, for
every `ε`. Finiteness of the two games suffices for arbitrary real-valued utilities. -/
theorem isεNash_firstTurnClientProfile_iff {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (turns : Nat)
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
    IsεNash (ledger.gameForm ledger.rawMenu)
        (fun history who => payoff history.state who) ε
        (ledger.clientProfile admission ledger.rawMenu (firstTurnTiming (turns := turns))
          source) ↔
      IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source := by
  intro base payoff
  let timing : TurnTiming ledger.setup.informationGraph turns := firstTurnTiming
  let sourceForm := (ledger.sourceModel admission).toBehavioralGameForm
    (instructionCount ledger.setup.program + 1)
  let ledgerForm := ledger.gameForm ledger.rawMenu
  let sourcePayoff : sourceForm.sig.Outcome → Player → ℝ :=
    fun final who => (ledger.setup.protocolReadout final.state).elim 0
      (fun state => utility (ledger.setup.parameterOutcome parameter state) who)
  let ledgerPayoff : ledgerForm.sig.Outcome → Player → ℝ :=
    fun final who => payoff final.state who
  let compiled := ledger.clientProfile admission ledger.rawMenu timing
  have : Finite sourceForm.sig.Outcome := ledger.setup.finite_history
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values) admission
  have : Finite ledgerForm.sig.Outcome :=
    ledger.rawMenu.finite_history (initialDistribution ledger.setup) ledger.horizon
      ledger.builder
  have honest (profile : Profile sourceForm.sig) (who : Player) :
      expect (ledgerForm.play (compiled profile)) (ledgerPayoff · who) =
        expect (sourceForm.play profile) (sourcePayoff · who) :=
    ledger.firstTurnClientProfile_value admission parameter utility sample authentic deposit
      turns profile who
  change IsεNash ledgerForm ledgerPayoff ε (compiled source) ↔
    IsεNash sourceForm sourcePayoff ε source
  constructor
  · intro equilibrium
    have reflected := GameForm.isεNash_of_expected_gain_coverage
      (target := sourceForm) (targetUtility := sourcePayoff) (candidate := source) (error := 0)
      equilibrium (by
        intro who replacement
        refine ⟨compiled (Profile.update source who replacement) who, ?_⟩
        rw [ledger.clientProfile_update admission ledger.rawMenu timing source who replacement,
          honest, honest, add_zero])
    simpa only [add_zero] using reflected
  · intro equilibrium
    have preserved := GameForm.isεNash_of_expected_gain_coverage
      (target := ledgerForm) (targetUtility := ledgerPayoff) (candidate := compiled source)
      (error := 0) equilibrium (by
        intro who replacement
        let clients := normalizeDisclosureProfile ledger.setup.program
          (ledger.setup.decodeBehavioralProfile admission source)
        let app := application ledger.setup ⟨ledger.duration⟩ ledger.leaks
        let players := compiledClient ledger.setup ledger.setup.informationDependencies
          ledger.duration ledger.leaks ledger.bound turns timing clients
        let alternative := app.decodePolicy (ledger.rawMenu.embedPolicy
          (initialDistribution ledger.setup) ledger.horizon ledger.builder who replacement)
        have states := ledger.rawMenu.run_restrict_update_eq_roundsFrom
          (initialDistribution ledger.setup) ledger.horizon ledger.builder players
          (ledger.rawMenu_admits admission timing source) who replacement
        rw [compiledClient_deviation_roundsFrom ledger.builder ledger.bound turns
          timing clients who alternative ledger.horizon] at states
        have value := congrArg (fun distribution => expect distribution (payoff · who)) states
        rw [expect_map] at value
        obtain ⟨_, original, bound⟩ := ledger.firstTurn_deviation_bound admission parameter utility
          sample deposit nonnegative source who alternative
        refine ⟨original, ?_⟩
        rw [add_zero, honest]
        exact sub_le_sub_right (value.trans_le bound) _)
    simpa only [add_zero] using preserved

end LedgerSetup

end Vegas
