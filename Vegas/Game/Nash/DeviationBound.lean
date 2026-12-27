module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.IntendedApproximate
public import Vegas.Game.Nash.DeviationReadout
public import Vegas.Game.Ledger.ChoiceSupport
public import GameTheory.Math.Probability.ExpectationMap
public import GameTheory.Math.Probability.ExpectationAlgebra
public import Vegas.Source.Choice.ValueBindingAdmission
public import Vegas.Source.Choice.BindingNormalization

@[expose] public section

/-! # The first-turn deviation bound under any timely builder

Against the first-turn clients of a source profile, under a builder
that is timely, every ledger policy of one player has the
typed outcome law of a source deviation that may bind failure
(`Vegas.asyncDeviation_readout_distribution`). Binding failure buys a pure policy
nothing when its value-binding normalization preserves the joint initial
law of parameter, outcome and disqualifications. Every policy
is a mixture of pure ones (`Vegas.SourceProgram.exists_pureMixture_run`). With a
nonnegative deposit, audit charges only lower the realized payoff. Hence every
ledger policy against the first-turn clients has audited expected payoff at
most that of a source deviation of the same player
(`Vegas.LedgerSetup.firstTurn_deviation_bound`).

This discharges the hypothesis of
`Vegas.LedgerSetup.isεBestResponse_clientProfile_of_firstTurn_bounds`: for every
timely builder, a source `ε`-Nash equilibrium has turn-counted clients that
are an `(ε + 2 * δ * R)`-Nash equilibrium of every admitting response menu on
the audited raw ledger (`Vegas.LedgerSetup.isεNash_clientProfile`), and
with the reflection this is an approximate correspondence
(`Vegas.LedgerSetup.isεNash_clientProfile_approximate`). The
forward direction needs no audit coverage: it holds for every authentic audit
and every nonnegative deposit.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

namespace LedgerSetup

variable [Finite Player] (ledger : LedgerSetup Player L)
  (admission : CommitmentInterface ledger.setup.program)

/-- **The first-turn deviation bound.** If the builder is timely, for
every authentic audit and every nonnegative deposit, every ledger policy of
one player against the first-turn clients of a source profile has audited
expected payoff at most that of some source deviation of the same player. Its
typed outcome law is that of a source deviation whose bindings may fail
(`Vegas.asyncDeviation_readout_distribution`); failure buys nothing, and charges only
lower the payoff. Finite actual source support supplies integrability without a
uniform utility bound. -/
theorem firstTurn_deviation_bound {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    {turns : Nat} (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (who : Player)
    (alternative : (ledgerApplication ledger.setup ledger.setup.informationDependencies
      ledger.duration
      ledger.leaks).Policy) :
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      (fun config => utility (ledger.setup.parameterOutcome parameter config))
    let payoff := TerminalAudit.utility base
      ((auditObservation (ledgerTimeouts ledger.setup
        ledger.setup.informationDependencies ledger.duration))
        ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) deposit
    let clients := normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission source)
    let law := ((ledgerApplication ledger.setup ledger.setup.informationDependencies
        ledger.duration
        ledger.leaks).roundsFrom (ledgerInitialDistribution ledger.setup
          ledger.setup.informationDependencies)
          ledger.builder (Function.update (compiledTurnPolicy ledger.setup
            ledger.setup.informationDependencies
            ledger.duration ledger.leaks ledger.bound turns
            firstTurnTiming clients)
              who alternative)
          ledger.horizon).map (ledgerApplication ledger.setup
            ledger.setup.informationDependencies ledger.duration
            ledger.leaks).finished
    PayoffIntegrable law (fun final => payoff final who) ∧
    ∃ deviation : (ledger.sourceModel admission).BehavioralPolicy who,
      expect law (fun final => payoff final who) ≤
      expect ((ledger.sourceModel admission).runBehavioral (Profile.update source who deviation)
        (instructionCount ledger.setup.program + 1))
        (fun final => (ledger.setup.protocolReadout final.state).elim 0
          (fun config => utility (ledger.setup.parameterOutcome parameter config) who)) := by
  let : Fintype Player := Fintype.ofFinite Player
  intro base payoff clients lawOfPlay
  classical
  let app := ledgerApplication ledger.setup ledger.setup.informationDependencies
    ledger.duration ledger.leaks
  let decoded := ledger.setup.decodeBehavioralProfile admission source
  let value := fun outcome : Option (Config Player L ledger.setup.program.terminalCtx) =>
    outcome.elim 0 (fun config => utility (ledger.setup.parameterOutcome parameter config) who)
  let pairValue := fun outcome : Option (State L ledger.setup.program.terminalCtx ×
      Disqualifications Player) => outcome.elim 0 fun result =>
    utility (parameter (initialState ledger.setup.program result.1),
      ⟨sourcePublicEnv result.1, result.2⟩) who
  let readPair := fun final : app.ProtocolState =>
    (ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks final).map
      (fun config => (config.state, config.disqualifications))
  let onLedger := ((app.roundsFrom (ledgerInitialDistribution ledger.setup
    ledger.setup.informationDependencies) ledger.builder
    (Function.update (compiledTurnPolicy ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks
      ledger.bound turns firstTurnTiming clients) who
      alternative) ledger.horizon).map app.finished)
  obtain ⟨policy, law⟩ := asyncDeviation_readout_distribution ledger.setup ledger.leaks
    ledger.timely ledger.meets turns decoded who alternative
  let original := ledger.setup.run (Function.update decoded who policy)
  have ledgerDistribution : onLedger.map readPair =
      original.map (fun config => some (config.state, config.disqualifications)) := by
    simpa only [onLedger, readPair, original, decoded, clients, PMF.map_comp, Function.comp_def]
      using law
  have finite : ledger.setup.program.FiniteBindingTypes :=
    finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values
  have sourceIntegrable : PayoffIntegrable original
      (fun config => utility (ledger.setup.parameterOutcome parameter config) who) :=
    payoffIntegrable_of_finite_support _ _ (ledger.setup.run_support_finite _
      (FiniteBindingTypes.profileFiniteSupport ledger.setup.program finite _))
  have mappedIntegrable : PayoffIntegrable (onLedger.map readPair) pairValue := by
    rw [ledgerDistribution]
    apply (payoffIntegrable_map_iff _ _ _).2
    simpa only [pairValue, Function.comp_def, Option.elim_some, Setup.parameterOutcome,
      publicOutcome] using sourceIntegrable
  have baseValue : (fun final => base final who) = pairValue ∘ readPair := by
    funext final
    dsimp only [base, ledgerBaseUtility, pairValue, readPair, Function.comp_def]
    cases ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks final <;>
      rfl
  have baseIntegrable : PayoffIntegrable onLedger (fun final => base final who) := by
    rw [baseValue]
    exact (payoffIntegrable_map_iff readPair onLedger pairValue).1 mappedIntegrable
  have chargeIntegrable : PayoffIntegrable onLedger (fun final =>
      TerminalAudit.charge
        ((auditObservation (ledgerTimeouts ledger.setup
          ledger.setup.informationDependencies ledger.duration))
          ledger.leaks)
        (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks sample)
        final who * deposit who) := by
    simpa only [mul_comm] using payoffIntegrable_const_mul (c := deposit who)
      (TerminalAudit.payoffIntegrable_charge onLedger
        ((auditObservation (ledgerTimeouts ledger.setup
          ledger.setup.informationDependencies ledger.duration))
          ledger.leaks)
        (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
          ledger.leaks sample) who)
  have charged : expect onLedger (fun final => payoff final who) ≤
      expect onLedger (fun final => base final who) := by
    apply expect_mono _ (payoffIntegrable_sub baseIntegrable chargeIntegrable) baseIntegrable
    intro final _
    exact sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ final who).1
      (nonnegative who))
  have ledgerValue : expect onLedger (fun final => base final who) =
      expect original (fun config => utility (ledger.setup.parameterOutcome parameter config)
        who) := by
    rw [baseValue]
    have mapped := congrArg (fun distribution => expect distribution pairValue) ledgerDistribution
    simpa only [expect_map, Function.comp_def, pairValue, Option.elim_some,
      Setup.parameterOutcome, publicOutcome] using mapped
  obtain ⟨better, valueBinding, improved⟩ :=
    ledger.setup.exists_valueBinding_parameter_expect_ge finite parameter
      (fun outcome => utility outcome who) decoded who policy
  have allowed : better.Admitted ledger.setup.program admission :=
    BehavioralPolicy.admitted_of_valueBinding ledger.setup.program better valueBinding admission
  refine ⟨payoffIntegrable_sub baseIntegrable chargeIntegrable,
    (ledger.setup.behavioralPolicyEquiv admission who) ⟨better, allowed⟩, ?_⟩
  have readout : ((ledger.sourceModel admission).runBehavioral (Profile.update source who
      ((ledger.setup.behavioralPolicyEquiv admission who) ⟨better, allowed⟩))
      (instructionCount ledger.setup.program + 1)).map
        (fun final => ledger.setup.protocolReadout final.state) =
      (ledger.setup.run (Function.update decoded who better)).map some := by
    have readoutLaw := ledger.setup.runBehavioralFrom_readout admission
      (Profile.update source who ((ledger.setup.behavioralPolicyEquiv admission who)
        ⟨better, allowed⟩)) (instructionCount ledger.setup.program + 1)
      (ledger.setup.executionProtocol admission).initHistory (Nat.le_refl _)
    rw [ledger.setup.decodeBehavioralProfile_update admission source who better allowed]
      at readoutLaw
    exact readoutLaw
  have sourceValue := congrArg (fun distribution => expect distribution value) readout
  simp only [expect_map, Function.comp_def] at sourceValue
  change expect onLedger (fun final => payoff final who) ≤ _
  calc expect onLedger (fun final => payoff final who)
      ≤ expect onLedger (fun final => base final who) := charged
    _ = _ := ledgerValue
    _ ≤ _ := improved
    _ = _ := by
      rw [sourceValue]
      rfl

/-- **Approximate Nash transfer under any timely builder.** For every authentic audit and every
nonnegative deposit, if a source profile is an `ε`-Nash equilibrium of the source protocol model,
its turn-counted clients are an `(ε + 2 * δ * R)`-Nash equilibrium of every response menu that
admits every profile's clients, for the audited payoff. Here `δ` is the product deferral error of
the turn timing and every realized payoff value, charged or not, lies in an interval of length `R`.
-/
theorem isεNash_clientProfile {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (menu : (ledgerApplication ledger.setup ledger.setup.informationDependencies ledger.duration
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
    IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source →
      IsεNash (ledger.gameForm menu)
        (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * range)
        (ledger.clientProfile admission menu timing source) := by
  let : Fintype Player := Fintype.ofFinite Player
  intro base payoff equilibrium
  apply (isεNash_iff_εBestResponse _ _).mpr
  exact ledger.isεBestResponse_clientProfile_of_firstTurn_bounds admission parameter utility sample
    authentic deposit menu timing covered low (fun _ => range) within ε source
    (firstTurn_readout_distribution ledger.setup ledger.leaks ledger.timely ledger.meets
      turns _ (fun _ => BehavioralPolicy.normalizeDisclosures_authentic _ _))
    (fun who alternative => (ledger.firstTurn_deviation_bound admission
      parameter utility sample deposit nonnegative source who alternative).2) equilibrium

/-- **Approximate Nash correspondence under any timely builder.** For every authentic audit and
every nonnegative deposit, a source `ε`-Nash equilibrium has turn-counted clients that are an `(ε +
2 * δ * R)`-Nash equilibrium of every admitting response menu for the audited payoff, and conversely
a ledger `ε`-Nash equilibrium of the clients comes from a source `(ε + 2 * δ * R)`-Nash equilibrium.
-/
theorem isεNash_clientProfile_approximate {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
      PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (menu : (ledgerApplication ledger.setup ledger.setup.informationDependencies ledger.duration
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
      IsεNash (ledger.gameForm menu)
        (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * range)
        (ledger.clientProfile admission menu timing source)) ∧
    (IsεNash (ledger.gameForm menu)
        (fun history who => payoff history.state who) ε
        (ledger.clientProfile admission menu timing source) →
      IsεNash ((ledger.sourceModel admission).toBehavioralGameForm
        (instructionCount ledger.setup.program + 1))
        (fun final who => (ledger.setup.protocolReadout final.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        (ε + 2 * timing.deferralError * range) source) :=
  ⟨ledger.isεNash_clientProfile admission parameter utility sample authentic deposit
    nonnegative menu
      timing covered low range within ε source,
    fun onLedger => (isεNash_iff_εBestResponse _ _).mpr
      (ledger.isεBestResponse_of_clientProfile admission parameter utility sample authentic
        deposit menu timing covered low (fun _ => range) within ε source onLedger)⟩

end LedgerSetup

end Vegas
