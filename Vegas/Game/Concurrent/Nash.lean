module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Concurrent.Deviation
public import Vegas.Game.Concurrent.OutcomeDistribution
public import GameTheory.Core.UtilityTransfer
public import GameTheoryExtensions.Analysis.Implementation
public import Vegas.Game.Graph.Charge
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Source.Intended.Game

@[expose] public section

/-! # Intended Nash equilibria on a ledger with concurrent events

The canonical source game bounds each ledger deviation. Honest ledger play has the
intended complete source-configuration law and no failed reveals, so the actual
payoff agrees with ordinary utility. Binding repair and forced source disclosure leave
the effective-opening ledger clients unchanged, allowing every intended extension.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph Ledger Interaction GameTheory SourceProgram.Setup
open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-! ## Nash implementation by ledger clients -/

/-- The intended joint law of the full source configuration and all players' payoffs. -/
def SourceProgram.Setup.intendedReadoutPayoffLaw (setup : Setup (Player := Player) (L := L))
    [Finite Player] {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) :=
  (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
    fun final =>
      let readout := setup.protocolReadout final.state
      (readout, fun who => readout.elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who))

/-- The ledger observes its actual ranked source readout and payoffs.
Its Nash condition ranges over all raw unilateral policies. -/
def ledgerNashProblem (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    (builder : (ledgerApplication setup deps duration leaks).Builder) (horizon : Nat)
    (ε : ℝ) :
    ImplementationProblem (Profile (ledgerGame setup deps duration leaks builder horizon).sig)
      (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) where
  law clients :=
    let app := ledgerApplication setup deps duration leaks
    (app.roundsFrom (ledgerInitialDistribution setup deps) builder clients horizon).map
      fun final => (rankedReadout setup deps duration leaks (app.finished final),
        setup.graphConfigPayoff deps parameter utility final.application.config)
  equilibrium := IsεNash (ledgerGame setup deps duration leaks builder horizon)
    (setup.graphConfigPayoff deps parameter utility) ε

/-- The configuration read by the graph observation is the ranked ledger readout. -/
theorem graphObservation_read_eq_rankedReadout
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
      (disqualifiedPayoff : Player → ℝ)
    (final : (ledgerApplication setup deps duration leaks).Execution) :
    (setup.graphObservation deps parameter utility disqualifiedPayoff final.application.config).1 =
      rankedReadout setup deps duration leaks
        ((ledgerApplication setup deps duration leaks).finished final) := by
  let G := compiledGraph setup deps
  let config := final.application.config
  unfold Setup.graphObservation rankedReadout ReactiveApplication.finished
  simp only [Option.bind_some]
  by_cases terminal : config.cut.Terminal
  · simp only [show final.application.config.cut.Terminal from terminal, ↓reduceDIte, ↓reduceIte]
    let ranked := rankedConfig (graph := G) config terminal
    have storeEq : ranked.store = config.store := by
      funext field
      cases field <;> rfl
    have decoded := decodeConfig?_terminal setup.program
      ⟨ranked, rankedConfig_terminal (graph := G) config terminal⟩
    rw [storeEq] at decoded
    exact decoded.symm
  · simp only [show ¬ final.application.config.cut.Terminal from terminal, ↓reduceDIte, ↓reduceIte]

/-- A terminal execution without disqualifications whose ranked readout has no failed reveal has the
same graph readout. -/
theorem graphReadout_of_ledger_clean
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    (final : (ledgerApplication setup deps duration leaks).Execution)
    (terminal : final.application.config.cut.Terminal)
    (clear : final.application.config.disqualified = ∅)
    (source : Config Player L setup.program.terminalCtx)
    (read : rankedReadout setup deps duration leaks
      ((ledgerApplication setup deps duration leaks).finished final) = some source)
    (clean : ∀ who, failedReveals setup.program who (publicOutcome setup.program source) = 0) :
    (setup.graphReadout deps ⟨final.application.config, terminal⟩).disqualified = ∅ ∧
      ∀ who, failedReveals setup.program who (publicOutcome setup.program
        (setup.graphReadout deps ⟨final.application.config, terminal⟩)) = 0 := by
  let G := compiledGraph setup deps
  let outcome : G.gameSignature.Outcome := ⟨final.application.config, terminal⟩
  let ranked := rankedConfig (graph := G) final.application.config terminal
  have storeEq : ranked.store = final.application.config.store := by
    funext field
    cases field <;> rfl
  have decoded := decodeConfig?_terminal setup.program
    ⟨ranked, rankedConfig_terminal (graph := G) final.application.config terminal⟩
  change decodeConfig? _ _ _ _ _ _ ranked.store ranked.history =
    some (setup.graphReadout deps outcome) at decoded
  rw [storeEq] at decoded
  simp only [rankedReadout, ReactiveApplication.finished, Option.bind_some,
    ite_eq_left terminal] at read
  have sourceEq : setup.graphReadout deps outcome = source :=
    Option.some.inj (decoded.symm.trans read)
  refine ⟨?_, fun who => by
    change failedReveals setup.program who
      (publicOutcome setup.program (setup.graphReadout deps outcome)) = 0
    rw [sourceEq]
    exact clean who⟩
  change ranked.disqualified = ∅
  rw [disqualified_rankedConfig]
  exact clear

/-- When payoffs charge failures, effective-opening prescribed clients of every intended
extension preserve its Nash error for the comparison payoff against all raw ledger policies.
No disclosure premise is required of the extension. -/
theorem ledger_compileIntendedExtension_isεNash_of_charge
    (setup : Setup (Player := Player) (L := L)) [Finite Player]
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (compiledGraph setup deps).RevealRelaxedOrdered)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    {utility charged : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (charge : setup.ChargesFailures parameter charged utility disqualifiedPayoff)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    {horizon turns : Nat}
    (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat)
    {delay : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (meets : MeetsDeadlines (ledgerTimeouts setup deps duration) delay bound) :
    let admission := CommitmentInterface.forfeiture setup.program
    let source := setup.decodeBehavioralProfile admission target
    let clients := turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns
      firstTurnTiming
      (effectiveOpening (compilePrescribedProfile setup.program deps source))
    IsεNash (ledgerGame setup deps duration leaks builder horizon)
      (setup.graphConfigPayoff deps parameter charged) ε clients := by
  classical
  intro admission source clients
  let app := ledgerApplication setup deps duration leaks
  let forced := setup.disclosingSourceProfile target
  let repaired := setup.submittedSourceProfile forced
  let repairedSource := setup.decodeBehavioralProfile admission repaired
  let reference := setup.informationGraph.submitProfile
    (compileEventProfile setup.program repairedSource)
  let repairedClients := turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns
    firstTurnTiming
    (effectiveOpening ((compiledGraph setup deps).prefixProfile reference))
  let gameOnLedger := ledgerGame setup deps duration leaks builder horizon
  let G := compiledGraph setup deps
  let sourceGame := setup.informationGraph.gameForm
    (setup.graphInputs setup.informationDependencies) setup.informationGraph.canonicalScheduler
  let sourceProfile := setup.informationGraph.prefixProfile reference
  let sourceUtility := fun outcome : sourceGame.sig.Outcome => fun who =>
    setup.graphPayoff setup.informationDependencies parameter utility disqualifiedPayoff who
      outcome.1
  let ledgerUtility := setup.graphConfigPayoff deps parameter charged
  have repairedAgrees : (setup.intendedRestriction admission).ExtendsProfile intended repaired :=
    setup.submittedSourceProfile_extends wellFormed intended forced
      (setup.disclosingSourceProfile_extends intended target agrees)
  have repairedSubmits : ∀ who, SourceProgram.SubmitsBindings setup.program
      (repairedSource who) := setup.submittedSourceProfile_submits forced
  have repairedDisclosing : ∀ who, Disclosing setup.program (repairedSource who) :=
    fun who => setup.submittedSourceProfile_disclosing forced who
      (setup.disclosingSourceProfile_disclosing target who)
  have clientsEq : repairedClients = clients := by
    change turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns
      firstTurnTiming
      (effectiveOpening (compilePrescribedProfile setup.program deps repairedSource)) = clients
    dsimp only [repairedSource, repaired, admission, source, clients]
    rw [setup.decodeBehavioralProfile_submittedSourceProfile,
      compilePrescribedProfile_submitBindings,
      setup.decodeBehavioralProfile_disclosingSourceProfile,
      effectiveOpening_compilePrescribedProfile_forceDisclose]
  have infoRelaxed : setup.informationGraph.RevealRelaxedOrdered :=
    setup.dataflowGraph.sequentialize_barrierOrdered.revealRelaxedOrdered
  have sourceNash : IsεNash sourceGame sourceUtility ε sourceProfile :=
    setup.isεNash_compileIntendedExtension setup.informationDependencies infoRelaxed finite
      wellFormed parameter utility disqualifiedPayoff
      charge.floor
      intended repaired repairedAgrees repairedDisclosing ε equilibrium
      setup.informationGraph.canonicalScheduler
  have ledgerDistribution := ledger_compileIntendedExtension_distribution
    (turns := turns) setup deps relaxed
    wellFormed parameter utility disqualifiedPayoff intended target agrees duration leaks
    builder bound timely meets
  have graphLaw := setup.compileIntendedExtension_distribution setup.informationDependencies
    infoRelaxed
    wellFormed parameter utility disqualifiedPayoff intended repaired repairedAgrees
    repairedDisclosing setup.informationGraph.canonicalScheduler
  have ledgerClean (final : app.Execution)
      (supported : final ∈ (app.roundsFrom (ledgerInitialDistribution setup deps) builder clients
        horizon).support) : ledgerUtility final.application.config =
        fun who => setup.graphPayoff deps parameter utility disqualifiedPayoff who
          final.application.config := by
    obtain ⟨terminal, clear, source, read, clean⟩ := ledgerDistribution.1 final supported
    obtain ⟨sourceClear, sourceClean⟩ := graphReadout_of_ledger_clean setup deps duration leaks
      final terminal clear source read clean
    funext who
    exact (congrFun (setup.graphConfigPayoff_terminal deps parameter charged _ terminal) who).trans
      (setup.graphTerminalPayoff_eq_graphPayoff_of_clean deps parameter charge
        ⟨final.application.config, terminal⟩ who (by rw [sourceClear]; exact Finset.notMem_empty _)
          sourceClean)
  have honestLaw : ((gameOnLedger.play clients).map fun config =>
      ((setup.graphObservation deps parameter utility disqualifiedPayoff config).1,
        ledgerUtility config)) =
      (sourceGame.play sourceProfile).map fun outcome =>
        (some (setup.graphReadout setup.informationDependencies outcome),
          sourceUtility outcome) := by
    change ((app.roundsFrom (ledgerInitialDistribution setup deps) builder clients horizon).map
      (fun final => final.application.config)).map _ = _
    rw [PMF.map_comp]
    have same : (app.roundsFrom (ledgerInitialDistribution setup deps) builder clients
      horizon).map
        (fun final => ((setup.graphObservation deps parameter utility disqualifiedPayoff
          final.application.config).1, ledgerUtility final.application.config)) =
        (app.roundsFrom (ledgerInitialDistribution setup deps) builder clients horizon).map
          (fun final => setup.graphObservation deps parameter utility disqualifiedPayoff
            final.application.config) := by
      apply map_congr_on_support _
      intro final supported
      exact Prod.ext rfl (ledgerClean final supported)
    exact same.trans (ledgerDistribution.2.trans graphLaw.symm)
  have ledgerIntegral (who : Player) (law : PMF G.Config) :
      UtilityIntegrable ledgerUtility who law := by
    obtain ⟨payoffBound, _, bounded⟩ := setup.graphConfigPayoff_abs_bound deps parameter charge who
    exact payoffIntegrable_of_bounded law _ bounded
  have sourceIntegral (who : Player) (law : PMF sourceGame.sig.Outcome) :
      UtilityIntegrable sourceUtility who law := by
    obtain ⟨payoffBound, _nonnegative, bounded⟩ := setup.graphPayoff_abs_bound
      setup.informationDependencies parameter charge who
    exact payoffIntegrable_of_bounded law _ (fun outcome => bounded outcome.1)
  have sourceExpect (players : setup.informationGraph.BehavioralProfile) (who : Player) :
      expect (sourceGame.play players) (fun outcome => sourceUtility outcome who) =
        expect ((setup.graphInputs setup.informationDependencies).bind
          (setup.informationGraph.runPolicies setup.informationGraph.canonicalScheduler players))
          (setup.graphPayoff setup.informationDependencies parameter utility
            disqualifiedPayoff who) := by
    have law := congrArg (fun law => expect law (setup.graphPayoff setup.informationDependencies
      parameter utility disqualifiedPayoff who))
      (setup.informationGraph.gameForm_play_map_val
        (setup.graphInputs setup.informationDependencies)
        setup.informationGraph.canonicalScheduler players)
    simp only [expect_map, Function.comp_def] at law
    exact law
  apply GameForm.isεNash_of_deviation_bounds (source := sourceGame) (target := gameOnLedger)
    sourceProfile clients
    (sourceUtility := sourceUtility) (targetUtility := ledgerUtility) _ _ ε sourceNash
  · intro who _hasExpectation
    refine ⟨(ledgerIntegral who _).hasExpectation, ?_⟩
    rw [extendedExpectedUtility_eq (ledgerIntegral who _),
      extendedExpectedUtility_eq (sourceIntegral who _)]
    have values := congrArg (fun law => expect law (fun observed => observed.2 who)) honestLaw
    simp only [expect_map, Function.comp_def] at values
    exact congrArg (fun value : ℝ => (value : EReal)) values
  · intro who replacement
    obtain ⟨policy, compared⟩ := ClientDeviation.bounded {
      deps, duration, leaks, horizon, builder, bound, turns, wellFormed, relaxed, timely
      meets, intended, target := repaired, agrees := repairedAgrees, submits := repairedSubmits
      disclosing := repairedDisclosing, parameter, utility, charged, disqualifiedPayoff, charge
      deviator := who, deviation := replacement }
    change expect (app.roundsFrom (ledgerInitialDistribution setup deps) builder
      (Function.update repairedClients who replacement) horizon)
      (fun final => ledgerUtility final.application.config who) ≤ _ at compared
    rw [clientsEq] at compared
    refine ⟨policy, fun _hasExpectation => ⟨(ledgerIntegral who _).hasExpectation, ?_⟩⟩
    rw [extendedExpectedUtility_eq (ledgerIntegral who _),
      extendedExpectedUtility_eq (sourceIntegral who _)]
    apply EReal.coe_le_coe_iff.mpr
    change expect ((app.roundsFrom (ledgerInitialDistribution setup deps) builder
      (Function.update clients who replacement) horizon).map
        (fun final => final.application.config)) (fun config => ledgerUtility config who) ≤ _
    rw [expect_map]
    exact compared.trans_eq (sourceExpect (Function.update sourceProfile who policy) who).symm

end Vegas
