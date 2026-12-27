module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Concurrent.Deviation
public import Vegas.Game.Concurrent.OutcomeDistribution
public import GameTheory.Core.UtilityTransfer
public import GameTheoryExtensions.Analysis.Implementation
public import Vegas.Game.Graph.Charge
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Source.IntendedGame

@[expose] public section

/-! # Intended Nash equilibrium on the native source-prefix service

The canonical source game bounds each native deviation. Honest native play has the
intended complete source-configuration law and no failed reveals, so the actual
payoff agrees with ordinary utility. Binding repair and forced source disclosure leave
the effective-opening physical clients unchanged, allowing every intended extension.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory SourceProgram.Setup
open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-! ## Nash implementation by native ledger clients -/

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

/-- The native ledger observes its actual ranked source readout and payoffs.
Its Nash condition ranges over all raw unilateral policies. -/
def nativeNashProblem (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler) (horizon : Nat)
    (ε : ℝ) :
    ImplementationProblem (Profile (serviceGame setup deps duration leaks scheduler horizon).sig)
      (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ)) where
  law clients :=
    let app := serviceApplication setup deps duration leaks
    (app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients horizon).map
      fun final => (serviceRankedReadout setup deps duration leaks (app.finished final),
        setup.graphConfigPayoff deps parameter utility final.application.config)
  equilibrium := IsεNash (serviceGame setup deps duration leaks scheduler horizon)
    (setup.graphConfigPayoff deps parameter utility) ε

/-- The configuration read by the graph observation is the ranked service readout. -/
theorem graphObservation_read_eq_serviceRankedReadout
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
      (disqualifiedPayoff : Player → ℝ)
    (final : (serviceApplication setup deps duration leaks).Execution) :
    (setup.graphObservation deps parameter utility disqualifiedPayoff final.application.config).1 =
      serviceRankedReadout setup deps duration leaks
        ((serviceApplication setup deps duration leaks).finished final) := by
  let G := serviceGraph setup deps
  let config := final.application.config
  unfold Setup.graphObservation serviceRankedReadout ReactiveApplication.finished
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
theorem graphReadout_of_native_clean
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (final : (serviceApplication setup deps duration leaks).Execution)
    (terminal : final.application.config.cut.Terminal)
    (clear : final.application.config.disqualified = ∅)
    (source : Config Player L setup.program.terminalCtx)
    (read : serviceRankedReadout setup deps duration leaks
      ((serviceApplication setup deps duration leaks).finished final) = some source)
    (clean : ∀ who, failedReveals setup.program who (publicOutcome setup.program source) = 0) :
    (setup.graphReadout deps ⟨final.application.config, terminal⟩).disqualified = ∅ ∧
      ∀ who, failedReveals setup.program who (publicOutcome setup.program
        (setup.graphReadout deps ⟨final.application.config, terminal⟩)) = 0 := by
  let G := serviceGraph setup deps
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
  simp only [serviceRankedReadout, ReactiveApplication.finished, Option.bind_some,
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
extension preserve its Nash error for the comparison payoff against all raw native policies.
No disclosure premise is required of the extension. -/
theorem native_compileIntendedExtension_isεNash_of_charge
    (setup : Setup (Player := Player) (L := L)) [Finite Player]
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered)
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
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    {horizon turns : Nat}
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat)
    {delay : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound) :
    let admission := CommitmentInterface.forfeiture setup.program
    let source := setup.decodeBehavioralProfile admission target
    let clients := turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
      firstTurnTiming
      (effectiveOpening (compilePrescribedProfile setup.program deps source))
    IsεNash (serviceGame setup deps duration leaks scheduler horizon)
      (setup.graphConfigPayoff deps parameter charged) ε clients := by
  classical
  intro admission source clients
  let app := serviceApplication setup deps duration leaks
  let forced := setup.disclosingSourceProfile target
  let repaired := setup.submittedSourceProfile forced
  let repairedSource := setup.decodeBehavioralProfile admission repaired
  let reference := setup.informationGraph.submitProfile
    (compileEventProfile setup.program repairedSource)
  let repairedClients := turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
    firstTurnTiming
    (effectiveOpening ((serviceGraph setup deps).prefixProfile reference))
  let nativeGame := serviceGame setup deps duration leaks scheduler horizon
  let G := serviceGraph setup deps
  let sourceGame := setup.informationGraph.gameForm
    (setup.graphInputs setup.informationDependencies) setup.informationGraph.canonicalScheduler
  let sourceProfile := setup.informationGraph.prefixProfile reference
  let sourceUtility := fun outcome : sourceGame.sig.Outcome => fun who =>
    setup.graphPayoff setup.informationDependencies parameter utility disqualifiedPayoff who
      outcome.1
  let nativeUtility := setup.graphConfigPayoff deps parameter charged
  have repairedAgrees : (setup.intendedRestriction admission).ExtendsProfile intended repaired :=
    setup.submittedSourceProfile_extends wellFormed intended forced
      (setup.disclosingSourceProfile_extends intended target agrees)
  have repairedSubmits : ∀ who, SourceProgram.SubmitsBindings setup.program
      (repairedSource who) := setup.submittedSourceProfile_submits forced
  have repairedDisclosing : ∀ who, Disclosing setup.program (repairedSource who) :=
    fun who => setup.submittedSourceProfile_disclosing forced who
      (setup.disclosingSourceProfile_disclosing target who)
  have clientsEq : repairedClients = clients := by
    change turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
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
  have nativeDistribution := native_compileIntendedExtension_distribution
    (turns := turns) setup deps relaxed
    wellFormed parameter utility disqualifiedPayoff intended target agrees duration leaks
    scheduler bound contract timely
  have graphLaw := setup.compileIntendedExtension_distribution setup.informationDependencies
    infoRelaxed
    wellFormed parameter utility disqualifiedPayoff intended repaired repairedAgrees
    repairedDisclosing setup.informationGraph.canonicalScheduler
  have nativeClean (final : app.Execution)
      (supported : final ∈ (app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients
        horizon).support) : nativeUtility final.application.config =
        fun who => setup.graphPayoff deps parameter utility disqualifiedPayoff who
          final.application.config := by
    obtain ⟨terminal, clear, source, read, clean⟩ := nativeDistribution.1 final supported
    obtain ⟨sourceClear, sourceClean⟩ := graphReadout_of_native_clean setup deps duration leaks
      final terminal clear source read clean
    funext who
    exact (congrFun (setup.graphConfigPayoff_terminal deps parameter charged _ terminal) who).trans
      (setup.graphTerminalPayoff_eq_graphPayoff_of_clean deps parameter charge
        ⟨final.application.config, terminal⟩ who (by rw [sourceClear]; exact Finset.notMem_empty _)
          sourceClean)
  have honestLaw : ((nativeGame.play clients).map fun config =>
      ((setup.graphObservation deps parameter utility disqualifiedPayoff config).1,
        nativeUtility config)) =
      (sourceGame.play sourceProfile).map fun outcome =>
        (some (setup.graphReadout setup.informationDependencies outcome),
          sourceUtility outcome) := by
    change ((app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients horizon).map
      (fun final => final.application.config)).map _ = _
    rw [PMF.map_comp]
    have same : (app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients
      horizon).map
        (fun final => ((setup.graphObservation deps parameter utility disqualifiedPayoff
          final.application.config).1, nativeUtility final.application.config)) =
        (app.roundsFrom (serviceInitialDistribution setup deps) scheduler clients horizon).map
          (fun final => setup.graphObservation deps parameter utility disqualifiedPayoff
            final.application.config) := by
      apply map_congr_on_support _
      intro final supported
      exact Prod.ext rfl (nativeClean final supported)
    exact same.trans (nativeDistribution.2.trans graphLaw.symm)
  have nativeIntegral (who : Player) (law : PMF G.Config) :
      UtilityIntegrable nativeUtility who law := by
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
  apply GameForm.isεNash_of_deviation_bounds (source := sourceGame) (target := nativeGame)
    sourceProfile clients
    (sourceUtility := sourceUtility) (targetUtility := nativeUtility) _ _ ε sourceNash
  · intro who _hasExpectation
    refine ⟨(nativeIntegral who _).hasExpectation, ?_⟩
    rw [extendedExpectedUtility_eq (nativeIntegral who _),
      extendedExpectedUtility_eq (sourceIntegral who _)]
    have values := congrArg (fun law => expect law (fun observed => observed.2 who)) honestLaw
    simp only [expect_map, Function.comp_def] at values
    exact congrArg (fun value : ℝ => (value : EReal)) values
  · intro who replacement
    obtain ⟨policy, compared⟩ := ClientDeviation.bounded {
      deps, duration, leaks, horizon, scheduler, bound, turns, wellFormed, relaxed, contract
      timely, intended, target := repaired, agrees := repairedAgrees, submits := repairedSubmits
      disclosing := repairedDisclosing, parameter, utility, charged, disqualifiedPayoff, charge
      focal := who, deviation := replacement }
    change expect (app.roundsFrom (serviceInitialDistribution setup deps) scheduler
      (Function.update repairedClients who replacement) horizon)
      (fun final => nativeUtility final.application.config who) ≤ _ at compared
    rw [clientsEq] at compared
    refine ⟨policy, fun _hasExpectation => ⟨(nativeIntegral who _).hasExpectation, ?_⟩⟩
    rw [extendedExpectedUtility_eq (nativeIntegral who _),
      extendedExpectedUtility_eq (sourceIntegral who _)]
    apply EReal.coe_le_coe_iff.mpr
    change expect ((app.roundsFrom (serviceInitialDistribution setup deps) scheduler
      (Function.update clients who replacement) horizon).map
        (fun final => final.application.config)) (fun config => nativeUtility config who) ≤ _
    rw [expect_map]
    exact compared.trans_eq (sourceExpect (Function.update sourceProfile who policy) who).symm

end Vegas
