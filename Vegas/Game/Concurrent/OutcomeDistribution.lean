module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Policy.Publication
public import Vegas.EventGraph.Canonical.Blocks
public import Vegas.EventGraph.Canonical.RunKey
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Game.Graph.PrefixNash
public import Vegas.Game.Ledger.Completion
public import Vegas.Ledger.Concurrent.HonestPlay

@[expose] public section

/-! # Exact outcomes of intended source-prefix clients

Effective-opening prefix clients retain a disqualification-free canonical continuation across
private binding intervals, publication intervals with repeated owners, and chance steps.
Forcing source disclosure leaves these ledger clients exactly unchanged. Every intended
extension therefore has its intended full source configuration and payoff law under the
existing timeliness contract, independently of equilibrium or utility-range assumptions.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph Ledger GameTheory GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Ledger effective-opening clients are exactly unchanged when source disclosure is forced. -/
theorem effectiveOpening_compilePrescribedProfile_forceDisclose
    {Γ : SourceCtx Player L} {names : Finset VarId}
    (program : SourceProgram Player L Γ names) (deps : (toEventGraph program).Dependencies)
    (source : BehavioralProfile program) :
    effectiveOpening (compilePrescribedProfile program deps
      (fun who => (source who).forceDisclose program)) =
        effectiveOpening (compilePrescribedProfile program deps source) := by
  let graph := (toEventGraph program).withDependencies deps
  funext who event actor observation active
  by_cases publication : (graph.outputLayout event).IsPublication
  · cases node : nodeView graph event with
    | bind owner payload outputEq codeEq =>
        rw [outputEq] at publication
        exact publication.elim
    | sample payload law outputEq codeEq =>
        rw [outputEq] at publication
        exact publication.elim
    | resolve owner payload binding checks outputEq codeEq =>
        rw [effectiveOpening_of_resolve _ node actor, effectiveOpening_of_resolve _ node actor]
  · rw [effectiveOpening_of_not_publication _ publication actor,
      effectiveOpening_of_not_publication _ publication actor]
    unfold compilePrescribedProfile submitProfile submitPolicy prefixProfile prefixPolicy
      compileEventProfile
    rw [compileEventPolicy_forceDisclose_of_not_publication program who (source who) event actor
      publication]

private theorem ledger_intended_distribution_of_disclosing (setup : Setup (Player := Player)
    (L := L))
    [Finite Player] (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (compiledGraph setup deps).RevealRelaxedOrdered)
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
      (disqualifiedPayoff : Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    (disclosing : ∀ who, Disclosing setup.program (setup.decodeBehavioralProfile
      (CommitmentInterface.forfeiture setup.program) target who))
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    {horizon turns : Nat}
    (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat)
    {delay : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (meets : MeetsDeadlines (ledgerTimeouts setup deps duration) delay bound) :
    let app := ledgerApplication setup deps duration leaks
    let source := setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
      target
    let reference := effectiveOpening (compilePrescribedProfile setup.program deps source)
    let clients := turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns
      firstTurnTiming reference
    let onLedger := app.roundsFrom (ledgerInitialDistribution setup deps) builder clients horizon
    (∀ final ∈ onLedger.support, final.application.config.disqualified = ∅) ∧
      onLedger.map (fun final => setup.graphObservation deps parameter utility disqualifiedPayoff
        final.application.config) =
        (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
          (fun final => (setup.protocolReadout final.state, fun who =>
            (setup.protocolReadout final.state).elim 0
              (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  classical
  intro app source reference clients onLedger
  let G := compiledGraph setup deps
  let raw : G.BehavioralProfile := compileEventProfile setup.program source
  let base := G.submitProfile raw
  let ordinary := compilePrescribedProfile setup.program deps source
  let graphPlay := (G.gameForm (setup.graphInputs deps) G.canonicalScheduler).play ordinary
  have ordinaryEq : G.prefixProfile base = ordinary :=
    (G.submitProfile_prefixProfile raw).symm
  have graphClean (outcome : G.gameSignature.Outcome) (member : outcome ∈ graphPlay.support) :
      outcome.1.disqualified = ∅ := by
    have clean := (setup.compileIntendedExtension_clean deps relaxed wellFormed intended target
      agrees disclosing G.canonicalScheduler outcome member).1
    change (rankedConfig (graph := G) outcome.1 outcome.2).disqualified = ∅ at clean
    rwa [disqualified_rankedConfig] at clean
  have safe : (ledgerInitialDistribution setup deps).bind (fun state =>
      outcomeDistribution ordinary Config.disqualified state.config) = PMF.pure ∅ := by
    rw [← play_outcomeDistribution setup deps ordinary Config.disqualified]
    exact (map_congr_on_support _ graphClean).trans (pmf_map_fun_const _ _)
  have honest {Outcome : Type} (read : G.Config → Outcome)
      (keyed : ∀ left right, runKey left = runKey right → read left = read right)
      (invariant : ∀ config, read config.erase = read config) :
      onLedger.map (fun final => read final.application.config) =
        (ledgerInitialDistribution setup deps).bind fun state =>
          outcomeDistribution ordinary read state.config := by
    have law := honest_roundsFrom_outcomeDistribution (turns := turns) relaxed timely meets base
      (submitsBindings_submitProfile G raw)
      (compileEventProfile_opensPublications setup.program deps source disclosing) read keyed
      invariant (ordinaryEq ▸ safe)
    rwa [ordinaryEq] at law
  have ledgerClean (final : app.Execution) (selected : final ∈ onLedger.support) :
      final.application.config.disqualified = ∅ := by
    have observed : final.application.config.disqualified ∈
        (onLedger.map (fun final => final.application.config.disqualified)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨final, selected, rfl⟩
    rwa [honest Config.disqualified (fun _ _ => disqualified_eq_of_runKey_eq)
      Config.erase_disqualified, safe, PMF.mem_support_pure_iff] at observed
  refine ⟨ledgerClean, ?_⟩
  let read := fun config : G.Config =>
    setup.graphObservation deps parameter utility disqualifiedPayoff config.erase
  have sourceDistribution := setup.compileIntendedExtension_distribution deps relaxed wellFormed
    parameter utility
    disqualifiedPayoff intended target agrees disclosing G.canonicalScheduler
  calc
    _ = onLedger.map (fun final => read final.application.config) := by
      apply map_congr_on_support
      intro final selected
      dsimp only [read]
      rw [final.application.config.erase_eq_of_disqualified_empty (ledgerClean final selected)]
    _ = (ledgerInitialDistribution setup deps).bind
        (fun state => outcomeDistribution ordinary read state.config) :=
      honest read (fun _ _ same => setup.graphObservation_factors deps parameter utility
        disqualifiedPayoff _ _ (erasedKey_congr same)) fun config => by
          simp only [read, Config.erase_erase]
    _ = graphPlay.map (fun outcome => read outcome.1) :=
      (play_outcomeDistribution setup deps ordinary read).symm
    _ = graphPlay.map (fun outcome => (some (setup.graphReadout deps outcome), fun who =>
        setup.graphPayoff deps parameter utility disqualifiedPayoff who outcome.1)) := by
      apply map_congr_on_support
      intro outcome selected
      dsimp only [read]
      rw [outcome.1.erase_eq_of_disqualified_empty (graphClean outcome selected)]
      unfold Setup.graphObservation
      rw [dite_eq_left outcome.2]
      rfl
    _ = _ := sourceDistribution

/-- Exact intended ledger observation laws certify completion and successful ranked readout. -/
private theorem ledger_clean_of_intended_distribution (setup : Setup (Player := Player) (L := L))
    [Finite Player] (deps : setup.dataflowGraph.Dependencies) (wellFormed : setup.WellFormed)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
      (disqualifiedPayoff : Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    {horizon : Nat} (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat)
    {delay : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (clients : Player → (ledgerApplication setup deps duration leaks).Policy)
    (law : ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps) builder clients horizon).map (fun final =>
        setup.graphObservation deps parameter utility disqualifiedPayoff final.application.config) =
          (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
            (fun final => (setup.protocolReadout final.state, fun who =>
              (setup.protocolReadout final.state).elim 0
                (fun terminal => utility (setup.parameterOutcome parameter terminal) who))))
    (final : (ledgerApplication setup deps duration leaks).Execution)
    (selected : final ∈ ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps) builder clients horizon).support) :
    final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
      ∃ terminal, rankedReadout setup deps duration leaks
        ((ledgerApplication setup deps duration leaks).finished final) = some terminal ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  classical
  let G := compiledGraph setup deps
  let app := ledgerApplication setup deps duration leaks
  obtain ⟨trace⟩ := app.raw_trace_roundsFrom (ledgerInitialDistribution setup deps) horizon
    builder
    clients
    horizon le_rfl final selected
  have complete : final.application.config.cut.Terminal := timely.completes _ trace
    (by exact ⟨Nat.sub_self _, rfl⟩)
  let terminal := setup.graphReadout deps ⟨final.application.config, complete⟩
  have observed : setup.graphObservation deps parameter utility disqualifiedPayoff
      final.application.config ∈
      ((setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state, fun who =>
          (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who)))).support
              := by
    rw [← law, PMF.mem_support_map_iff]
    exact ⟨final, selected, rfl⟩
  obtain ⟨history, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  have sourceRead : setup.protocolReadout history.state = some terminal := by
    have read := congrArg Prod.fst same
    change setup.protocolReadout history.state =
      (if stopped : final.application.config.cut.Terminal then
        some (setup.graphReadout deps ⟨final.application.config, stopped⟩) else none) at read
    simpa only [dite_eq_left complete] using read
  have intendedState := setup.intendedState_trace wellFormed history.trace
  have sourceClear : terminal.disqualified = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun who => setup.not_disqualified_of_intendedState intendedState who sourceRead)
  have ledgerClear : final.application.config.disqualified = ∅ := by
    change (rankedConfig (graph := G)
      final.application.config complete).disqualified = ∅ at sourceClear
    rwa [disqualified_rankedConfig] at sourceClear
  refine ⟨complete, ledgerClear, terminal, ?_, fun who =>
    setup.failedReveals_eq_zero_of_intendedState intendedState who sourceRead⟩
  unfold rankedReadout ReactiveApplication.finished
  simp only [Option.bind_some]
  rw [ite_eq_left complete]
  have storeEq : (rankedConfig (graph := G) final.application.config complete).store =
      final.application.config.store := by
    funext field
    cases field <;> rfl
  have decoded := decodeConfig?_terminal setup.program
    ⟨rankedConfig (graph := G) final.application.config complete,
      rankedConfig_terminal (graph := G) final.application.config complete⟩
  change decodeConfig? _ _ _ _ _ _ (rankedConfig (graph := G) final.application.config
    complete).store (rankedConfig (graph := G) final.application.config complete).history = _
      at decoded
  rw [storeEq] at decoded
  exact decoded

/-- Every intended extension has its full ledger configuration and payoff law, with no
disqualifications. The clients open effectively; no source disclosure or equilibrium premise is
required. -/
theorem ledger_compileIntendedExtension_distribution (setup : Setup (Player := Player) (L := L))
    [Finite Player] (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (compiledGraph setup deps).RevealRelaxedOrdered)
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
      (disqualifiedPayoff : Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    {horizon turns : Nat}
    (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat)
    {delay : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (meets : MeetsDeadlines (ledgerTimeouts setup deps duration) delay bound) :
    let app := ledgerApplication setup deps duration leaks
    let source := setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
      target
    let reference := effectiveOpening (compilePrescribedProfile setup.program deps source)
    let clients := turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns
      firstTurnTiming reference
    let onLedger := app.roundsFrom (ledgerInitialDistribution setup deps) builder clients horizon
    (∀ final ∈ onLedger.support,
      final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
        ∃ terminal, rankedReadout setup deps duration leaks (app.finished final) =
          some terminal ∧ ∀ who,
            failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      onLedger.map (fun final => setup.graphObservation deps parameter utility disqualifiedPayoff
        final.application.config) =
        (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
          (fun final => (setup.protocolReadout final.state, fun who =>
            (setup.protocolReadout final.state).elim 0
              (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  classical
  intro app source reference clients onLedger
  have result := ledger_intended_distribution_of_disclosing
    (turns := turns) setup deps relaxed wellFormed
    parameter utility disqualifiedPayoff intended (setup.disclosingSourceProfile target)
    (setup.disclosingSourceProfile_extends intended target agrees)
    (setup.disclosingSourceProfile_disclosing target) duration leaks builder bound timely meets
  dsimp only at result
  rw [setup.decodeBehavioralProfile_disclosingSourceProfile,
    effectiveOpening_compilePrescribedProfile_forceDisclose] at result
  refine ⟨?_, result.2⟩
  intro final selected
  exact ledger_clean_of_intended_distribution setup deps wellFormed parameter utility
    disqualifiedPayoff
    intended
    duration leaks builder bound timely clients result.2 final selected

end Vegas
