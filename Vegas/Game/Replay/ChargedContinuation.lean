module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Charge
public import Vegas.Game.Replay.Debt
public import Vegas.Game.Ledger.Completion

@[expose] public section

/-! # Ledger payoffs after irrevocable failure

An actual disqualification or source debt witnessed by matching own binding
records bounds every later raw ledger continuation by the source disqualification utility.
The ledger contract supplies terminal support; the charge supplies
integrability for arbitrary ledger traffic and behavioral policies.
-/

noncomputable section

namespace Vegas

open SourceProgram SourceProgram.Setup Ledger EventGraph Interaction
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps))}

private theorem runToHorizon_terminal_path
    {horizon : Nat} (builder : (ledgerApplication setup deps duration leaks).Builder)
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerDeadlines setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (players : Player → (ledgerApplication setup deps duration leaks).Policy)
    (current final : (ledgerApplication setup deps duration leaks).Execution)
    (supported : current ∈ ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps) builder players
        current.environmentRecall.length).support)
    (bounded : current.environmentRecall.length ≤ horizon)
    (reached : final ∈ ((ledgerApplication setup deps duration leaks).runToHorizon builder
      players horizon current).support) :
    final.application.config.cut.Terminal ∧
      Relation.ReflTransGen EventGraph.Config.Step current.application.config
        final.application.config ∧
      ∃ inputs, final.application.config.Reachable inputs := by
  let app := ledgerApplication setup deps duration leaks
  let count := horizon - current.environmentRecall.length
  have rounds : final ∈ (app.runRounds builder players count current).support := reached
  obtain ⟨trace⟩ := app.raw_trace_roundsFrom (ledgerInitialDistribution setup deps) horizon
    builder
    players current.environmentRecall.length bounded current supported
  obtain ⟨finalTrace⟩ := app.raw_trace_runRounds (ledgerInitialDistribution setup deps) horizon
    builder
    players 0 count current final (by simpa only [Nat.zero_add] using trace) rounds
  have terminal : final.application.config.cut.Terminal := timely.completes
    ⟨0, none, final⟩ finalTrace ⟨rfl, rfl⟩
  have actualTrace := finalTrace
  obtain ⟨input, _inputMember, valid⟩ := reactive_history_invariant
    (ledgerDeadlines setup deps duration) leaks (setup.initialDistribution.map setup.eventInputs)
    horizon builder actualTrace
  refine ⟨terminal, ?_, input, valid.reachable⟩
  exact reactive_runRounds_graph_steps (ledgerDeadlines setup deps duration) leaks builder
    players count current final rounds

private theorem runToHorizon_charged_floor_of_disqualified
    {horizon : Nat} (builder : (ledgerApplication setup deps duration leaks).Builder)
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerDeadlines setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (players : Player → (ledgerApplication setup deps duration leaks).Policy)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    {utility charged : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (charge : setup.ChargesFailures parameter charged utility disqualifiedPayoff)
    (deviator : Player) (current final : (ledgerApplication setup deps duration leaks).Execution)
    (supported : current ∈ ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps) builder players
        current.environmentRecall.length).support)
    (bounded : current.environmentRecall.length ≤ horizon)
    (disqualified : deviator ∈ current.application.config.disqualified)
    (reached : final ∈ ((ledgerApplication setup deps duration leaks).runToHorizon builder
      players horizon current).support) :
    setup.graphConfigPayoff deps parameter charged final.application.config deviator ≤
      disqualifiedPayoff deviator := by
  obtain ⟨terminal, path, inputs, reachable⟩ := runToHorizon_terminal_path builder timely
    players current final supported bounded reached
  have finalDisqualified := Config.Step.path_disqualified_mono path disqualified
  have failed := setup.failedReveals_pos_of_graph_disqualified deps reachable terminal
      finalDisqualified
  exact (congrFun (setup.graphConfigPayoff_terminal deps parameter charged
    final.application.config terminal) deviator).trans_le
      (setup.graphTerminalPayoff_le_disqualifiedPayoff_of_failed deps parameter charge
        ⟨final.application.config, terminal⟩ deviator finalDisqualified failed)

/-- Actual disqualification bounds every raw ledger continuation in expectation.
The charge derives integrability without a finiteness premise. -/
theorem expect_runToHorizon_charged_le_of_disqualified
    {horizon : Nat} (builder : (ledgerApplication setup deps duration leaks).Builder)
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerDeadlines setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (players : Player → (ledgerApplication setup deps duration leaks).Policy)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    {utility charged : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (charge : setup.ChargesFailures parameter charged utility disqualifiedPayoff)
    (deviator : Player) (current : (ledgerApplication setup deps duration leaks).Execution)
    (supported : current ∈ ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps) builder players
        current.environmentRecall.length).support)
    (bounded : current.environmentRecall.length ≤ horizon)
    (disqualified : deviator ∈ current.application.config.disqualified) :
    expect ((ledgerApplication setup deps duration leaks).runToHorizon builder players horizon
      current) (fun final =>
        setup.graphConfigPayoff deps parameter charged final.application.config
          deviator) ≤ disqualifiedPayoff deviator := by
  let app := ledgerApplication setup deps duration leaks
  let law := app.runToHorizon builder players horizon current
  let value := fun final : app.Execution => setup.graphConfigPayoff deps parameter charged
    final.application.config deviator
  obtain ⟨payoffBound, _nonnegative, payoffBounded⟩ :=
    setup.graphConfigPayoff_abs_bound deps parameter charge deviator
  have integrable : PayoffIntegrable law value :=
    payoffIntegrable_of_bounded law value (fun final => payoffBounded final.application.config)
  have estimate := expect_mono (μ := law) (f := value)
    (g := fun _ => disqualifiedPayoff deviator) (by
      intro final reached
      exact runToHorizon_charged_floor_of_disqualified builder timely players parameter
        charge deviator current final supported bounded disqualified reached) integrable
    (payoffIntegrable_constant law (disqualifiedPayoff deviator))
  simpa only [expect_constant] using estimate

/-- Source debt witnessed by matching own binding records bounds every later
raw ledger continuation, even if foreign private bindings differ or remain pending. -/
theorem SourceResidual.expect_runToHorizon_charged_le_of_matching_binding_records
    (serial : (compiledGraph setup deps).ActorSerial)
    {profile : BehavioralProfile setup.program} {rank : Nat}
    {sourceGhost : setup.programOrderGraph.Config}
    (residual : SourceResidual setup profile rank sourceGhost)
    (initial : State L setup.context) (deviator : Player)
    (origin ghost : (compiledGraph setup deps).Config) (start : Nat)
    (originReach : EventGraph.Config.Reachable (graph := compiledGraph setup deps)
      (setup.eventInputs initial) origin)
    (before : origin.cut.IsPrefix start)
    (ghostPath : Relation.ReflTransGen EventGraph.Config.Step origin ghost)
    (ghostKey : runKey ghost = runKey
      ((compiledGraph setup deps).fromSequentialConfig sourceGhost))
    (bindings : ∀ event : (compiledGraph setup deps).EventId,
      start ≤ event.val → event.val < rank →
      ∃ owner payload, (compiledGraph setup deps).outputLayout event = .binding owner payload)
    (owed : ProtocolState.OwesFailure deviator setup.program
      (residual.point.lift (ProtocolState.entry residual.program residual.source)))
    {horizon : Nat} (builder : (ledgerApplication setup deps duration leaks).Builder)
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerDeadlines setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (players : Player → (ledgerApplication setup deps duration leaks).Policy)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    {utility charged : Parameter × PublicOutcome setup.program → Player → ℝ}
    {disqualifiedPayoff : Player → ℝ}
    (charge : setup.ChargesFailures parameter charged utility disqualifiedPayoff)
    (current : (ledgerApplication setup deps duration leaks).Execution)
    (supported : current ∈ ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps) builder players
        current.environmentRecall.length).support)
    (bounded : current.environmentRecall.length ≤ horizon)
    (currentPath : Relation.ReflTransGen EventGraph.Config.Step origin current.application.config)
    (records : ∀ event : (compiledGraph setup deps).EventId,
      start ≤ event.val → event.val < rank → (compiledGraph setup deps).actor? event = some deviator
        →
      completionOf ghost event = completionOf current.application.config event) :
    expect ((ledgerApplication setup deps duration leaks).runToHorizon builder players horizon
      current) (fun final =>
        setup.graphConfigPayoff deps parameter charged final.application.config
          deviator) ≤ disqualifiedPayoff deviator := by
  let app := ledgerApplication setup deps duration leaks
  let law := app.runToHorizon builder players horizon current
  let value := fun final : app.Execution => setup.graphConfigPayoff deps parameter charged
    final.application.config deviator
  have ghostOrdered : ghost.cut.IsPrefix rank := by
    refine ⟨residual.reads.checkpoint.ordered.1, ?_⟩
    intro event
    have same := congrArg (fun key => event ∈ key.1.completed) ghostKey
    exact same ▸ residual.reads.checkpoint.ordered.2 event
  have below (final : app.Execution) (reached : final ∈ law.support) :
      value final ≤ disqualifiedPayoff deviator := by
    obtain ⟨terminal, path, _inputs, reachable⟩ := runToHorizon_terminal_path builder timely
      players current final supported bounded reached
    have finalRecords : ∀ event : (compiledGraph setup deps).EventId,
        start ≤ event.val → event.val < rank → (compiledGraph setup deps).actor? event = some
          deviator
          →
        completionOf ghost event = completionOf final.application.config event := by
      intro event lower upper actor
      obtain ⟨completion, found⟩ := Option.isSome_iff_exists.mp
        ((completionOf_isSome_iff ghost event).mpr ((ghostOrdered.2 event).mpr upper))
      rw [found]
      exact (Config.Step.path_completionOf_of_some path event completion
        ((records event lower upper actor).symm.trans found)).symm
    have failed := residual.failedReveals_of_matching_binding_records deps serial initial deviator
      origin ghost final.application.config start originReach before ghostPath ghostKey
      (currentPath.trans path) terminal bindings finalRecords owed
    exact (congrFun (setup.graphConfigPayoff_terminal deps parameter charged
      final.application.config terminal) deviator).trans_le
        (setup.graphTerminalPayoff_le_disqualifiedPayoff_of_failed deps parameter charge
          ⟨final.application.config, terminal⟩ deviator
          (setup.graph_disqualified_of_failedReveals deps reachable terminal failed) failed)
  obtain ⟨payoffBound, _nonnegative, payoffBounded⟩ :=
    setup.graphConfigPayoff_abs_bound deps parameter charge deviator
  have integrable : PayoffIntegrable law value :=
    payoffIntegrable_of_bounded law value (fun final => payoffBounded final.application.config)
  have estimate := expect_mono below integrable
    (payoffIntegrable_constant law (disqualifiedPayoff deviator))
  simpa only [expect_constant] using estimate

end Vegas
