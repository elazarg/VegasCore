module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.ClientPolicy
public import Vegas.Game.Ledger.FirstTurnCompletion
public import Vegas.Compile.Correctness.Canonical
public import Interaction.Equilibrium.RestrictedContinuation

@[expose] public section

/-! # Ordinary correctness of the bounded message compiler

Actual first-turn clients preserve every observation of the complete typed
state and the record of disqualifications for every source profile. Their bounded-menu
realization has the same execution law. Comparing with canonical graph execution
identifies the second compiler pass on its compiled graph and policy image.
-/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L)
  (admission : AdmissionRules ledger.setup.program)

/-- The bounded clients realize the full canonical graph configuration distribution,
including recorded actions, for the attempt-normalized compiled profile. -/
theorem firstTurnClientProfile_config_distribution (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    (ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).map
        (fun final => final.state.map (fun control => control.execution.application.config)) =
      ((ledger.setup.programOrderGraph.canonicalGame
          (ledger.setup.initialDistribution.map ledger.setup.eventInputs)).play
        (compileEventProfile ledger.setup.program (normalizeAttemptProfile ledger.setup.program
          (ledger.setup.decodeBehavioralProfile admission source)))).map
            (fun terminal => some terminal.val) := by
  let setup := ledger.setup
  let app := application setup ⟨ledger.duration⟩ ledger.leaks
  let original := setup.decodeBehavioralProfile admission source
  let timing : TurnTiming ledger.setup.programOrderGraph turns := firstTurnTiming
  let clients := compiledClient setup setup.programOrderDependencies ledger.duration
    ledger.leaks ledger.bound turns timing (normalizeAttemptProfile setup.program original)
  have states := ledger.rawMenu.run_restrict_eq_roundsFrom
    (initialDistribution setup) ledger.horizon ledger.builder clients
    (ledger.rawMenu_admits admission timing source)
  have bounded := congrArg (PMF.map (fun state : app.ProtocolState =>
    state.map fun control => control.execution.application.config)) states
  have onLedger := congrArg (PMF.map some)
    (compiledClient_canonicalGraph_config_distribution_eq
    (turns := turns) ⟨ledger.duration⟩ ledger.leaks ledger.builder ledger.delay ledger.bound
    original ledger.timely ledger.meets)
  simp only [PMF.map_comp, Function.comp_def, ReactiveApplication.finished, Option.map_some]
    at bounded onLedger
  exact bounded.trans onLedger

/-- Every total observation of the typed terminal state and disqualifications has
its exact source law under the actual bounded first-turn clients. -/
theorem firstTurnClientProfile_outcome_distribution {Outcome : Type*}
    (turns : Nat) (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (observe : State L ledger.setup.program.terminalCtx × Disqualifications Player → Outcome) :
    (ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).map
        (fun final => (ledgerSourceConfig? ledger.setup ledger.setup.programOrderDependencies
          ledger.duration
          ledger.leaks final.state).map fun terminal =>
            observe (terminal.state, terminal.disqualifications)) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
        (fun terminal => some (observe (terminal.state, terminal.disqualifications))) := by
  let app := ledgerApplication ledger.setup ledger.setup.programOrderDependencies
    ledger.duration ledger.leaks
  let original := ledger.setup.decodeBehavioralProfile admission source
  let clients := compiledClient ledger.setup ledger.setup.programOrderDependencies
    ledger.duration ledger.leaks
    ledger.bound turns firstTurnTiming
      (normalizeAttemptProfile ledger.setup.program original)
  have states := ledger.rawMenu.run_restrict_eq_roundsFrom
    (ledgerInitialDistribution ledger.setup ledger.setup.programOrderDependencies) ledger.horizon
    ledger.builder clients (ledger.rawMenu_admits admission
      firstTurnTiming source)
  have projected := congrArg (PMF.map (fun final : app.ProtocolState =>
    (ledgerSourceConfig? ledger.setup ledger.setup.programOrderDependencies ledger.duration
      ledger.leaks final).map
      fun terminal => observe (terminal.state, terminal.disqualifications))) states
  simp only [PMF.map_comp, Function.comp_def] at projected
  exact projected.trans (compiledClient_source_observation_distribution_eq
    (turns := turns)
    ⟨ledger.duration⟩ ledger.leaks ledger.builder ledger.delay ledger.bound
    original ledger.timely ledger.meets observe)

/-- The bounded ledger clients and the canonical compiled graph have the same
joint law of typed state and disqualifications under its builder. -/
theorem firstTurnClientProfile_graph_distribution {Outcome : Type*}
    (turns : Nat) (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (observe : State L ledger.setup.program.terminalCtx × Disqualifications Player → Outcome) :
    (ledger.run ledger.rawMenu
      (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).map
        (fun final => (ledgerSourceConfig? ledger.setup ledger.setup.programOrderDependencies
          ledger.duration
          ledger.leaks final.state).map fun terminal =>
            observe (terminal.state, terminal.disqualifications)) =
      ((ledger.setup.programOrderGraph.canonicalGame
          (ledger.setup.initialDistribution.map ledger.setup.eventInputs)).play
        (compileEventProfile ledger.setup.program
          (ledger.setup.decodeBehavioralProfile admission source))).map (fun terminal =>
          let final := terminalConfig ledger.setup.program terminal
          some (observe (final.state, final.disqualifications))) := by
  rw [ledger.firstTurnClientProfile_outcome_distribution admission turns source observe]
  have law := congrArg (PMF.map (fun final : Config Player L ledger.setup.program.terminalCtx =>
    some (observe (final.state, final.disqualifications))))
      (canonical_setup_distribution ledger.setup (ledger.setup.decodeBehavioralProfile admission
        source))
  simpa only [PMF.map_comp, Function.comp_def] using law.symm

end Vegas.LedgerSetup
