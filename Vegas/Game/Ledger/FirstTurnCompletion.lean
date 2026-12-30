module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Realizability
public import Vegas.Ledger.Event.FirstActivation
public import Vegas.Game.Ledger.Basic
public import Vegas.Game.Ledger.CanonicalSlots
public import Vegas.Ledger.Event.CanonicalAcceptance
public import Vegas.Ledger.ProgramOrder.FirstTurn
public import Vegas.Game.Ledger.Continuation
public import Vegas.Compile.Correctness.Canonical
public import Interaction.Trace.MixtureRounds
public import Vegas.Ledger.ProgramOrder.SoleEvent

@[expose] public section

/-! # Source compilation through first-turn graph simulation

Authentic source profiles compile to realizable graph profiles. Their ledger clients therefore
have the graph's full configuration law. Decoding that law and applying source-to-graph correctness
recovers the source outcome distribution.
-/

noncomputable section

namespace Vegas

section Compilation

open SourceProgram Ledger GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}

/-- Actual first-turn clients have the full terminal graph configuration law of canonical execution
under their attempt-normalized profile. -/
theorem compiledClient_canonicalGraph_config_distribution_eq
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    {horizon turns : Nat} (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → Nat)
    (original : BehavioralProfile setup.program)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines deadlines delay bound) :
    ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
      (compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound turns
        firstTurnTiming (normalizeAttemptProfile setup.program original))
      horizon).map (fun execution => execution.application.config) =
    ((setup.programOrderGraph.canonicalGame (setup.initialDistribution.map setup.eventInputs)).play
      (compileEventProfile setup.program (normalizeAttemptProfile setup.program original))).map
        Subtype.val := by
  unfold initialDistribution at timely ⊢
  exact firstTurn_config_distribution deadlines leaks builder delay bound
    (setup.initialDistribution.map setup.eventInputs) _ timely meets
    (compileEventProfile_realizable fun who =>
      BehavioralPolicy.normalizeAttempts_authentic setup.program (original who))

/-- Actual first-turn clients preserve every observation of the original source's
full typed state and the record of disqualifications: the ledger-to-graph law composed with the
canonical configuration law. -/
theorem compiledClient_source_observation_distribution_eq
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    {horizon turns : Nat} (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → Nat)
    (original : BehavioralProfile setup.program)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines deadlines delay bound)
    {Outcome : Type*}
    (read : State L setup.program.terminalCtx × Disqualifications Player → Outcome) :
    ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
      (compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound turns
        firstTurnTiming (normalizeAttemptProfile setup.program original))
      horizon).map (fun execution =>
        (sourceConfig? setup deadlines leaks
          ((application setup deadlines leaks).finished execution)).map
          (fun final => read (final.state, final.disqualifications))) =
      (setup.run original).map (fun final => some (read (final.state, final.disqualifications))) :=
        by
  have graph := congrArg
    (PMF.map (Option.map fun final : Config Player L setup.program.terminalCtx =>
      read (final.state, final.disqualifications)))
    (sourceConfig?_distribution_of_config_distribution setup deadlines leaks _
      (compiledClient_canonicalGraph_config_distribution_eq (horizon := horizon)
        (turns := turns)
      deadlines leaks builder delay bound original timely meets))
  have source := congrArg
    (PMF.map fun final : Config Player L setup.program.terminalCtx =>
      some (read (final.state, final.disqualifications)))
    (canonical_setup_distribution setup (normalizeAttemptProfile setup.program original))
  have normalized := congrArg (PMF.map fun output => some (read output))
    (setup.run_normalizeAttempts_eq original)
  simp only [PMF.map_comp, Function.comp_def, Option.map_some] at graph source normalized
  exact graph.trans (source.trans normalized)

/-- Actual clients and canonical compiled graph execution preserve the same
typed-state observations and records of disqualifications for every source profile. -/
theorem compiledClient_graph_observation_distribution_eq
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    {horizon turns : Nat} (builder : (application setup deadlines leaks).Builder)
    (delay bound : setup.programOrderGraph.EventId → Nat)
    (original : BehavioralProfile setup.program)
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines deadlines delay bound)
    {Outcome : Type*}
    (read : State L setup.program.terminalCtx × Disqualifications Player → Outcome) :
    ((application setup deadlines leaks).roundsFrom (initialDistribution setup) builder
      (compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound turns
        firstTurnTiming (normalizeAttemptProfile setup.program original))
      horizon).map (fun execution =>
        (sourceConfig? setup deadlines leaks
          ((application setup deadlines leaks).finished execution)).map
          (fun final => read (final.state, final.disqualifications))) =
      ((setup.programOrderGraph.canonicalGame
          (setup.initialDistribution.map setup.eventInputs)).play
        (compileEventProfile setup.program original)).map (fun terminal =>
          let final := terminalConfig setup.program terminal
          some (read (final.state, final.disqualifications))) := by
  rw [compiledClient_source_observation_distribution_eq deadlines leaks builder delay
    bound original timely
    meets read]
  have law := congrArg
    (PMF.map (fun final : Config Player L setup.program.terminalCtx =>
      some (read (final.state, final.disqualifications))))
        (canonical_setup_distribution setup original)
  simpa only [PMF.map_comp, Function.comp_def] using law.symm

end Compilation

end Vegas
