module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Realizability
public import Vegas.Ledger.Event.FirstActivation
public import Vegas.Game.Ledger.Basic
public import Vegas.Game.Ledger.CanonicalSlots
public import Vegas.Ledger.Event.CanonicalAcceptance
public import Vegas.Ledger.ProgramOrder.FirstTurnClient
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

/-- First-turn clients of a profile with authentic disclosures have exactly the terminal
configuration distribution of the canonical compiled graph under the timeliness contract
and its reaction and inclusion bounds. -/
theorem firstTurnGraphDistribution_of_async
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (builder : (application setup timeouts leaks).Builder)
    (delay bound : setup.informationGraph.EventId → Nat)
    (source : BehavioralProfile setup.program)
    (timely : TimelyBuilder timeouts leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (authentic : ∀ who, (source who).AuthenticDisclosures setup.program) :
    ((application setup timeouts leaks).roundsFrom (initialDistribution setup) builder
      (compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming source) horizon).map
        (fun execution => execution.application.config) =
    ((setup.informationGraph.canonicalGame (setup.initialDistribution.map setup.eventInputs)).play
      (compileEventProfile setup.program source)).map Subtype.val := by
  unfold initialDistribution at timely ⊢
  exact Ledger.firstTurn_config_distribution timeouts leaks builder delay bound
    (setup.initialDistribution.map setup.eventInputs) (compileEventProfile setup.program source)
      timely
    meets (compileEventProfile_realizable authentic)

/-- First-turn source clients preserve the full source configuration under the
timeliness contract and its reaction/inclusion timing budget. -/
theorem FirstTurnSourceMatches_of_async
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (builder : (application setup timeouts leaks).Builder)
    (delay bound : setup.informationGraph.EventId → Nat)
    (source : BehavioralProfile setup.program)
    (timely : TimelyBuilder timeouts leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (authentic : ∀ who, (source who).AuthenticDisclosures setup.program) :
    FirstTurnSourceAgreement setup setup.informationDependencies timeouts.duration leaks horizon
      builder bound turns
      source := by
  have raw := firstTurnGraphDistribution_of_async (turns := turns) timeouts leaks builder delay
    bound
    source timely meets authentic
  have graph := sourceReadout_distribution_of_config_distribution setup timeouts leaks _ raw
  have compiled := congrArg (PMF.map some) (canonical_setup_distribution setup source)
  rw [PMF.map_comp] at compiled
  exact graph.trans compiled

/-- Actual first-turn clients have the full terminal graph configuration law of canonical execution
under their disclosure-normalized profile. -/
theorem compiledClient_canonicalGraph_config_distribution_eq
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (builder : (application setup timeouts leaks).Builder)
    (delay bound : setup.informationGraph.EventId → Nat)
    (original : BehavioralProfile setup.program)
    (timely : TimelyBuilder timeouts leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines timeouts delay bound) :
    ((application setup timeouts leaks).roundsFrom (initialDistribution setup) builder
      (compiledClient setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming (normalizeDisclosureProfile setup.program original))
      horizon).map (fun execution => execution.application.config) =
    ((setup.informationGraph.canonicalGame (setup.initialDistribution.map setup.eventInputs)).play
      (compileEventProfile setup.program (normalizeDisclosureProfile setup.program original))).map
        Subtype.val := by
  unfold initialDistribution at timely ⊢
  exact firstTurn_client_config_distribution timeouts leaks builder delay bound
    (setup.initialDistribution.map setup.eventInputs) _ timely meets
    (compileEventProfile_realizable fun who =>
      BehavioralPolicy.normalizeDisclosures_authentic setup.program (original who))

/-- Actual first-turn clients preserve every observation of the original source's
full typed state and the record of disqualifications: the ledger-to-graph law composed with the
canonical configuration law. -/
theorem compiledClient_source_observation_distribution_eq
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (builder : (application setup timeouts leaks).Builder)
    (delay bound : setup.informationGraph.EventId → Nat)
    (original : BehavioralProfile setup.program)
    (timely : TimelyBuilder timeouts leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines timeouts delay bound)
    {Outcome : Type*}
    (read : State L setup.program.terminalCtx × Disqualifications Player → Outcome) :
    ((application setup timeouts leaks).roundsFrom (initialDistribution setup) builder
      (compiledClient setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming (normalizeDisclosureProfile setup.program original))
      horizon).map (fun execution =>
        (sourceReadout setup timeouts leaks
          ((application setup timeouts leaks).finished execution)).map
          (fun final => read (final.state, final.disqualifications))) =
      (setup.run original).map (fun final => some (read (final.state, final.disqualifications))) :=
        by
  have graph := congrArg
    (PMF.map (Option.map fun final : Config Player L setup.program.terminalCtx =>
      read (final.state, final.disqualifications)))
    (sourceReadout_distribution_of_config_distribution setup timeouts leaks _
      (compiledClient_canonicalGraph_config_distribution_eq (horizon := horizon)
        (turns := turns)
      timeouts leaks builder delay bound original timely meets))
  have source := congrArg
    (PMF.map fun final : Config Player L setup.program.terminalCtx =>
      some (read (final.state, final.disqualifications)))
    (canonical_setup_distribution setup (normalizeDisclosureProfile setup.program original))
  have normalized := congrArg (PMF.map fun output => some (read output))
    (setup.run_normalizeDisclosures_eq original)
  simp only [PMF.map_comp, Function.comp_def, Option.map_some] at graph source normalized
  exact graph.trans (source.trans normalized)

/-- Actual clients and canonical compiled graph execution preserve the same
typed-state observations and records of disqualifications for every source profile. -/
theorem compiledClient_graph_observation_distribution_eq
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon turns : Nat} (builder : (application setup timeouts leaks).Builder)
    (delay bound : setup.informationGraph.EventId → Nat)
    (original : BehavioralProfile setup.program)
    (timely : TimelyBuilder timeouts leaks (initialDistribution setup) horizon builder delay
      bound)
    (meets : MeetsDeadlines timeouts delay bound)
    {Outcome : Type*}
    (read : State L setup.program.terminalCtx × Disqualifications Player → Outcome) :
    ((application setup timeouts leaks).roundsFrom (initialDistribution setup) builder
      (compiledClient setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming (normalizeDisclosureProfile setup.program original))
      horizon).map (fun execution =>
        (sourceReadout setup timeouts leaks
          ((application setup timeouts leaks).finished execution)).map
          (fun final => read (final.state, final.disqualifications))) =
      ((setup.informationGraph.canonicalGame
          (setup.initialDistribution.map setup.eventInputs)).play
        (compileEventProfile setup.program original)).map (fun terminal =>
          let final := terminalConfig setup.program terminal
          some (read (final.state, final.disqualifications))) := by
  rw [compiledClient_source_observation_distribution_eq timeouts leaks builder delay
    bound original timely
    meets read]
  have law := congrArg
    (PMF.map (fun final : Config Player L setup.program.terminalCtx =>
      some (read (final.state, final.disqualifications))))
        (canonical_setup_distribution setup original)
  simpa only [PMF.map_comp, Function.comp_def] using law.symm

end Compilation

end Vegas
