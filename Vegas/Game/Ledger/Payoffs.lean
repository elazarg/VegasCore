module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Compile.Decoding.Complete
public import Vegas.EventGraph.Canonical.Distribution
public import Vegas.EventGraph.Canonical.RankedConfig

@[expose] public section

/-! # Complete terminal configuration and base utility

The ledger reader decodes the ledger graph's typed terminal store and history
into a complete source configuration, retaining its record of disqualifications.
The base utility evaluates a supplied payoff at that terminal configuration and is zero when
no source configuration is available.
-/

noncomputable section

namespace Vegas

section

open SourceProgram

open Interaction Ledger GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps)))

/-- Read the complete source configuration from the ledger terminal store and
actual completion history. An unfinished execution has no terminal configuration. -/
def ledgerSourceConfig? (state : (ledgerApplication setup deps duration leaks).ProtocolState) :
    Option (Config Player L setup.program.terminalCtx) :=
  state.bind fun control =>
    let config := control.execution.application.config
    if config.cut.Terminal then
      Vegas.decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program) config.store
        config.history
    else none

/-- Successful full decoding already certifies that every source event is
complete. The explicit terminal guard adds no further condition on decoding. -/
theorem ledgerSourceConfig?_eq_decode
    (control : (ledgerApplication setup deps duration leaks).Control) :
    ledgerSourceConfig? setup deps duration leaks (some control) =
      decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program)
        control.execution.application.config.store
        control.execution.application.config.history := by
  unfold ledgerSourceConfig?
  rw [Option.bind_some]
  change (if control.execution.application.config.cut.Terminal then
      (decodeState? (terminalRefs setup.program) control.execution.application.config.store).map _
      else none) =
    (decodeState? (terminalRefs setup.program) control.execution.application.config.store).map _
  cases decoded : decodeState? (terminalRefs setup.program)
      control.execution.application.config.store with
  | none => simp only [Option.map_none, ite_self]
  | some source =>
      have complete := terminal_decode_complete setup.program deps
        control.execution.application.config (by rw [decoded]; rfl)
      rw [ite_eq_left complete]

/-- The complete terminal configuration retains precisely the ledger disqualification
history, in every dependency choice. -/
theorem ledgerSourceConfig?_disqualifications
    (control : (ledgerApplication setup deps duration leaks).Control)
    (source : Config Player L setup.program.terminalCtx)
    (read : ledgerSourceConfig? setup deps duration leaks (some control) = some source) :
    source.disqualifications = control.execution.application.config.disqualifications := by
  rw [ledgerSourceConfig?_eq_decode, decodeConfig?] at read
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
  simp only [EventGraph.Config.disqualifications, EventCompletion.disqualifications]
  rfl

/-- Every complete ledger cut has a terminal configuration, without an execution
provenance or premise on the builder. -/
theorem ledgerSourceConfig?_exists_of_terminal
    (control : (ledgerApplication setup deps duration leaks).Control)
    (terminal : control.execution.application.config.cut.Terminal) :
    ∃ source, ledgerSourceConfig? setup deps duration leaks (some control) = some source := by
  obtain ⟨source, decoded, _⟩ := exists_decodeState_agrees (terminalRefs setup.program)
    control.execution.application.config.store
    (control.execution.application.config.store_available_of_terminal terminal)
  rw [ledgerSourceConfig?_eq_decode]
  change ∃ final, (decodeState? (terminalRefs setup.program)
    control.execution.application.config.store).map _ = some final
  rw [decoded]
  exact ⟨_, rfl⟩

/-- Analysis utility of the actual terminal configuration, prior to a deposit
deduction. Initial private types may affect this utility. -/
def ledgerBaseUtility (utility : Config Player L setup.program.terminalCtx → Player → ℝ)
    (state : (ledgerApplication setup deps duration leaks).ProtocolState) (who : Player) : ℝ :=
  (ledgerSourceConfig? setup deps duration leaks state).elim 0 (fun source => utility source who)

end Configured

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

/-- The terminal configuration of the supplied ledger. -/
abbrev sourceConfig? : (application setup deadlines leaks).ProtocolState →
    Option (Config Player L setup.program.terminalCtx) :=
  ledgerSourceConfig? setup setup.programOrderDependencies deadlines.duration leaks

/-- The base utility of the supplied ledger. -/
abbrev baseUtility : (Config Player L setup.program.terminalCtx → Player → ℝ) →
    (application setup deadlines leaks).ProtocolState → Player → ℝ :=
  ledgerBaseUtility setup setup.programOrderDependencies deadlines.duration leaks

end

section

/-! ## The typed terminal state in instruction order

With concurrent reveals the order in which events complete depends on the builder. This reader
decodes the final store against the completions listed in instruction order, which is how the
source semantics indexes its disqualification entries.
-/

open SourceProgram EventGraph

open Interaction Ledger GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps)))

/-- Read the complete source configuration from the ledger terminal store, with
completions listed in instruction order. -/
def rankedSourceConfig? (state : (ledgerApplication setup deps duration leaks).ProtocolState) :
    Option (Config Player L setup.program.terminalCtx) :=
  state.bind fun control =>
    let config := control.execution.application.config
    if config.cut.Terminal then
      Vegas.decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program) config.store
        (EventGraph.rankedHistory (graph := compiledGraph setup deps) config)
    else none

end Configured

end

end Vegas
