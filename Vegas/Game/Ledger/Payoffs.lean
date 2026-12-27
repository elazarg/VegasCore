module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Compile.Readout.Complete
public import Vegas.EventGraph.Canonical.Distribution
public import Vegas.EventGraph.Canonical.RankedConfig

@[expose] public section

/-! # Complete source readout and base utility

The ledger reader decodes the ledger graph's typed terminal store and history
into a complete source configuration, retaining its record of disqualifications.
The base utility evaluates a supplied payoff at that readout and is zero when
no source configuration is available.
-/

noncomputable section

namespace Vegas

section

open SourceProgram

open Interaction Ledger GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- Utility of the terminal configuration a reader recovers from a ledger state,
and zero when the reader recovers none. -/
def readoutBaseUtility {State Terminal : Type} (reader : State → Option Terminal)
    (utility : Terminal → Player → ℝ) (state : State) (who : Player) : ℝ :=
  (reader state).elim 0 (fun source => utility source who)

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))

/-- Read the complete source configuration from the ledger terminal store and
actual completion history. An unfinished execution has no readout. -/
def ledgerReadout (state : (ledgerApplication setup deps duration leaks).ProtocolState) :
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
complete. The explicit terminal guard adds no further readout condition. -/
theorem ledgerReadout_eq_decode
    (control : (ledgerApplication setup deps duration leaks).Control) :
    ledgerReadout setup deps duration leaks (some control) =
      decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program)
        control.execution.application.config.store
        control.execution.application.config.history := by
  unfold ledgerReadout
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

/-- The complete source readout retains precisely the ledger disqualification
history, in every dependency choice. -/
theorem ledgerReadout_disqualifications
    (control : (ledgerApplication setup deps duration leaks).Control)
    (source : Config Player L setup.program.terminalCtx)
    (read : ledgerReadout setup deps duration leaks (some control) = some source) :
    source.disqualifications = control.execution.application.config.disqualifications := by
  rw [ledgerReadout_eq_decode, decodeConfig?] at read
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
  simp only [EventGraph.Config.disqualifications, EventCompletion.disqualifications]
  rfl

/-- Every complete ledger cut has a full source readout, without an execution
provenance or premise on the builder. -/
theorem ledgerReadout_exists_of_terminal
    (control : (ledgerApplication setup deps duration leaks).Control)
    (terminal : control.execution.application.config.cut.Terminal) :
    ∃ source, ledgerReadout setup deps duration leaks (some control) = some source := by
  obtain ⟨source, decoded, _⟩ := exists_decodeState_agrees (terminalRefs setup.program)
    control.execution.application.config.store
    (control.execution.application.config.store_available_of_terminal terminal)
  rw [ledgerReadout_eq_decode]
  change ∃ final, (decodeState? (terminalRefs setup.program)
    control.execution.application.config.store).map _ = some final
  rw [decoded]
  exact ⟨_, rfl⟩

/-- Analysis utility of the actual terminal source readout, prior to a deposit
deduction. Initial private types may affect this utility. -/
def ledgerBaseUtility (utility : Config Player L setup.program.terminalCtx → Player → ℝ)
    (state : (ledgerApplication setup deps duration leaks).ProtocolState) (who : Player) : ℝ :=
  (ledgerReadout setup deps duration leaks state).elim 0 (fun source => utility source who)

end Configured

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- The terminal readout of the supplied ledger. -/
abbrev sourceReadout : (application setup timeouts leaks).ProtocolState →
    Option (Config Player L setup.program.terminalCtx) :=
  ledgerReadout setup setup.informationDependencies timeouts.duration leaks

/-- The base utility of the supplied ledger. -/
abbrev baseUtility : (Config Player L setup.program.terminalCtx → Player → ℝ) →
    (application setup timeouts leaks).ProtocolState → Player → ℝ :=
  ledgerBaseUtility setup setup.informationDependencies timeouts.duration leaks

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
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))

/-- Read the complete source configuration from the ledger terminal store, with
completions listed in instruction order. -/
def rankedReadout (state : (ledgerApplication setup deps duration leaks).ProtocolState) :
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
