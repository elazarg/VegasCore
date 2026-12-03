module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealServicePayoffs
public import Vegas.EventGraph.RankedConfig

@[expose] public section

/-! # Source readout in instruction order

The service reader decodes the native history in completion order, so with
concurrent reveals the public default record depends on the scheduler. The
ranked reader decodes the same store against the history rearranged into
instruction order, which is how the source semantics indexes default entries.
The two readers agree whenever the history is already in instruction order, in
particular on every run of the sequential service graph.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph

open Interaction EventGraphRuntime GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (serviceGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-- Read the complete source configuration from the native terminal store, with
completions listed in instruction order. -/
def serviceRankedReadout (state : (serviceApplication setup deps duration leaks).ProtocolState) :
    Option (Config Player L setup.program.terminalCtx) :=
  state.bind fun control =>
    let config := control.execution.application.config
    if config.cut.Terminal then
      Vegas.decodeConfig? setup.program setup.program
        (ContextRefs.initial setup.context (outputLayout setup.program))
        (Revelations.initial setup.context) [] (outputEmbedding setup.program) config.store
        (EventGraph.rankedHistory (graph := serviceGraph setup deps) config)
    else none

end Configured

end Vegas
