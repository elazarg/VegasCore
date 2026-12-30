module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.Setup

@[expose] public section

/-! # Source protocol laws across private setup

At the initial chance position the law integrates over setup. After the draw
it evaluates the retained configuration. The theorem preserves the complete
terminal store, hence every joint reading of persistent types and public data.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

def continuationDistribution (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program) :
    setup.ProtocolState → PMF (Config Player L setup.program.terminalCtx)
  | none => setup.run profile
  | some state => SourceProgram.ProtocolState.continuationDistribution setup.program profile state

def terminalConfig? (setup : Setup (Player := Player) (L := L))
    (state : setup.ProtocolState) : Option (Config Player L setup.program.terminalCtx) :=
  state.bind (SourceProgram.ProtocolState.terminalConfig? setup.program)

theorem continuationDistribution_terminal (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program) (state : setup.ProtocolState)
    (stopped : state.elim False (SourceProgram.ProtocolState.terminal setup.program)) :
    (setup.continuationDistribution profile state).map some =
      PMF.pure (setup.terminalConfig? state) := by
  cases state with
  | none => exact stopped.elim
  | some state =>
      exact SourceProgram.ProtocolState.continuationDistribution_terminal setup.program profile
        state stopped

end Vegas.SourceProgram.Setup
