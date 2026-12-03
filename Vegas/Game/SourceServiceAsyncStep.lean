module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceTurnPolicy
public import Vegas.Game.SourceServiceCompletion
public import Vegas.Pending.GraphCompletionDistribution
public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Service deferral bounds

The probability that an owner defers its first-turn decision is nonnegative
at every service event (`Vegas.deferral_nonneg`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section Generic

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

variable {setup} {leaks}

theorem deferral_nonneg {turns : Nat} (timing : TurnTiming setup turns deps)
    (event : (serviceGraph setup deps).EventId) : 0 ≤ timing.deferral event := by
  unfold TurnTiming.deferral
  split
  · exact le_rfl
  · rename_i who owned
    have atMost : (timing event who owned 0).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ 0)
    linarith

end Generic

variable {setup leaks}

variable (setup leaks)

end Vegas
