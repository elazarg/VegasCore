module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.EventApplication

@[expose] public section

/-! # Service instructions

A service instruction reserves an opportunity: a player activation, a network opportunity, the
inclusion of an owner's latest packet, a chance sample, a clock tick, or an expiry check. Only
clock ticks advance time.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

variable {Player : Type}
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- A service instruction reserves an opportunity, never a player command. -/
inductive ServiceInstruction (graph : Vegas.EventGraph Player L) where
  | player (who : Player)
  | wire
  | includeLatest (event : graph.EventId) (owner : Player)
  | sample (event : graph.EventId)
  | tick
  | expire (event : graph.EventId)

end Vegas.EventGraphRuntime
