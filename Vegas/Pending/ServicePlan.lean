module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.EventApplication

@[expose] public section

/-! # Service plans for event-addressed runtimes

A service plan is a list of instructions that reserve opportunities: a player
activation, a network opportunity, a reserved inclusion of an owner's latest
packet, a chance sample, a clock tick, or an expiry check. Only clock ticks
advance time. A sweep order visits every graph event once; it need not be
topological, since readiness is checked by the contract.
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

/-- Only a clock instruction advances the clock. -/
def ServiceInstruction.ticks : ServiceInstruction graph → Nat
  | .tick => 1
  | _ => 0

def serviceTicks (plan : List (ServiceInstruction graph)) : Nat :=
  (plan.map ServiceInstruction.ticks).sum

@[simp] theorem serviceTicks_nil : serviceTicks ([] : List (ServiceInstruction graph)) = 0 :=
  rfl

@[simp] theorem serviceTicks_cons (instruction : ServiceInstruction graph)
    (rest : List (ServiceInstruction graph)) :
    serviceTicks (instruction :: rest) = instruction.ticks + serviceTicks rest := rfl

end Vegas.EventGraphRuntime
