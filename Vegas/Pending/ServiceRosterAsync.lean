module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ServiceRosterHistory
public import Vegas.Pending.ServiceRosterContract

@[expose] public section

/-! # The public roster scheduler satisfies the asynchronous contract

All initialized raw histories satisfy one calendar invariant, including native
automatic completion. Obsolete blocks retain responses without advancing time.
The resulting reaction, inclusion and completion guarantees hold for arbitrary
player strategies, pending observations and network policies.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime GameTheory.Math.Probability GameTheory.Protocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] in
/-- Reaction and protected inclusion fit strictly within every rank deadline. -/
theorem rosterScheduler_asyncTimely (graph : EventGraph Player L) :
    AsyncTimely (rosterTimeouts graph) (fun event => event.val) (fun _ => 0) := by
  intro event _
  change event.val + 0 < event.val + 1
  omega

end Vegas
