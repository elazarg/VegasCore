module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ExclusionCompletion

@[expose] public section

/-! # Outputs of automatic completion

Automatic completion completes a defaulted owner's ready event with its forced
failure. So every event a drain completes stores the failure of its kind: a
failed binding or a failed publication.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- The failure an event's forced completion stores: a failed binding or a
failed publication; none for chance. -/
def failureOutput (event : graph.EventId) : Option (graph.outputLayout event).Value :=
  match nodeView graph event with
  | .bind _ _ outputEq _ => some (cast (congrArg EventField.Value outputEq.symm) .failure)
  | .resolve _ _ _ _ outputEq _ => some (cast (congrArg EventField.Value outputEq.symm) .failure)
  | .sample .. => none

end Vegas.EventGraphRuntime
