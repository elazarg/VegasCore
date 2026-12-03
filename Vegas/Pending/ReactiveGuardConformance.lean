module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveOpeningConformance

@[expose] public section

/-! # Public guard checks for transmitted openings

Deferred disclosure checks give the same verdict on a full store and on its
public projection (`Vegas.EventGraph.GuardCheck.allAccepted?_publicStore`).
-/

noncomputable section

namespace Vegas.EventGraph

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

theorem GuardCheck.allAccepted?_publicStore {payload : L.Ty}
    (checks : List (GuardCheck graph.layout payload)) (store : Store graph.layout)
    (proposal : PublicationResult (L.Val payload)) :
    GuardCheck.allAccepted? checks (graph.publicStore store) proposal =
      GuardCheck.allAccepted? checks store proposal := by
  induction checks with
  | nil => rfl
  | cons check rest ih =>
      simp only [GuardCheck.allAccepted?, check.eval?_publicStore store proposal, ih]

end Vegas.EventGraph
