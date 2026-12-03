module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveOpeningConformance

@[expose] public section

/-! # Public guard checks for transmitted openings

An audit can evaluate disclosure guards from the claimed opening and the
authenticated public store at transmission. It needs neither the hidden
binding nor the source strategy. Acceptance plus certified format and these
public checks identifies exactly a successful compiled disclosure. Authentic
openings whose deferred guards fail are observable departures, even when the
application accepts the call and records publication failure.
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

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

end Vegas.EventGraphRuntime
