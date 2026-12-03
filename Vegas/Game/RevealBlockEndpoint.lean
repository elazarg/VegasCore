module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealBlockRecords

@[expose] public section

/-! # Visibility of publication outputs

A publication output on the service graph is visible to every player.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deps : setup.dataflowGraph.Dependencies}

/-- Publications are visible to every player. -/
theorem fieldVisibleTo_of_publication (who : Player) {event : (serviceGraph setup deps).EventId}
    (publication : ((serviceGraph setup deps).outputLayout event).IsPublication) :
    (serviceGraph setup deps).fieldVisibleTo who (.inr event) := by
  unfold EventGraph.fieldVisibleTo
  change ((serviceGraph setup deps).outputLayout event).VisibleTo who
  generalize (serviceGraph setup deps).outputLayout event = field at publication ⊢
  cases field <;> simp_all [EventField.IsPublication, EventField.VisibleTo]

end Vegas
