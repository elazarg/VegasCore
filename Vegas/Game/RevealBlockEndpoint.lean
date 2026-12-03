module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealBlockRecords

@[expose] public section

/-! # The endpoint of a block of concurrent reveals

A block run of concurrent reveals ends in a configuration whose run key is
determined by the key it started from and by the deviator's normalized view at
the end. The deviator sees which events completed, every publication, its own
records and every default entry. An honest block reveal is an accepted opening,
a withholding expiry or an automatic completion, and these differ in the
default entry or in the published output. Every other new record is automatic.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime EventGraph

section Generic

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

end Generic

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
