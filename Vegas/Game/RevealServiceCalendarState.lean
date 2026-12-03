module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ServiceObservation
public import Vegas.Pending.ReactiveDisclosure

@[expose] public section

/-! # Public calendar metadata at revelation checkpoints

Every source rank contributes its fixed number of ticks. The next event's
activation time is the preceding event's completion time: before those ticks
for a successful opening and after them for withholding. The public result
therefore determines the exact activation table, including with repeated owners.
-/

noncomputable section

namespace Vegas

open SourceProgram

open Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

theorem ready_iff_rank (config : setup.informationGraph.Config) (rank : Nat)
    (ordered : config.cut.IsPrefix rank) (event : setup.informationGraph.EventId) :
    config.cut.Ready event ↔ event.val = rank := by
  constructor
  · intro ready
    have lower : rank ≤ event.val := by
      by_contra earlier
      exact ready.1 ((ordered.2 event).mpr (by omega))
    have inside : rank < setup.informationGraph.order.eventCount := by omega
    exact congrArg Fin.val (setup.informationGraph.sequentialize_ready_unique config.cut ready
      (ordered.ready inside))
  · intro same
    have inside : rank < setup.informationGraph.order.eventCount := by omega
    have equal : event = ⟨rank, inside⟩ := Fin.ext same
    subst event
    exact ordered.ready inside

end Vegas
