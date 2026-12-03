module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealPhaseBoundary
public import Vegas.Game.RevealBlockEndpoint

@[expose] public section

/-! # Agreement from the deviator's view of the closure

While the deviator records no decision on a step of a run, every step settles,
so the closure's key stays the starting one. The closure stores the output of
every honest reveal ready along the way, and that output says whether the
opening is accepted and, if so, which value is opened. Outputs of reveals are
visible to every player. So two steps whose starting closures look alike to
the deviator keep their ready reveals accepted alike, with equal stored
bindings when accepted or the deviator's.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}

/-- Configurations whose keys look alike to a player store alike every field
visible to that player. -/
theorem store_visible_of_keyView {graph : Vegas.EventGraph Player L} (who : Player)
    {left right : graph.Config}
    (views : keyView who (runKey left) = keyView who (runKey right)) {field : graph.Field}
    (visible : graph.fieldVisibleTo who field) : left.store field = right.store field := by
  rw [keyView_runKey, keyView_runKey] at views
  have stores := congrArg (fun observation : graph.PlayerObservation who => observation.store)
    (Option.some.inj views)
  rw [normalizeObservation_playerObserve, normalizeObservation_playerObserve] at stores
  simp only at stores
  have atField := congrFun stores field
  rwa [playerStore_of_visible (visible := visible),
    playerStore_of_visible (visible := visible)] at atField

end Vegas
