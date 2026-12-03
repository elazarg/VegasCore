module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealPhaseBoundary
public import Vegas.Game.RevealBlockEndpoint

@[expose] public section

/-! # Visible store entries from configuration keys

Two configurations whose keys have the same view for a player agree on
every store field visible to that player.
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
