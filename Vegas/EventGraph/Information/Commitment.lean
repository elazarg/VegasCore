module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Information.CommutationRecall

@[expose] public section

/-! # Recorded commitments -/

noncomputable section

namespace Vegas.EventGraph.Config

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {event : graph.EventId} {owner : Player} {payload : L.Ty}

/-- The configuration has a commitment to `result` at the event: its completion records that the
owner committed to `result`, and the store holds `result`. -/
structure Committed (config : graph.Config)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload)) : Prop where
  record : completionOf config event = some (EventGraph.completion graph event
    (some (cast (congrArg EventField.Action binding.symm) (some result)))
    (cast (congrArg EventField.Value binding.symm) result))
  output : config.outputs event = some (cast (congrArg EventField.Value binding.symm) result)

/-- Configurations with the same store and the same records have the same commitments. -/
theorem Committed.congr {left right : graph.Config}
    {binding : graph.outputLayout event = .binding owner payload}
    {result : PublicationResult (L.Val payload)} (committed : left.Committed binding result)
    (same : graph.storeRecall left = graph.storeRecall right) :
    right.Committed binding result where
  record := (congrFun (congrArg Prod.snd same) event).symm.trans committed.record
  output := (congrFun (congrArg Prod.fst same) (.inr event)).symm.trans committed.output

end Vegas.EventGraph.Config
