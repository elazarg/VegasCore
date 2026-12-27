module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveRuntime

@[expose] public section

/-! # Sample readout from graph configurations and service traffic -/

noncomputable section

namespace Vegas

open EventGraph Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The value of a random draw in the store, or a fallback value. -/
def sampledValue {compiled : Vegas.EventGraph Player L}
    (event : compiled.EventId) {payload : L.Ty}
    (outputEq : compiled.outputLayout event = .publicData payload)
    (config : compiled.Config) : L.Val payload :=
  ((config.outputs event).map (cast (congrArg EventField.Value outputEq))).getD
    (L.someValue payload)

/-- The value of a random draw as the traffic of one player shows it. -/
def sampledTrafficValue {graph : Vegas.EventGraph Player L} (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (event : graph.EventId) {payload : L.Ty}
    (outputEq : graph.outputLayout event = .publicData payload)
    (traffic : MessageNetwork Player (reactiveApplication timeouts leaks).Payload ×
      List (MessageId Player × Bool) ×
      List (reactiveApplication timeouts leaks).EnvironmentEntry ×
      List (reactiveApplication timeouts leaks).PlayerEntry ×
      PlayerView graph × PublicView graph) :
    L.Val payload :=
  ((traffic.2.2.2.2.2.observation.store (.inr event)).map
    (cast (congrArg EventField.Value outputEq))).getD (L.someValue payload)

end Vegas
