module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicCallbackRecall
public import Vegas.Pending.ExecutionFacts
public import Vegas.Pending.AcceptedEventOwnership
public import Interaction.ReactivePendingResult

@[expose] public section

/-! # Exact handling of an owner's pending call during periodic processing -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {leaks : MessageNetwork.ObservationRule Player
    (WitnessedPacket graph)}

/-- If all ready calls belong to one player, packets from any other authenticated
sender are inert. This also covers malformed packets and packets without a token. -/
theorem reactiveHandle_none_of_foreign_sender (timeouts : EventTimeouts graph)
    (state : State graph) (owner : Player)
    (owned : ∀ event, state.config.cut.Ready event →
      graph.actor? event = some owner)
    (message : Message Player (WitnessedPacket graph)) (foreign : message.sender ≠ owner) :
    (reactiveApplication timeouts leaks).handle state message = none :=
  reactiveHandle_none (leaks := leaks) (handle_foreign_sender_none state
    (fun event ready => Or.inr (owned event ready)) ⟨message.id, message.payload.call⟩ foreign)

namespace PeriodicService

variable {roster : Bool ≃ Player}
local notation "app" => reactiveApplication (timeouts graph) leaks

end PeriodicService
end Vegas.EventGraphRuntime
