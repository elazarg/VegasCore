module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveOwnerOpportunity
public import Vegas.Pending.ReactiveServiceConditions

@[expose] public section

/-! # Actual owner callback records before a clear readiness deadline -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A completed scheduler activation in a readiness episode leaves an actual
owner callback whose recorded view selects that event. No service contract is
needed to turn the recorded activation into its response. -/
theorem recalled_turn_of_ownerActivatedSince (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (initial : PMF ((reactiveApplication timeouts) leaks).State) (horizon : Nat)
    (scheduler : ((reactiveApplication timeouts) leaks).Scheduler)
    (control : ((reactiveApplication timeouts) leaks).Control)
    (trace : (((reactiveApplication timeouts) leaks).protocol initial horizon scheduler).Trace
      (some control)) (idle : control.actor = none)
    (event : graph.EventId) (unique : graph.OwnerSolitary event) (owner : Player) (entered : Nat)
    (actor : graph.actor? event = some owner)
    (activated : (OwnerActivatedSince timeouts) leaks control.execution.environmentRecall
      event owner entered) :
    ∃ response ∈ control.execution.logs owner,
      response.beforeView.application.publicView.ownTurn? owner = some event := by
  obtain ⟨activation, recorded, command, _entered, ready⟩ := activated
  obtain ⟨before, _prefixTrace, _own, response, remembered, viewed, publicEqual⟩ :=
    (activated_owner_response_prefix timeouts) leaks initial horizon scheduler control trace idle
      activation recorded owner command
  have publicState : before.execution.application.publicView =
      activation.beforeView.application := by
    simpa only [viewed, ReactiveApplication.Execution.observe, reactiveApplication,
      State.playerView] using publicEqual
  have turn : before.execution.application.publicView.ownTurn? owner = some event := by
    apply PublicView.ownTurn?_of_ownTurn
    apply State.ownTurn_of_ready _ owner event unique
    · rw [publicState]
      exact ready
    · exact actor
  refine ⟨response, remembered, ?_⟩
  rw [viewed]
  exact turn

end Vegas.EventGraphRuntime
