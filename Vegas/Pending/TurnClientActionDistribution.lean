module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.TurnClient
public import Vegas.EventGraph.SchedulerErasure

@[expose] public section

/-! # The canonical ledger callback realizes the graph action distribution -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

local notation "app" => (reactiveApplication timeouts) leaks

/-- At an owner's actual turn the ledger callback implements the graph action law,
including forced failure after a default. -/
theorem referencePolicy_actionDistribution (reference : graph.BehavioralProfile) (owner : Player)
    (current : (app).Execution) (event : graph.EventId)
    (selected : current.application.publicView.ownTurn? owner = some event)
    (owned : graph.actor? event = some owner) :
    referencePolicy timeouts leaks reference owner (current.logs owner)
        (current.observe (app) owner) =
      (EventGraph.actionDistribution reference current.application.config event).map
        (canonicalServiceDecision timeouts leaks owner (current.logs owner)
          (current.observe (app) owner) event) := by
  rw [EventGraph.actionDistribution_of_actor reference current.application.config owned]
  unfold referencePolicy
  rw [dite_eq_left (show (current.observe (app) owner).application.who = owner from rfl)]
  have turn : (current.observe (app) owner).application.publicView.ownTurn? owner = some event :=
    selected
  rw [turn]
  simp only [dite_eq_left owned]
  by_cases inactive : owner ∈ current.application.config.defaulted
  · rw [dite_eq_left inactive, PMF.pure_map, canonicalServiceDecision_defaulted timeouts leaks owner
      (current.logs owner) (current.observe (app) owner) event _ inactive]
    exact dite_eq_left inactive
  · have observed : owner ∉ (current.observe (app) owner).application.observation.defaulted :=
      inactive
    simp only [dite_eq_right inactive, dite_eq_right observed]
    rfl

/-- At a fresh first turn with protected inclusion, the client draws the graph action
and runs the canonical service decision. This includes randomized reference policies. -/
theorem turnPolicy_first_actionDistribution (reference : graph.BehavioralProfile)
    (bound : graph.EventId → Nat) (turns : Nat) (owner : Player)
    (current : (app).Execution) (event : graph.EventId)
    (first : turnIndex timeouts leaks owner event (current.logs owner)
      (current.observe (app) owner) = some 0)
    (owned : graph.actor? event = some owner)
    (fresh : eventRecorded timeouts leaks (current.logs owner) event = false)
    (fits : current.application.publicView.InclusionFitsDeadline timeouts bound event) :
    turnPolicy timeouts leaks bound turns (EventGraphRuntime.firstTurnTiming graph turns)
        reference owner
        (current.logs owner) (current.observe (app) owner) =
      (EventGraph.actionDistribution reference current.application.config event).map
        (canonicalServiceDecision timeouts leaks owner (current.logs owner)
          (current.observe (app) owner) event) := by
  rw [turnPolicy_first owned first]
  have opportunity : referenceOpportunity timeouts leaks bound reference owner event
      (current.logs owner) (current.observe (app) owner) =
    referencePolicy timeouts leaks reference owner (current.logs owner)
        (current.observe (app) owner) := by
    change (if eventRecorded timeouts leaks (current.logs owner) event then
        (app).silentPolicy (current.logs owner) (current.observe (app) owner)
      else if current.application.publicView.InclusionFitsDeadline timeouts bound event then _
      else (app).silentPolicy (current.logs owner) (current.observe (app) owner)) = _
    simp only [fresh, Bool.false_eq_true, ite_false, ite_eq_left fits]
    conv_rhs => rw [← PMF.bind_pure (referencePolicy timeouts leaks reference owner
      (current.logs owner) (current.observe (app) owner))]
    apply bind_congr_on_support
    intro response _
    by_cases silent : response.transmission = none
    · cases response
      cases silent
      rfl
    · exact ite_eq_right silent
  rw [opportunity, referencePolicy_actionDistribution timeouts leaks reference owner current event
    (turnIndex_eq_zero_iff.mp first).1 owned]

end Vegas.EventGraphRuntime
