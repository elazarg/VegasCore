module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ForeignBindingTraffic
public import Vegas.Pending.CanonicalTransmission
public import Vegas.Pending.TurnSubmissionDiscipline
public import Vegas.EventGraph.PolicyPatch
public import Vegas.EventGraph.BindingSubmission
public import Vegas.EventGraph.PrefixPolicy
public import Interaction.ReactiveMixtureRounds

@[expose] public section

/-! # Fixed first-turn actions and graph policy patches

A pure graph-policy patch compiles to the fixed native first-turn response on actual
raw traces. Other events retain their existing clients and full stopped execution law.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

def fixedTurnPolicy (bound : graph.EventId → Nat)
    (owner : Player) (event : graph.EventId)
    (action : graph.Action event)
    (fallback : (app).Policy) :
    (app).Policy := fun past view =>
  if turnIndex timeouts leaks owner event past view = some 0 then
    fixedOpportunity timeouts leaks bound owner event action past view
  else fallback past view

theorem turnPolicy_patch_at_execution
    {turns : Nat}
    (bound : graph.EventId → Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (action : graph.Action event)
    (head : graph.BehavioralPolicy owner)
    (fixed : ∀ observation active, head event owned observation active = PMF.pure action)
    (current : (app).Execution) :
    let committed := Function.update reference owner
      (EventGraph.patchPolicy event head (reference owner))
    turnPolicy timeouts leaks bound turns
        firstTurnTiming committed owner (current.logs owner)
        (current.observe (app) owner) =
      fixedTurnPolicy bound owner event action
        (turnPolicy timeouts leaks bound turns firstTurnTiming reference owner) (current.logs owner)
        (current.observe (app) owner) := by
  classical
  intro committed
  let past := current.logs owner
  let view := current.observe app owner
  change turnPolicy timeouts leaks bound turns
      firstTurnTiming committed owner past view =
    fixedTurnPolicy bound owner event action
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference owner) past view
  have atEvent (serving : view.application.publicView.ownTurn? owner = some event) :
      referencePolicy timeouts leaks committed owner past view =
        PMF.pure (canonicalServiceDecision timeouts leaks owner past view event action) := by
    rw [referencePolicy_at_turn committed owner current event serving owned]
    by_cases inactive : owner ∈ current.application.config.defaulted
    · rw [dite_eq_left inactive,
        canonicalServiceDecision_defaulted timeouts leaks owner
          past view event action inactive]
    · rw [dite_eq_right inactive]
      simp only [committed, Function.update_self, EventGraph.patchPolicy, ite_true, fixed,
        PMF.pure_map]
      rfl
  have atOther (selected : graph.EventId)
      (serving : view.application.publicView.ownTurn? owner = some selected)
      (actor : graph.actor? selected = some owner)
      (different : selected ≠ event) :
      referencePolicy timeouts leaks committed owner past view =
        referencePolicy timeouts leaks reference owner past view := by
    rw [referencePolicy_at_turn committed owner current
      selected serving actor, referencePolicy_at_turn
      reference owner current selected serving actor]
    simp only [committed, Function.update_self, EventGraph.patchPolicy, ite_eq_right different]
  have targetOnly {selected : graph.EventId}
      (serving : view.application.publicView.ownTurn? owner = some selected)
      (different : selected ≠ event) :
      turnIndex timeouts leaks owner event past view ≠ some 0 := by
    intro first
    exact different (Option.some.inj (serving.symm.trans (turnIndex_eq_zero_iff.mp first).1))
  cases serving : view.application.publicView.ownTurn? owner with
  | none =>
      have notFirst :
          turnIndex timeouts leaks owner event past view ≠ some 0 := by
        intro first
        have turn := (turnIndex_eq_zero_iff.mp first).1
        rw [serving] at turn
        cases turn
      simp only [fixedTurnPolicy, notFirst, ite_false, turnPolicy, serving]
  | some selected =>
      by_cases actor : graph.actor? selected = some owner
      · by_cases first :
            turnIndex timeouts leaks owner selected past view = some 0
        · rw [turnPolicy_first actor first]
          by_cases same : selected = event
          · subst selected
            simp only [fixedTurnPolicy, first, ite_true]
            unfold referenceOpportunity fixedOpportunity
            rw [atEvent serving]
            simp only [PMF.pure_bind]
          · rw [fixedTurnPolicy, ite_eq_right (targetOnly serving same),
              turnPolicy_first actor first]
            unfold referenceOpportunity
            rw [atOther selected serving actor same]
        · have noTarget :
              turnIndex timeouts leaks owner event past view ≠
                some 0 := by
            by_cases same : selected = event
            · simpa only [same] using first
            · exact targetOnly serving same
          rw [fixedTurnPolicy, ite_eq_right noTarget,
            turnPolicy_later actor serving first,
            turnPolicy_later actor serving first]
      · have noTarget :
              turnIndex timeouts leaks owner event past view ≠
                some 0 := by
          by_cases same : selected = event
          · exact (actor (same.symm ▸ owned)).elim
          · exact targetOnly serving same
        simp only [fixedTurnPolicy, noTarget, ite_false, turnPolicy, serving, actor, dite_false]
theorem turnPolicy_patch_runUntil
    {count turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (action : graph.Action event)
    (head : graph.BehavioralPolicy owner)
    (fixed : ∀ observation active, head event owned observation active = PMF.pure action)
    (background : Player → (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (current : (app).Execution) :
    let committed := Function.update reference owner
      (EventGraph.patchPolicy event head (reference owner))
    let client := fun profile => turnPolicy timeouts leaks bound turns
      firstTurnTiming profile owner
    (app).runUntil scheduler
        (Function.update background owner (client committed)) stop count current =
      (app).runUntil scheduler
        (Function.update background owner
          (fixedTurnPolicy bound owner event action (client reference))) stop count current := by
  intro committed client
  apply (app).runUntil_congr_of_agree scheduler _ _ stop (fun _ => True) _ _ count current
    True.intro
  · intro current _ _ command _ middle _ who _
    by_cases isOwner : who = owner
    · subst who
      simp only [Function.update_self]
      exact turnPolicy_patch_at_execution bound reference owner event owned
        action head fixed middle
    · simp only [Function.update_of_ne isOwner]
  · intro _ _ _ _ _
    trivial

end Vegas
