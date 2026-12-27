module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ActivationRecall
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Client.Turn
public import Vegas.Ledger.Menu.Canonical

@[expose] public section

/-! # A graph turn client's submissions name its own ready event -/

noncomputable section

namespace Vegas.Ledger

section

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- A policy submits fresh packets only for the event that is its player's
own turn. -/
def SubmitsAtTurn (policy : (reactiveApplication deadlines leaks).Policy) (who : Player) :
    Prop := ∀ past view response, response ∈ (policy past view).support → ∀ event,
    (submittedEvent? deadlines) leaks response = some event →
    view.application.publicView.ownTurn? who = some event

theorem silentPolicy_submitsAtTurn (who : Player) :
    SubmitsAtTurn deadlines leaks (reactiveApplication deadlines leaks).silentPolicy who := by
  intro past view response chosen event submitted
  obtain rfl := (reactiveApplication deadlines leaks).silentPolicy_cases past view
      response chosen
  simp [Ledger.submittedEvent?] at submitted

/-- A canonical compiled decision submits only for its own event. -/
theorem submittedEvent_canonicalResponse (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId)
    (action : graph.Action event) (other : graph.EventId)
    (submitted : (submittedEvent? deadlines) leaks
      (canonicalResponse deadlines leaks who past view event
          action) = some other) :
    other = event := by
  rcases canonicalResponse_cases deadlines leaks who past view
      event action with silent | named
  · rw [silent] at submitted
    cases submitted
  · exact (Option.some.inj (named.symm.trans submitted)).symm

theorem referencePolicy_submitsAtTurn (reference :
    graph.BehavioralProfile)
    (who : Player) :
    SubmitsAtTurn deadlines leaks (referencePolicy deadlines leaks reference who)
        who := by
  intro past view response chosen event submitted
  unfold Ledger.referencePolicy at chosen
  split at chosen
  · rename_i identity
    split at chosen
    · rw [PMF.mem_support_pure_iff] at chosen
      subst chosen
      simp [Ledger.submittedEvent?] at submitted
    · rename_i turn selected
      split at chosen
      · dsimp only at chosen
        split at chosen
        · rw [PMF.mem_support_pure_iff] at chosen
          subst chosen
          cases submitted
        · rw [PMF.support_map] at chosen
          obtain ⟨action, _, rfl⟩ := chosen
          rw [submittedEvent_canonicalResponse deadlines leaks who past view turn action event
            submitted]
          exact selected
      · rw [PMF.mem_support_pure_iff] at chosen
        subst chosen
        simp [Ledger.submittedEvent?] at submitted
  · rw [PMF.mem_support_pure_iff] at chosen
    subst chosen
    simp [Ledger.submittedEvent?] at submitted

theorem referenceTurn_submitsAtTurn
    (bound : graph.EventId → Nat) (reference :
      graph.BehavioralProfile)
    (who : Player) (event : graph.EventId) : SubmitsAtTurn deadlines leaks
      (referenceTurn deadlines leaks bound reference who event) who := by
  intro past view response chosen other submitted
  unfold Ledger.referenceTurn at chosen
  split at chosen
  · exact silentPolicy_submitsAtTurn deadlines leaks who past view response chosen other submitted
  · split at chosen
    · rw [PMF.support_bind] at chosen
      obtain ⟨decided, decidedChosen, member⟩ := Set.mem_iUnion₂.mp chosen
      split at member
      · exact silentPolicy_submitsAtTurn deadlines leaks who past view response member other
          submitted
      · rw [PMF.mem_support_pure_iff] at member
        subst member
        exact referencePolicy_submitsAtTurn deadlines leaks reference who past
          view
          response decidedChosen other submitted
    · exact silentPolicy_submitsAtTurn deadlines leaks who past view response chosen other
        submitted

theorem turnScheduledPolicy_submitsAtTurn
    (turn : List (reactiveApplication deadlines leaks).PlayerEntry →
      (reactiveApplication deadlines leaks).PlayerView → Option Nat)
    {slots : Nat} (selected : Option (Fin slots))
    (opening waiting : (reactiveApplication deadlines leaks).Policy) (who : Player)
    (openingAt : SubmitsAtTurn deadlines leaks opening who)
    (waitingAt : SubmitsAtTurn deadlines leaks waiting who) :
    SubmitsAtTurn deadlines leaks
      ((reactiveApplication deadlines leaks).turnScheduledPolicy turn selected opening
          waiting) who := by
  intro past view response chosen event submitted
  unfold ReactiveApplication.turnScheduledPolicy at chosen
  split at chosen
  · exact waitingAt past view response chosen event submitted
  · split at chosen
    · exact openingAt past view response chosen event submitted
    · exact waitingAt past view response chosen event submitted

theorem policyMixture_submitsAtTurn {Index : Type} (initial : PMF Index)
    (policies : Index → (reactiveApplication deadlines leaks).Policy) (who : Player)
    (each : ∀ index, SubmitsAtTurn deadlines leaks (policies index) who) :
    SubmitsAtTurn deadlines leaks
      ((reactiveApplication deadlines leaks).policyMixture initial policies).policy
      who := by
  intro past view response chosen event submitted
  rw [ReactiveApplication.policyMixture_policy, PMF.support_bind] at chosen
  obtain ⟨index, _, member⟩ := Set.mem_iUnion₂.mp chosen
  exact each index past view response member event submitted

theorem turnPolicy_submitsAtTurn (bound :
    graph.EventId → Nat)
    (turns : Nat) (timing : Ledger.TurnTiming graph turns)
    (reference : graph.BehavioralProfile) (who : Player) :
    SubmitsAtTurn deadlines leaks
        (turnPolicy deadlines leaks bound turns timing reference who)
      who := by
  intro past view response chosen event submitted
  unfold Ledger.turnPolicy at chosen
  split at chosen
  · exact silentPolicy_submitsAtTurn deadlines leaks who past view response chosen event submitted
  · split at chosen
    · rename_i turnEvent _ owned
      exact policyMixture_submitsAtTurn deadlines leaks _ _ who (fun slot =>
        turnScheduledPolicy_submitsAtTurn deadlines leaks _ _ _ _ who
          (referenceTurn_submitsAtTurn deadlines leaks bound reference who
            turnEvent)
          (silentPolicy_submitsAtTurn deadlines leaks who)) past view response
            chosen event submitted
    · exact silentPolicy_submitsAtTurn deadlines leaks who past view response chosen event
        submitted

/-- A round in which `who` submits only at its own turns keeps every recorded
submission of `who` at its turn, whatever the other players do. -/
theorem round_ownSubmissionsAtTurn
    {builder : (reactiveApplication deadlines leaks).Builder}
    {players : Player → (reactiveApplication deadlines leaks).Policy} {who : Player}
    (atTurn : SubmitsAtTurn deadlines leaks (players who) who)
    {execution next : (reactiveApplication deadlines leaks).Execution}
    (valid : OwnSubmissionsAtTurn deadlines leaks execution who)
    (reached : next ∈
        ((reactiveApplication deadlines leaks).round builder players
        execution).support) :
    OwnSubmissionsAtTurn deadlines leaks next who := by
  let app := reactiveApplication deadlines leaks
  obtain ⟨command, _, middle, moved, cases⟩ := round_cases deadlines leaks reached
  have recallEq := app.environmentStep_recall execution middle command moved
  rcases cases with ⟨_, rfl⟩ | ⟨responder, _, response, chosen, rfl⟩
  · intro entry member
    rw [recallEq] at member
    exact valid entry member
  · intro entry member event submitted
    by_cases same : responder = who
    · subst responder
      obtain ⟨emitted, recalled, _⟩ := respond_recall_self deadlines leaks middle who response
      rw [recalled] at member
      rcases List.mem_append.mp member with prior | fresh
      · rw [recallEq] at prior
        exact valid entry prior event submitted
      · rw [List.mem_singleton] at fresh
        subst fresh
        exact atTurn _ _ response chosen event submitted
    · rw [app.respond_recall_other middle responder who (fun equal => same equal.symm)
        response, recallEq] at member
      exact valid entry member event submitted

/-- Every initialized round preserves one player's submission discipline,
independently of the other players and the initial ledger law. -/
theorem SubmitsAtTurn.roundsFrom
    {builder : (reactiveApplication deadlines leaks).Builder}
    {players : Player → (reactiveApplication deadlines leaks).Policy} {who : Player}
    (atTurn : SubmitsAtTurn deadlines leaks (players who) who)
    (initial : PMF (reactiveApplication deadlines leaks).State) :
    ∀ (count : Nat) (execution : (reactiveApplication deadlines leaks).Execution),
      execution ∈ ((reactiveApplication deadlines leaks).roundsFrom initial
        builder players count).support → OwnSubmissionsAtTurn deadlines leaks execution who := by
  let app := reactiveApplication deadlines leaks
  intro count
  induction count with
  | zero =>
      intro execution supported
      obtain ⟨state, _, reached⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ supported)
      cases (PMF.mem_support_pure_iff _ _).mp reached
      intro entry member
      cases member
  | succ count ih =>
      intro execution supported
      rw [app.roundsFrom_succ initial builder players count] at supported
      obtain ⟨prior, priorMember, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ supported)
      exact round_ownSubmissionsAtTurn deadlines leaks atTurn (ih prior priorMember) moved

end

section

/-! ## Event identities and fresh submissions of timed ledger clients -/

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

local notation "app" => reactiveApplication deadlines leaks

/-- A submission from a timed client names its current turn and has no earlier record
in the player's own recall. This holds for every timing distribution. -/
theorem turnPolicy_submission (bound : graph.EventId → Nat) (turns : Nat)
    (timing : Ledger.TurnTiming graph turns) (client : graph.BehavioralProfile)
    (owner : Player) (past : List (app).PlayerEntry) (view : (app).PlayerView)
    (response : (app).Action)
    (member : response ∈ (turnPolicy deadlines leaks bound turns timing client owner past
      view).support) (event : graph.EventId)
    (named : submittedEvent? deadlines leaks response = some event) :
    view.application.publicView.ownTurn? owner = some event ∧
      eventRecorded deadlines leaks past event = false := by
  have silent (chosen : response ∈ ((app).silentPolicy past view).support) : False := by
    obtain rfl := (app).silentPolicy_cases past view response chosen
    cases named
  have serving := turnPolicy_submitsAtTurn deadlines leaks bound turns timing client owner past
    view response member event named
  refine ⟨serving, ?_⟩
  have owned := (view.application.publicView.ownTurn?_spec owner event serving).2
  simp only [turnPolicy, serving, dite_eq_left owned, ReactiveApplication.policyMixture_policy,
    PMF.support_bind] at member
  obtain ⟨slot, _, branch⟩ := Set.mem_iUnion₂.mp member
  by_contra recorded
  have already := Bool.eq_true_of_not_eq_false recorded
  simp only [turnFamily, ReactiveApplication.turnScheduledPolicy, referenceTurn, already,
    ↓reduceIte, ite_self] at branch
  exact silent branch

end

end Vegas.Ledger
