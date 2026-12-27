module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ForeignPublicationTraffic
public import Vegas.Pending.ForeignBindingTraffic

@[expose] public section

/-! # Turns read from the environment's recall

Every recorded response answers an activation recorded by the environment, at
the environment's public view, and every recorded activation has such a
response. So whether an owner has had a turn at an event is read from the
environment's recall alone: two executions with one environment recall agree on
which owners have had a turn at which events.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Every recorded response answers a recorded activation of its player at the
environment's public view. -/
def ResponsesActivated (execution : (app).Execution) :
    Prop := ∀ who, ∀ answer ∈ execution.logs who, ∃ entry ∈ execution.environmentRecall,
    entry.command = .activate who ∧
      answer.beforeView.application.publicView = entry.beforeView.application

/-- Every round keeps recorded responses answering recorded activations. -/
theorem round_responsesActivated
    {scheduler : (app).Scheduler}
    {players : Player → (app).Policy}
    {execution next : (app).Execution}
    (valid : ResponsesActivated execution)
    (reached : next ∈ ((app).round scheduler players execution).support) :
    ResponsesActivated next := by
  obtain ⟨command, selected, dispatched⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
  have recorded := (app).dispatch_environmentRecall players command execution next dispatched
  obtain ⟨middle', moved', resumed⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ dispatched)
  have recallEq := (app).environmentStep_recall execution middle' command moved'
  have older (entry : (app).EnvironmentEntry) (member : entry ∈ execution.environmentRecall) :
      entry ∈ next.environmentRecall := by
    rw [recorded]
    exact List.mem_append_left _ member
  intro who answer member
  change next ∈ ((app).resume players (command.actor? app) middle').support at resumed
  cases actor : command.actor? app with
  | none =>
      rw [actor] at resumed
      simp only [ReactiveApplication.resume, PMF.mem_support_pure_iff] at resumed
      subst resumed
      rw [recallEq] at member
      obtain ⟨entry, entryMember, activated, viewEq⟩ := valid who answer member
      exact ⟨entry, older entry entryMember, activated, viewEq⟩
  | some player =>
      rw [actor] at resumed
      change next ∈ ((app).invoke players player middle').support at resumed
      rw [ReactiveApplication.invoke, PMF.support_map] at resumed
      obtain ⟨response, _, rfl⟩ := resumed
      have activated : command = .activate player := by
        cases command <;> first | (cases actor; rfl) | cases actor
      subst activated
      by_cases same : who = player
      · subst same
        obtain ⟨emitted, recalled, _⟩ := respond_recall_self _ leaks middle' who response
        rw [recalled] at member
        rcases List.mem_append.mp member with prior | fresh
        · rw [recallEq] at prior
          obtain ⟨entry, entryMember, activatedEntry, viewEq⟩ := valid who answer prior
          exact ⟨entry, older entry entryMember, activatedEntry, viewEq⟩
        · rw [List.mem_singleton] at fresh
          subst fresh
          have sameApp := activation_application timeouts leaks execution middle' who moved'
          refine ⟨⟨execution.observeEnvironment app, .activate who⟩, ?_, rfl, ?_⟩
          · rw [recorded]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          · change middle'.application.publicView = execution.application.publicView
            rw [sameApp]
      · rw [(app).respond_recall_other middle' player who same response, recallEq] at member
        obtain ⟨entry, entryMember, activatedEntry, viewEq⟩ := valid who answer member
        exact ⟨entry, older entry entryMember, activatedEntry, viewEq⟩
/-- In completed rounds every recorded response answers a recorded activation. -/
theorem roundsFrom_responsesActivated
    {scheduler : (app).Scheduler}
    {players : Player → (app).Policy} (count : Nat)
    (execution : (app).Execution)
    (supported : execution ∈
        ((app).roundsFrom (inputs.map State.initial) scheduler players count).support) :
    ResponsesActivated execution := by
  induction count generalizing execution with
  | zero =>
      obtain ⟨state, _, reached⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ supported)
      cases (PMF.mem_support_pure_iff _ _).mp reached
      intro who answer member
      cases member
  | succ count ih =>
      rw [(app).roundsFrom_succ (inputs.map State.initial) scheduler players count]
        at supported
      obtain ⟨prior, priorMem, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ supported)
      exact round_responsesActivated (ih prior priorMem) moved

/-- **Turns are read from the environment's recall.** An owner has had no turn
at an event exactly when no recorded activation of it saw that event as its
turn. -/
theorem ownerTurns_eq_zero_iff
    {execution : (app).Execution}
    (answered : ActivationsAnswered timeouts leaks execution)
    (activated : ResponsesActivated execution) (owner : Player)
    (event : graph.EventId) :
    ownerTurns owner event execution = 0 ↔
      ∀ entry ∈ execution.environmentRecall, entry.command = .activate owner →
        entry.beforeView.application.ownTurn? owner ≠ some event := by
  unfold ownerTurns
  rw [List.countP_eq_zero]
  constructor
  · intro none entry member command turn
    obtain ⟨answer, answerMember, viewEq⟩ := answered entry member owner command
    exact none answer answerMember (by rw [viewEq, turn]; exact decide_eq_true rfl)
  · intro none answer member turn
    obtain ⟨entry, entryMember, command, viewEq⟩ := activated owner answer member
    apply none entry entryMember command
    rw [← viewEq]
    exact of_decide_eq_true turn

/-- Two executions with one environment recall agree on which owners have had
a turn at which events. -/
theorem ownerTurns_eq_zero_congr
    {left right : (app).Execution}
    (leftAnswered : ActivationsAnswered timeouts leaks left)
    (leftActivated : ResponsesActivated left)
    (rightAnswered : ActivationsAnswered timeouts leaks right)
    (rightActivated : ResponsesActivated right)
    (recalls : left.environmentRecall = right.environmentRecall) (owner : Player)
    (event : graph.EventId) :
    ownerTurns owner event left = 0 ↔ ownerTurns owner event right = 0 := by
  rw [ownerTurns_eq_zero_iff leftAnswered leftActivated,
    ownerTurns_eq_zero_iff rightAnswered rightActivated, recalls]

end Vegas
