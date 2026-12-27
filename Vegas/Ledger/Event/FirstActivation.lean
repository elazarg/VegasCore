module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ActivationRecall
public import Vegas.Ledger.Client.Turn
public import Vegas.Ledger.Response.SilentAction
public import Interaction.Trace.Stopping
public import Interaction.Trace.RawRoundTrace

@[expose] public section

/-! # Waiting for the first activation of a solitary owned event -/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

variable {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- The reaction bound: an owner whose ready event's deadline is
past its reaction bound has had a turn there. -/
private theorem reaction_turn {event : graph.EventId}
    (ownerSolitary : graph.OwnerSolitary event)
    {horizon : Nat}
    {builder : (app).Builder}
    {delay bound : graph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks
        (inputs.map State.initial) horizon builder delay bound) {remaining : Nat}
    {execution : (app).Execution}
    (trace :
        ((app).protocol (inputs.map State.initial)
        horizon builder).Trace (some ⟨remaining, none, execution⟩))
    (answered : ActivationsAnswered deadlines leaks execution) {owner : Player}
    (owned : graph.actor? event = some owner)
    (ready : execution.application.config.cut.Ready event) (entered : Nat)
    (activated : execution.application.readySince event = some entered)
    (late : entered + delay event < execution.application.clock) :
    ∃ entry ∈ execution.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner = some event := by
  have facts := legalFacts deadlines leaks inputs horizon builder _ trace
  obtain ⟨scheduled, member, activate, _, seenReady⟩ := timely.reaction _ trace event owner
    entered owned ((execution.application.publicView_eventReady event).mpr ready) activated late
  obtain ⟨answer, answerMember, viewEq⟩ := answered scheduled member owner activate
  have seen : answer.beforeView.application.publicView.EventReady event := by
    rw [viewEq]
    exact seenReady
  exact ⟨answer, answerMember,
    ownTurn?_of_entry_ready deadlines leaks execution facts.eventStable owner answer
      answerMember event ownerSolitary owned seen ready⟩

/-- The first ready own turn is protected under the reaction and inclusion
budget. The view may be the freshly sampled activation view: only its first
turn count is needed, while the clock and readiness come from the actual raw
builder boundary. -/
theorem firstTurn_inclusionFits {event : graph.EventId}
    (ownerSolitary : graph.OwnerSolitary event)
    {horizon : Nat}
    {builder : (app).Builder}
    {delay bound : graph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks
        (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    {remaining : Nat} {execution : (app).Execution}
    (trace :
        ((app).protocol (inputs.map State.initial)
        horizon builder).Trace (some ⟨remaining, none, execution⟩))
    (answered : ActivationsAnswered deadlines leaks execution)
    {owner : Player}
    (owned : graph.actor? event = some owner)
    (ready : execution.application.config.cut.Ready event)
    {view : (app).PlayerView}
    (first : turnIndex deadlines leaks owner event (execution.logs owner) view =
        some 0) :
    execution.application.publicView.InclusionFitsDeadline deadlines
        bound event := by
  obtain ⟨inputs, _, invariant⟩ :=
    reactive_history_invariant deadlines leaks
      inputs horizon builder trace
  obtain ⟨entered, activated⟩ := invariant.readySince_eq_some_of_ready_actor event ready
    (by rw [owned]; rfl)
  have early : execution.application.clock ≤ entered + delay event := by
    by_contra late
    obtain ⟨answer, member, turn⟩ := reaction_turn deadlines leaks ownerSolitary timely trace
      answered owned ready entered activated (by omega)
    exact (turnIndex_eq_zero_iff.mp first).2 answer member turn
  have budget := meets event (by rw [owned]; rfl)
  change (match execution.application.readySince event with
    | none => False
    | some started => execution.application.clock - started + bound event <
        deadlines.duration event)
  rw [activated]
  omega

private theorem waiting_no_pending
    {horizon : Nat} {builder : (app).Builder}
    (control : (app).Control)
    (trace : ((app).protocol (inputs.map State.initial)
      horizon builder).Trace (some control))
    (owner : Player) (event : graph.EventId)
    (truthful : OwnSubmissionsAtTurn deadlines leaks control.execution owner)
    (never : ∀ entry ∈ control.execution.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner ≠ some event) :
    ∀ message ∈ control.execution.network.pending, message.sender = owner →
      message.payload.packet.event? graph ≠ some event := by
  have facts := legalFacts deadlines leaks inputs horizon builder control trace
  intro message pending sender named
  obtain ⟨entry, entryPresent, material, transmitted, _emitted, state, known, packet⟩ :=
    facts.provenance.pending message pending
  have old : entry ∈ control.execution.logs owner := sender ▸ entryPresent
  have call : material.prepared.packet = message.payload.packet :=
    congrArg (fun value => value.packet) packet
  have submitted : (submittedEvent? deadlines) leaks entry.action = some event := by
    simp only [Ledger.submittedEvent?, transmitted]
    rw [call]
    exact named
  exact never entry old (truthful entry old event submitted)

/-- A protected first response determines the completion law from the preceding
builder boundary. -/
theorem first_activation_runUntil
    {horizon : Nat} (builder : (app).Builder)
    (players : Player → (app).Policy)
    (delay bound : graph.EventId → Nat)
    {Result : Type*} (continuation : graph.Config → PMF Result)
    (timely : TimelyBuilder deadlines leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner) (solitary :
      graph.Solitary event)
    (action : graph.Action event)
    (atResponse : ∀ remaining (execution : (app).Execution),
      ((app).protocol
        (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining, some owner, execution⟩) →
      ∀ ready : execution.application.config.cut.Ready event,
      turnIndex deadlines leaks owner event (execution.logs owner)
        (execution.observe (app) owner) = some 0 →
      execution.application.publicView.InclusionFitsDeadline deadlines bound event →
      OwnSubmissionsAtTurn deadlines leaks execution owner →
      (∀ entry ∈ execution.logs owner,
        entry.beforeView.application.publicView.ownTurn? owner ≠ some event) →
      EffectiveAction execution.application.config event action →
      ∀ response ∈ (players owner (execution.logs owner)
          (execution.observe (app) owner)).support,
        (((app).runUntil builder players
          (fun final => event ∈ final.application.config.cut.completed) remaining
          (execution.respond (app) owner response)).bind fun
            final =>
          continuation final.application.config) =
        (execution.application.config.step event ready action).bind fun after =>
          continuation after) :
    ∀ remaining (execution : (app).Execution),
      ((app).protocol
        (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining, none, execution⟩) →
      ∀ ready : execution.application.config.cut.Ready event,
      OwnSubmissionsAtTurn deadlines leaks execution owner →
      (∀ entry ∈ execution.logs owner,
        entry.beforeView.application.publicView.ownTurn? owner ≠ some event) →
      ActivationsAnswered deadlines leaks execution →
      EffectiveAction execution.application.config event action →
      (((app).runUntil builder players
        (fun final => event ∈ final.application.config.cut.completed) remaining execution).bind
        fun final => continuation final.application.config) =
        (execution.application.config.step event ready action).bind fun after =>
          continuation after := by
  classical
  let stop := fun final : (app).Execution => event ∈ final.application.config.cut.completed
  have stepEq {before after : graph.Config} (same : after = before)
      (readyBefore : before.cut.Ready event) (readyAfter : after.cut.Ready event) :
      (after.step event readyAfter action).bind continuation =
        (before.step event readyBefore action).bind continuation := by
    subst after
    rfl
  intro remaining
  induction remaining with
  | zero =>
      intro execution trace ready _ _ _ _
      have terminal := timely.completes _ trace (by exact ⟨rfl, rfl⟩)
      exact (ready.1 (by rw [terminal]; exact Finset.mem_univ _)).elim
  | succ remaining ih =>
      intro execution trace ready truthful never answered effective
      have turn := execution.application.ownTurn?_of_ready solitary.ownerSolitary ready owned
      have first := (turnIndex_eq_zero_iff (deadlines := deadlines) (leaks := leaks)
        (past := execution.logs owner) (view := execution.observe (app) owner)).mpr ⟨turn, never⟩
      have fits := firstTurn_inclusionFits deadlines leaks solitary.ownerSolitary timely meets
        trace answered owned ready first
      have facts := legalFacts deadlines leaks inputs horizon builder _ trace
      have safe := waiting_no_pending deadlines leaks _ trace owner event truthful never
      have pending : ¬ stop execution := ready.1
      change ((app).runUntil builder players stop (remaining + 1) execution).bind
        (fun final => continuation final.application.config) = _
      rw [ReactiveApplication.runUntil, ite_eq_right pending, PMF.bind_bind]
      apply (bind_congr_on_support _ fun next reached => ?_).trans (PMF.bind_const _ _)
      obtain ⟨command, selected, middle, moved, cases⟩ := round_cases deadlines leaks reached
      have sameMiddle := environment_waiting_config_of_solitary deadlines leaks execution middle
        command event solitary owner ready owned fits.withinDeadline facts.quiescent safe moved
      have recallEq := (app).environmentStep_recall execution middle command moved
      have readyMiddle : middle.application.config.cut.Ready event := sameMiddle.symm ▸ ready
      obtain ⟨nextTrace⟩ := (app).raw_trace_round
        (inputs.map State.initial) horizon builder players
        remaining execution next trace reached
      have truthfulMiddle : OwnSubmissionsAtTurn deadlines leaks middle owner := by
        intro entry present
        rw [recallEq] at present
        exact truthful entry present
      rcases cases with ⟨_, nextEq⟩ | ⟨who, active, response, member, nextEq⟩
      · subst next
        exact (ih middle nextTrace readyMiddle truthfulMiddle
          (by simpa only [recallEq] using never)
          (round_activationsAnswered deadlines leaks answered reached)
          (sameMiddle.symm ▸ effective)).trans (stepEq sameMiddle ready readyMiddle)
      · subst next
        by_cases same : who = owner
        · subst who
          have commandEq : command = .activate owner := by
            cases command <;> simp_all [ReactiveApplication.Command.actor?]
          have appEq := activation_application deadlines leaks execution middle owner
            (commandEq ▸ moved)
          have firstMiddle := (turnIndex_eq_zero_iff (deadlines := deadlines) (leaks := leaks)
              (past := middle.logs owner) (view := middle.observe (app) owner)).mpr
            ⟨middle.application.ownTurn?_of_ready solitary.ownerSolitary readyMiddle owned,
              by simpa only [recallEq] using never⟩
          have fitsMiddle : middle.application.publicView.InclusionFitsDeadline deadlines bound
              event := by rw [appEq]; exact fits
          obtain ⟨middleTrace⟩ := (app).raw_trace_environment
            (inputs.map State.initial) horizon builder
            remaining execution middle command trace selected moved
          rw [active] at middleTrace
          exact (atResponse remaining middle middleTrace readyMiddle firstMiddle fitsMiddle
            truthfulMiddle
            (by simpa only [recallEq] using never)
            (sameMiddle.symm ▸ effective) response member).trans
              (stepEq sameMiddle ready readyMiddle)
        · have sameNext : (middle.respond (app) who response).application.config =
              execution.application.config :=
            ((reactive_respond_application deadlines leaks middle who response).1).trans sameMiddle
          have ownerRecall := (app).respond_recall_other middle who owner (Ne.symm same) response
          have nextRecall : (middle.respond (app) who response).logs owner =
              execution.logs owner := ownerRecall.trans (congrFun recallEq owner)
          have readyNext : (middle.respond (app) who response).application.config.cut.Ready event :=
            sameNext.symm ▸ ready
          exact (ih _ nextTrace readyNext (by
              intro entry present
              rw [nextRecall] at present
              exact truthful entry present)
            (by
              intro entry present
              rw [nextRecall] at present
              exact never entry present)
            (round_activationsAnswered deadlines leaks answered reached)
            (sameNext.symm ▸ effective)).trans (stepEq sameNext ready readyNext)

end Vegas.Ledger
