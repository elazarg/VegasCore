module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CallSettlement
public import Vegas.Pending.FirstCallback
public import Vegas.Pending.CanonicalAcceptance
public import Vegas.Pending.CanonicalSlots
public import Vegas.Pending.OwnFreshCalls
public import Vegas.Pending.TurnSubmissionDiscipline
public import Vegas.Pending.ForeignBindingTraffic
public import Vegas.Pending.CanonicalTransmission
public import Vegas.Pending.TurnClientActionDistribution
public import Vegas.Pending.ReactiveGraphSteps

@[expose] public section

/-! # First-turn deadlines for supported submissions

At a solitary owned event, the inclusion budget protects the first opportunity.
Every supported effective, non-silent decision then records a fresh call. It
suffices to check support on the graph predecessors of the final configuration,
so a persistent reason for silence can be ruled out at the endpoint.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- A prior turn at the event has a protected fresh call in the owner's recall. -/
def TurnHasFreshCall
    (bound : graph.EventId → Nat)
    (execution : (app).Execution) (owner : Player)
    (event : graph.EventId) : Prop :=
  (∃ entry ∈ execution.logs owner,
    entry.beforeView.application.publicView.ownTurn? owner = some event) →
  ∃ entry ∈ execution.logs owner, ∃ message,
    FreshCall timeouts leaks owner event bound entry message

private theorem turnHasFreshCall_round {event : graph.EventId}
    (unique : graph.OwnerSolitary event) {horizon : Nat}
    {scheduler : (app).Scheduler}
    {delay bound : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
        (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    (remaining : Nat)
    (execution next : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨remaining + 1, none, execution⟩))
    (answered : ActivationsAnswered timeouts leaks execution)
    (atTurn : OwnSubmissionsAtTurn timeouts leaks execution owner)
    (submits : execution.application.config.cut.Ready event →
      owner ∉ execution.application.config.defaulted →
      ∀ action ∈ (actionDistribution reference execution.application.config event).support,
        EffectiveAction execution.application.config event action ∧ ¬ SilentAction event action)
    (called : TurnHasFreshCall bound execution owner event)
    (reached : next ∈ ((app).round scheduler players execution).support) :
    TurnHasFreshCall bound next owner event := by
  have facts := legalFacts timeouts leaks inputs horizon scheduler _ trace
  obtain ⟨command, selected, middle, moved, cases⟩ := round_cases timeouts leaks reached
  have recallEq := (app).environmentStep_recall execution middle command moved
  have calledMiddle : TurnHasFreshCall bound middle owner event := by
    intro turned
    rw [recallEq] at turned
    obtain ⟨entry, member, message, call⟩ := called turned
    exact ⟨entry, by rw [recallEq]; exact member, message, call⟩
  rcases cases with ⟨_, rfl⟩ | ⟨who, active, response, chosen, rfl⟩
  · exact calledMiddle
  by_cases same : who = owner
  swap
  · have recallSame := (app).respond_recall_other middle who owner (Ne.symm same) response
    intro turned
    rw [recallSame] at turned
    obtain ⟨entry, member, message, call⟩ := calledMiddle turned
    exact ⟨entry, by rw [recallSame]; exact member, message, call⟩
  subst who
  obtain ⟨emitted, recalled, _⟩ := respond_recall_self _ leaks middle owner response
  intro ⟨entry, member, turn⟩
  have old (prior : ∃ entry ∈ middle.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner = some event) :
      ∃ entry ∈ (middle.respond app owner response).logs owner, ∃ message,
        FreshCall timeouts leaks owner event bound entry message := by
    obtain ⟨call, callMember, message, isCall⟩ := calledMiddle prior
    exact ⟨call, by rw [recalled]; exact List.mem_append_left _ callMember, message, isCall⟩
  rw [recalled] at member
  rcases List.mem_append.mp member with present | fresh
  · exact old ⟨entry, present, turn⟩
  obtain rfl := List.mem_singleton.mp fresh
  by_cases prior : ∃ entry ∈ middle.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner = some event
  · exact old prior
  have never : ∀ entry ∈ middle.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner ≠ some event :=
    fun entry present equal => prior ⟨entry, present, equal⟩
  have commandEq : command = .activate owner := by
    cases command <;> simp_all [ReactiveApplication.Command.actor?]
  subst commandEq
  have appEq := activation_application timeouts leaks execution middle owner moved
  have turnNow : middle.application.publicView.ownTurn? owner = some event := turn
  obtain ⟨readyView, owned⟩ := middle.application.publicView.ownTurn?_spec owner event turnNow
  have ready := (middle.application.publicView_eventReady event).mp readyView
  have readyBefore : execution.application.config.cut.Ready event := by
    rw [← appEq]
    exact ready
  have activeBefore := execution.application.active_of_ready_owned facts.quiescent readyBefore
    owned
  have first := (turnIndex_eq_zero_iff (timeouts := timeouts)
    (leaks := leaks) (past := middle.logs owner)
      (view := middle.observe (app) owner)).mpr ⟨turnNow, never⟩
  have firstBefore : turnIndex timeouts
    leaks owner event (execution.logs owner)
      (middle.observe app owner) = some 0 := by
    rw [← recallEq]
    exact first
  have fits := firstTurn_inclusionFits timeouts leaks unique contract timely trace answered owned
      readyBefore
    firstBefore
  have fitsMiddle : middle.application.publicView.InclusionFitsDeadline
      timeouts bound event := by
    rw [appEq]
    exact fits
  obtain ⟨middleTrace⟩ := (app).raw_trace_environment (inputs.map State.initial) horizon
    scheduler remaining execution middle (.activate owner) trace selected moved
  rw [active] at middleTrace
  have unrecorded : eventRecorded timeouts leaks (middle.logs owner)
      event = false := by
    apply Bool.eq_false_of_not_eq_true
    intro recorded
    obtain ⟨earlier, present, named⟩ :=
      (eventRecorded_iff timeouts leaks _ event).mp recorded
    have presentBefore : earlier ∈ execution.logs owner := by
      rw [← recallEq]
      exact present
    exact never earlier present (atTurn earlier presentBefore event named)
  have law := turnPolicy_first_actionDistribution timeouts
    leaks reference bound turns owner middle event first owned unrecorded fitsMiddle
  rw [follows, law, PMF.support_map] at chosen
  obtain ⟨action, supported, rfl⟩ := chosen
  have activeMiddle : owner ∉ middle.application.config.defaulted := by
    rwa [appEq]
  rw [← appEq] at submits
  obtain ⟨effective, loud⟩ := submits ready activeMiddle action supported
  obtain ⟨material, transmits⟩ := canonicalServiceDecision_transmits_of_effective
    timeouts _ middleTrace owner event turnNow action effective loud
  have call := canonical_freshCall middleTrace bound owner event turnNow fitsMiddle
    action material transmits
  rw [respond_recall, ite_eq_left rfl, transmits]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, call⟩

/-- A first-turn client stays within the deadline of a ready event whenever every
supported action on its ready, active predecessors sends an effective call. The
initial history may already contain a turn if its fresh call is recorded. -/
theorem firstTurn_withinDeadline_runRounds {horizon remaining count : Nat}
    {scheduler : (app).Scheduler}
    {delay bound : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (event : graph.EventId)
    (unique : graph.OwnerSolitary event)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    (execution next : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨remaining + count, none, execution⟩))
    (truthful : OwnSubmissionsAtTurn timeouts leaks execution owner)
    (answered : ActivationsAnswered timeouts leaks execution)
    (calls : OwnFreshCalls bound execution owner)
    (once : OneCallPerEvent execution owner)
    (owned : graph.actor? event = some owner)
    (called : TurnHasFreshCall bound execution owner event)
    (submits : ∀ config : graph.Config,
      Relation.ReflTransGen Config.Step config next.application.config →
      config.cut.Ready event → owner ∉ config.defaulted →
      ∀ action ∈ (actionDistribution reference config event).support,
        EffectiveAction config event action ∧ ¬ SilentAction event action)
    (reached : next ∈ ((app).runRounds scheduler players count execution).support)
    (ready : next.application.config.cut.Ready event) :
    next.application.WithinDeadline timeouts event := by
  induction count generalizing execution with
  | zero =>
      have same : next = execution := (PMF.mem_support_pure_iff _ _).mp reached
      subst execution
      by_cases turned : ∃ entry ∈ next.logs owner,
          entry.beforeView.application.publicView.ownTurn? owner = some event
      · obtain ⟨entry, member, message, call⟩ := called turned
        obtain ⟨earlier, later, split⟩ := List.mem_iff_append.mp member
        have sole := FreshCall.sole trace owner event once earlier entry later message split
          call
        have settled := settlesFreshCalls_history timeouts leaks contract.inclusion owner event
            unique
          owned trace earlier entry later message split call sole
        exact FreshCall.withinDeadline timeouts leaks owner event owned trace
          (ProtectedInclusion.at timeouts leaks contract.inclusion _
            trace) earlier entry later message split call sole settled ready.1
      · have never : ∀ entry ∈ next.logs owner,
            entry.beforeView.application.publicView.ownTurn? owner ≠ some event :=
          fun entry present equal => turned ⟨entry, present, equal⟩
        have first := (turnIndex_eq_zero_iff (timeouts := timeouts)
          (leaks := leaks) (past := next.logs owner)
          (view := next.observe (app)
            owner)).mpr ⟨next.application.ownTurn?_of_ready unique ready owned, never⟩
        exact (firstTurn_inclusionFits timeouts leaks unique contract timely trace answered owned
          ready
          first).withinDeadline
  | succ count ih =>
      have path := reactive_runRounds_graph_steps timeouts leaks
        scheduler players (count + 1) execution next reached
      obtain ⟨middle, moved, rest⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      have budget : remaining + (count + 1) = (remaining + count) + 1 := by omega
      rw [budget] at trace
      obtain ⟨middleTrace⟩ := (app).raw_trace_round (inputs.map State.initial) horizon
        scheduler players (remaining + count) execution middle trace moved
      have calledMiddle := turnHasFreshCall_round unique contract timely players owner reference
        follows (remaining + count) execution middle trace answered truthful (submits _ path)
        called moved
      have truthfulMiddle := round_ownSubmissionsAtTurn
        timeouts leaks
        (follows ▸ turnPolicy_submitsAtTurn timeouts leaks bound turns
          firstTurnTiming reference owner) truthful moved
      have answeredMiddle := round_activationsAnswered timeouts leaks answered moved
      have freshMiddle := turnPolicy_round_freshCalls firstTurnTiming
        reference follows calls once moved
      exact ih middle middleTrace truthfulMiddle answeredMiddle freshMiddle.1 freshMiddle.2
        calledMiddle rest

end Vegas
