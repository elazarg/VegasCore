module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceAsyncTimeliness
public import Vegas.Game.SourceServiceFirstTurnOpportunity
public import Vegas.Game.SourceServiceCanonicalAcceptance
public import Vegas.Game.SourceServiceCanonicalSlots
public import Vegas.Game.SourceServiceTurnSubmissions
public import Vegas.Game.SourceServiceFirstTurnMixture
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

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- A prior turn at the event has a protected fresh call in the owner's recall. -/
def TurnHasFreshCall (setup : Setup (Player := Player) (L := L))
    {deps : setup.dataflowGraph.Dependencies}
    {duration : (serviceGraph setup deps).EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (bound : (serviceGraph setup deps).EventId → Nat)
    (execution : (serviceApplication setup deps duration leaks).Execution) (owner : Player)
    (event : (serviceGraph setup deps).EventId) : Prop :=
  (∃ entry ∈ execution.logs owner,
    entry.beforeView.application.publicView.ownTurn? owner = some event) →
  ∃ entry ∈ execution.logs owner, ∃ message,
    FreshCall (serviceTimeouts setup deps duration) leaks owner event bound entry message

private theorem turnHasFreshCall_round {event : (serviceGraph setup deps).EventId}
    (unique : (serviceGraph setup deps).OwnerSolitary event) {horizon : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
        (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (owner : Player)
    {turns : Nat} (reference : (serviceGraph setup deps).BehavioralProfile)
    (follows : players owner = turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
      (firstTurnTiming setup turns deps) reference owner)
    (remaining : Nat)
    (execution next : (serviceApplication setup deps duration leaks).Execution)
    (trace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace
        (some ⟨remaining + 1, none, execution⟩))
    (answered : ActivationsAnswered setup leaks execution)
    (atTurn : OwnSubmissionsAtTurn (serviceTimeouts setup deps duration) leaks execution owner)
    (submits : execution.application.config.cut.Ready event →
      owner ∉ execution.application.config.defaulted →
      ∀ action ∈ (actionDistribution reference execution.application.config event).support,
        EffectiveAction execution.application.config event action ∧ ¬ SilentAction event action)
    (called : TurnHasFreshCall setup leaks bound execution owner event)
    (reached : next ∈ ((serviceApplication setup deps duration leaks).round scheduler players
      execution).support) :
    TurnHasFreshCall setup leaks bound next owner event := by
  let app := serviceApplication setup deps duration leaks
  have facts := legalFacts setup leaks horizon scheduler _ trace
  obtain ⟨command, selected, middle, moved, cases⟩ := round_cases setup leaks reached
  have recallEq := app.environmentStep_recall execution middle command moved
  have calledMiddle : TurnHasFreshCall setup leaks bound middle owner event := by
    intro turned
    rw [recallEq] at turned
    obtain ⟨entry, member, message, call⟩ := called turned
    exact ⟨entry, by rw [recallEq]; exact member, message, call⟩
  rcases cases with ⟨_, rfl⟩ | ⟨who, active, response, chosen, rfl⟩
  · exact calledMiddle
  by_cases same : who = owner
  swap
  · have recallSame := app.respond_recall_other middle who owner (Ne.symm same) response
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
        FreshCall (serviceTimeouts setup deps duration) leaks owner event bound entry message := by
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
  have appEq := activation_application setup leaks execution middle owner moved
  have turnNow : middle.application.publicView.ownTurn? owner = some event := turn
  obtain ⟨readyView, owned⟩ := middle.application.publicView.ownTurn?_spec owner event turnNow
  have ready := (middle.application.publicView_eventReady event).mp readyView
  have readyBefore : execution.application.config.cut.Ready event := by
    rw [← appEq]
    exact ready
  have activeBefore := execution.application.active_of_ready_owned facts.quiescent readyBefore
    owned
  have first := (turnIndex_eq_zero_iff (timeouts := serviceTimeouts setup deps duration)
    (leaks := leaks) (past := middle.logs owner)
      (view := middle.observe (serviceApplication setup deps duration leaks)
      owner)).mpr ⟨turnNow, never⟩
  have firstBefore : turnIndex (serviceTimeouts setup deps duration)
    leaks owner event (execution.logs owner)
      (middle.observe app owner) = some 0 := by
    rw [← recallEq]
    exact first
  have fits := firstTurn_inclusionFits unique contract timely trace answered owned readyBefore
    firstBefore
  have fitsMiddle : middle.application.publicView.InclusionFitsDeadline
      (serviceTimeouts setup deps duration) bound event := by
    rw [appEq]
    exact fits
  obtain ⟨middleTrace⟩ := app.raw_trace_environment (serviceInitialDistribution setup deps) horizon
    scheduler remaining execution middle (.activate owner) trace selected moved
  rw [active] at middleTrace
  have unrecorded : (eventRecorded (serviceTimeouts setup deps duration)) leaks (middle.logs owner)
      event = false := by
    apply Bool.eq_false_of_not_eq_true
    intro recorded
    obtain ⟨earlier, present, named⟩ :=
      ((eventRecorded_iff (serviceTimeouts setup deps duration)) leaks _ event).mp recorded
    have presentBefore : earlier ∈ execution.logs owner := by
      rw [← recallEq]
      exact present
    exact never earlier present (atTurn earlier presentBefore event named)
  have law := turnPolicy_first_actionDistribution (serviceTimeouts setup deps duration)
    leaks reference bound turns owner middle event first owned unrecorded fitsMiddle
  rw [follows, firstTurnTiming, law, PMF.support_map] at chosen
  obtain ⟨action, supported, rfl⟩ := chosen
  have activeMiddle : owner ∉ middle.application.config.defaulted := by
    rwa [appEq]
  rw [← appEq] at submits
  obtain ⟨effective, loud⟩ := submits ready activeMiddle action supported
  obtain ⟨material, transmits⟩ := canonicalServiceDecision_transmits_of_effective
    (serviceTimeouts setup deps duration) _ middleTrace owner event turnNow action effective loud
  have call := canonical_freshCall middleTrace bound owner event turnNow fitsMiddle
    action material transmits
  rw [EventGraphRuntime.respond_recall, ite_eq_left rfl, transmits]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, call⟩

/-- A first-turn client stays within the deadline of a ready event whenever every
supported action on its ready, active predecessors sends an effective call. The
initial history may already contain a turn if its fresh call is recorded. -/
theorem firstTurn_withinDeadline_runRounds {horizon remaining count : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (owner : Player)
    {turns : Nat} (reference : (serviceGraph setup deps).BehavioralProfile)
    (event : (serviceGraph setup deps).EventId)
    (unique : (serviceGraph setup deps).OwnerSolitary event)
    (follows : players owner = turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
      (firstTurnTiming setup turns deps) reference owner)
    (execution next : (serviceApplication setup deps duration leaks).Execution)
    (trace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace
        (some ⟨remaining + count, none, execution⟩))
    (truthful : OwnSubmissionsAtTurn (serviceTimeouts setup deps duration) leaks execution owner)
    (answered : ActivationsAnswered setup leaks execution)
    (calls : OwnFreshCalls setup leaks bound execution owner)
    (once : OneCallPerEvent setup leaks execution owner)
    (owned : (serviceGraph setup deps).actor? event = some owner)
    (called : TurnHasFreshCall setup leaks bound execution owner event)
    (submits : ∀ config : (serviceGraph setup deps).Config,
      Relation.ReflTransGen Config.Step config next.application.config →
      config.cut.Ready event → owner ∉ config.defaulted →
      ∀ action ∈ (actionDistribution reference config event).support,
        EffectiveAction config event action ∧ ¬ SilentAction event action)
    (reached : next ∈ ((serviceApplication setup deps duration leaks).runRounds scheduler players
      count execution).support)
    (ready : next.application.config.cut.Ready event) :
    next.application.WithinDeadline (serviceTimeouts setup deps duration) event := by
  let app := serviceApplication setup deps duration leaks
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
        have settled := settlesFreshCalls_history setup leaks contract.inclusion owner event unique
          owned trace earlier entry later message split call sole
        exact FreshCall.withinDeadline setup leaks owner event owned trace
          (ProtectedInclusion.at (serviceTimeouts setup deps duration) leaks contract.inclusion _
            trace) earlier entry later message split call sole settled ready.1
      · have never : ∀ entry ∈ next.logs owner,
            entry.beforeView.application.publicView.ownTurn? owner ≠ some event :=
          fun entry present equal => turned ⟨entry, present, equal⟩
        have first := (turnIndex_eq_zero_iff (timeouts := serviceTimeouts setup deps duration)
          (leaks := leaks) (past := next.logs owner)
          (view := next.observe (serviceApplication setup deps duration leaks)
            owner)).mpr ⟨next.application.ownTurn?_of_ready unique ready owned, never⟩
        exact (firstTurn_inclusionFits unique contract timely trace answered owned ready
          first).withinDeadline
  | succ count ih =>
      have path := reactive_runRounds_graph_steps (serviceTimeouts setup deps duration) leaks
        scheduler players (count + 1) execution next reached
      obtain ⟨middle, moved, rest⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      have budget : remaining + (count + 1) = (remaining + count) + 1 := by omega
      rw [budget] at trace
      obtain ⟨middleTrace⟩ := app.raw_trace_round (serviceInitialDistribution setup deps) horizon
        scheduler players (remaining + count) execution middle trace moved
      have calledMiddle := turnHasFreshCall_round unique contract timely players owner reference
        follows (remaining + count) execution middle trace answered truthful (submits _ path)
        called moved
      have truthfulMiddle := EventGraphRuntime.round_ownSubmissionsAtTurn
        (serviceTimeouts setup deps duration) leaks
        (follows ▸ sourceServiceTurnPolicy_submitsAtTurn_reference setup leaks bound turns
          (firstTurnTiming setup turns deps) reference owner) truthful moved
      have answeredMiddle := round_activationsAnswered setup leaks answered moved
      have freshMiddle := round_freshCalls_reference (firstTurnTiming setup turns deps)
        reference follows calls once moved
      exact ih middle middleTrace truthfulMiddle answeredMiddle freshMiddle.1 freshMiddle.2
        calledMiddle rest

end Vegas
