module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.PacketSettlement
public import Vegas.Ledger.Event.FirstActivation
public import Vegas.Ledger.Event.CanonicalAcceptance
public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Client.OwnFreshPackets
public import Vegas.Ledger.Client.TurnSubmission
public import Vegas.Ledger.Response.CanonicalTransmission
public import Vegas.Ledger.Client.TurnActionDistribution
public import Vegas.Ledger.Execution.GraphSteps

@[expose] public section

/-! # First-turn deadlines for supported submissions

At a solitary owned event, the inclusion budget protects the first turn.
Every supported effective, non-silent decision then records a fresh packet. It
suffices to check support on the graph predecessors of the final configuration,
so a persistent reason for silence can be ruled out at the endpoint.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction Ledger EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- A prior turn at the event has a protected fresh packet in the owner's recall. -/
def TurnHasFreshPacket
    (bound : graph.EventId → Nat)
    (execution : (app).Execution) (owner : Player)
    (event : graph.EventId) : Prop :=
  (∃ entry ∈ execution.logs owner,
    entry.beforeView.application.publicView.ownTurn? owner = some event) →
  ∃ entry ∈ execution.logs owner, ∃ message,
    FreshPacket deadlines leaks owner event bound entry message

private theorem turnHasFreshPacket_round {event : graph.EventId}
    (unique : graph.OwnerSolitary event) {horizon : Nat}
    {builder : (app).Builder}
    {delay bound : graph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks
        (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (follows : players owner = turnPolicy deadlines leaks bound turns
      firstTurnTiming reference owner)
    (remaining : Nat)
    (execution next : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining + 1, none, execution⟩))
    (answered : ActivationsAnswered deadlines leaks execution)
    (atTurn : OwnSubmissionsAtTurn deadlines leaks execution owner)
    (submits : execution.application.config.cut.Ready event →
      owner ∉ execution.application.config.disqualified →
      ∀ action ∈ (actionDistribution reference execution.application.config event).support,
        EffectiveAction execution.application.config event action ∧ ¬ SilentAction event action)
    (called : TurnHasFreshPacket bound execution owner event)
    (reached : next ∈ ((app).round builder players execution).support) :
    TurnHasFreshPacket bound next owner event := by
  have facts := legalFacts deadlines leaks inputs horizon builder _ trace
  obtain ⟨command, selected, middle, moved, cases⟩ := round_cases deadlines leaks reached
  have recallEq := (app).environmentStep_recall execution middle command moved
  have calledMiddle : TurnHasFreshPacket bound middle owner event := by
    intro turned
    rw [recallEq] at turned
    obtain ⟨entry, member, message, packet⟩ := called turned
    exact ⟨entry, by rw [recallEq]; exact member, message, packet⟩
  rcases cases with ⟨_, rfl⟩ | ⟨who, active, response, chosen, rfl⟩
  · exact calledMiddle
  by_cases same : who = owner
  swap
  · have recallSame := (app).respond_recall_other middle who owner (Ne.symm same) response
    intro turned
    rw [recallSame] at turned
    obtain ⟨entry, member, message, packet⟩ := calledMiddle turned
    exact ⟨entry, by rw [recallSame]; exact member, message, packet⟩
  subst who
  obtain ⟨emitted, recalled, _⟩ := respond_recall_self _ leaks middle owner response
  intro ⟨entry, member, turn⟩
  have old (prior : ∃ entry ∈ middle.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner = some event) :
      ∃ entry ∈ (middle.respond app owner response).logs owner, ∃ message,
        FreshPacket deadlines leaks owner event bound entry message := by
    obtain ⟨packet, packetMember, message, isPacket⟩ := calledMiddle prior
    exact ⟨packet, by rw [recalled]; exact List.mem_append_left _ packetMember, message, isPacket⟩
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
  have appEq := activation_application deadlines leaks execution middle owner moved
  have turnNow : middle.application.publicView.ownTurn? owner = some event := turn
  obtain ⟨readyView, owned⟩ := middle.application.publicView.ownTurn?_spec owner event turnNow
  have ready := (middle.application.publicView_eventReady event).mp readyView
  have readyBefore : execution.application.config.cut.Ready event := by
    rw [← appEq]
    exact ready
  have activeBefore := execution.application.active_of_ready_owned facts.quiescent readyBefore
    owned
  have first := (turnIndex_eq_zero_iff (deadlines := deadlines)
    (leaks := leaks) (past := middle.logs owner)
      (view := middle.observe (app) owner)).mpr ⟨turnNow, never⟩
  have firstBefore : turnIndex deadlines
    leaks owner event (execution.logs owner)
      (middle.observe app owner) = some 0 := by
    rw [← recallEq]
    exact first
  have fits := firstTurn_inclusionFits deadlines leaks unique timely meets trace answered owned
      readyBefore
    firstBefore
  have fitsMiddle : middle.application.publicView.InclusionFitsDeadline
      deadlines bound event := by
    rw [appEq]
    exact fits
  obtain ⟨middleTrace⟩ := (app).raw_trace_environment (inputs.map State.initial) horizon
    builder remaining execution middle (.activate owner) trace selected moved
  rw [active] at middleTrace
  have unrecorded : eventRecorded deadlines leaks (middle.logs owner)
      event = false := by
    apply Bool.eq_false_of_not_eq_true
    intro recorded
    obtain ⟨earlier, present, named⟩ :=
      (eventRecorded_iff deadlines leaks _ event).mp recorded
    have presentBefore : earlier ∈ execution.logs owner := by
      rw [← recallEq]
      exact present
    exact never earlier present (atTurn earlier presentBefore event named)
  have law := turnPolicy_first_actionDistribution deadlines
    leaks reference bound turns owner middle event first owned unrecorded fitsMiddle
  rw [follows, law, PMF.support_map] at chosen
  obtain ⟨action, supported, rfl⟩ := chosen
  have activeMiddle : owner ∉ middle.application.config.disqualified := by
    rwa [appEq]
  rw [← appEq] at submits
  obtain ⟨effective, loud⟩ := submits ready activeMiddle action supported
  obtain ⟨material, transmits⟩ := canonicalResponse_transmits_of_effective
    deadlines _ middleTrace owner event turnNow action effective loud
  have packet := canonical_freshPacket middleTrace bound owner event turnNow fitsMiddle
    action material transmits
  rw [respond_recall, ite_eq_left rfl, transmits]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, packet⟩

/-- A first-turn client stays within the deadline of a ready event whenever every
supported action on its ready, active predecessors sends an effective packet. The
initial history may already contain a turn if its fresh packet is recorded. -/
theorem firstTurn_withinDeadline_runRounds {horizon remaining count : Nat}
    {builder : (app).Builder}
    {delay bound : graph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (event : graph.EventId)
    (unique : graph.OwnerSolitary event)
    (follows : players owner = turnPolicy deadlines leaks bound turns
      firstTurnTiming reference owner)
    (execution next : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining + count, none, execution⟩))
    (truthful : OwnSubmissionsAtTurn deadlines leaks execution owner)
    (answered : ActivationsAnswered deadlines leaks execution)
    (packets : OwnFreshPackets bound execution owner)
    (once : OnePacketPerEvent execution owner)
    (owned : graph.actor? event = some owner)
    (called : TurnHasFreshPacket bound execution owner event)
    (submits : ∀ config : graph.Config,
      Relation.ReflTransGen Config.Step config next.application.config →
      config.cut.Ready event → owner ∉ config.disqualified →
      ∀ action ∈ (actionDistribution reference config event).support,
        EffectiveAction config event action ∧ ¬ SilentAction event action)
    (reached : next ∈ ((app).runRounds builder players count execution).support)
    (ready : next.application.config.cut.Ready event) :
    next.application.WithinDeadline deadlines event := by
  induction count generalizing execution with
  | zero =>
      have same : next = execution := (PMF.mem_support_pure_iff _ _).mp reached
      subst execution
      by_cases turned : ∃ entry ∈ next.logs owner,
          entry.beforeView.application.publicView.ownTurn? owner = some event
      · obtain ⟨entry, member, message, packet⟩ := called turned
        obtain ⟨earlier, later, split⟩ := List.mem_iff_append.mp member
        have sole := FreshPacket.sole trace owner event once earlier entry later
          message split packet
        have settled := settlesFreshPackets_history deadlines leaks timely.inclusion owner event
            unique
          owned trace earlier entry later message split packet sole
        exact FreshPacket.withinDeadline deadlines leaks owner event owned trace
          (InclusionBound.at deadlines leaks timely.inclusion _
            trace) earlier entry later message split packet sole settled ready.1
      · have never : ∀ entry ∈ next.logs owner,
            entry.beforeView.application.publicView.ownTurn? owner ≠ some event :=
          fun entry present equal => turned ⟨entry, present, equal⟩
        have first := (turnIndex_eq_zero_iff (deadlines := deadlines)
          (leaks := leaks) (past := next.logs owner)
          (view := next.observe (app)
            owner)).mpr ⟨next.application.ownTurn?_of_ready unique ready owned, never⟩
        exact (firstTurn_inclusionFits deadlines leaks unique timely meets trace answered owned
          ready
          first).withinDeadline
  | succ count ih =>
      have path := reactive_runRounds_graph_steps deadlines leaks
        builder players (count + 1) execution next reached
      obtain ⟨middle, moved, rest⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      have budget : remaining + (count + 1) = (remaining + count) + 1 := by omega
      rw [budget] at trace
      obtain ⟨middleTrace⟩ := (app).raw_trace_round (inputs.map State.initial) horizon
        builder players (remaining + count) execution middle trace moved
      have calledMiddle := turnHasFreshPacket_round unique timely meets players owner reference
        follows (remaining + count) execution middle trace answered truthful (submits _ path)
        called moved
      have truthfulMiddle := round_ownSubmissionsAtTurn
        deadlines leaks
        (follows ▸ turnPolicy_submitsAtTurn deadlines leaks bound turns
          firstTurnTiming reference owner) truthful moved
      have answeredMiddle := round_activationsAnswered deadlines leaks answered moved
      have freshMiddle := turnPolicy_round_freshPackets firstTurnTiming
        reference follows packets once moved
      exact ih middle middleTrace truthfulMiddle answeredMiddle freshMiddle.1 freshMiddle.2
        calledMiddle rest

end Vegas
