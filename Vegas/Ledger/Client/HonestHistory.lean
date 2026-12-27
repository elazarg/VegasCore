module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.OwnFreshPackets
public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Response.ActivationRecall
public import Interaction.Trace.RawRoundTrace
public import Interaction.Trace.Stopping

@[expose] public section

/-! # Histories in which some players followed the rules

`Vegas.HonestHistory` says that an execution lies between two rounds and that the players in a
given set have so far submitted as the clients of a profile do. It does not say which profile they
played, so an argument may replace that profile in the middle of a run.
-/

noncomputable section

namespace Vegas

open EventGraph Ledger Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- So far the player has submitted only at its turns, has used its commitment slots in order, and
has sent one packet for each event, early enough to be included in time. -/
structure HonestSubmissions (bound : graph.EventId → Nat) (execution : (app).Execution)
    (who : Player) : Prop where
  atTurn : OwnSubmissionsAtTurn deadlines leaks execution who
  slots : CanonicalSlotsUsed deadlines leaks execution who
  packets : OwnFreshPackets bound execution who
  once : OnePacketPerEvent execution who

/-- An execution between two rounds in which the `honest` players have followed the rules. -/
structure HonestHistory (inputs : PMF graph.Inputs) (horizon : Nat) (builder : (app).Builder)
    (bound : graph.EventId → Nat) (honest : Player → Prop) (execution : (app).Execution) :
    Prop where
  trace : Nonempty (((app).protocol (inputs.map State.initial) horizon builder).Trace
    (some ⟨horizon - execution.environmentRecall.length, none, execution⟩))
  bounded : execution.environmentRecall.length ≤ horizon
  answered : ActivationsAnswered deadlines leaks execution
  submissions : ∀ owner, honest owner → HonestSubmissions bound execution owner

namespace HonestHistory

variable {horizon turns : Nat} {builder : (reactiveApplication deadlines leaks).Builder}
  {bound : graph.EventId → Nat} {honest : Player → Prop}
  {players : Player → (reactiveApplication deadlines leaks).Policy}
  {reference : graph.BehavioralProfile}
  {execution next : (reactiveApplication deadlines leaks).Execution}

/-- Playing any profile of the graph from the start gives such a history. -/
theorem of_roundsFrom (serial : graph.ActorSerial)
    (follows : ∀ owner, honest owner →
      players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference owner)
    (supported : execution ∈ ((app).roundsFrom (inputs.map State.initial) builder players
      execution.environmentRecall.length).support)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    HonestHistory inputs horizon builder bound honest execution where
  trace := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon builder players
    execution.environmentRecall.length bounded execution supported
  bounded := bounded
  answered := roundsFrom_activationsAnswered _ execution supported
  submissions owner member :=
    have slots := canonicalSlots_roundsFrom deadlines leaks inputs serial builder players owner
      firstTurnTiming reference (follows owner member) _ execution supported
    have fresh := turnPolicy_freshPackets builder players owner firstTurnTiming reference
      (follows owner member) _ execution supported
    ⟨slots.1, slots.2, fresh.1, fresh.2⟩

/-- One more round of any profile keeps the history honest. -/
theorem round (serial : graph.ActorSerial)
    (history : HonestHistory inputs horizon builder bound honest execution)
    (within : execution.environmentRecall.length < horizon)
    (follows : ∀ owner, honest owner →
      players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference owner)
    (reached : next ∈ ((app).round builder players execution).support) :
    HonestHistory inputs horizon builder bound honest next := by
  obtain ⟨trace⟩ := history.trace
  have length := (app).round_environmentRecall_length builder _ execution next reached
  obtain ⟨remaining, counted⟩ : ∃ remaining, horizon - execution.environmentRecall.length =
      remaining + 1 := ⟨horizon - execution.environmentRecall.length - 1, by omega⟩
  rw [counted] at trace
  refine ⟨?_, by omega, round_activationsAnswered deadlines leaks history.answered reached,
    fun owner member => ?_⟩
  · rw [length, show horizon - (execution.environmentRecall.length + 1) = remaining by omega]
    exact (app).raw_trace_round (inputs.map State.initial) horizon builder _ remaining execution
      next trace reached
  · have before := history.submissions owner member
    have slots := canonicalSlots_round deadlines leaks serial
      (follows owner member ▸ turnPolicy_submitsCanonically deadlines leaks bound turns
        firstTurnTiming reference owner)
      (follows owner member ▸ turnPolicy_submitsAtTurn deadlines leaks bound turns firstTurnTiming
        reference owner) trace before.atTurn before.slots reached
    have fresh := turnPolicy_round_freshPackets firstTurnTiming reference (follows owner member)
      before.packets before.once reached
    exact ⟨slots.1, slots.2, fresh.1, fresh.2⟩

/-- Rounds of any profile keep the history honest. -/
theorem leads (serial : graph.ActorSerial)
    (history : HonestHistory inputs horizon builder bound honest execution)
    (follows : ∀ owner, honest owner →
      players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference owner)
    (advanced : (app).Leads builder players horizon execution next) :
    HonestHistory inputs horizon builder bound honest next := by
  obtain ⟨within, count, reached⟩ := advanced
  induction count generalizing execution with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact history
  | succ count ih =>
      obtain ⟨middle, moved, rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      have first := (app).round_environmentRecall_length builder players execution middle moved
      have later := (app).runRounds_environmentRecall_length builder players count middle next rest
      exact ih (history.round serial (by omega) follows moved) rest

theorem reachable (history : HonestHistory inputs horizon builder bound honest execution) :
    ∃ seed, execution.application.config.Reachable seed := by
  obtain ⟨trace⟩ := history.trace
  obtain ⟨seed, _, valid⟩ := reactive_history_invariant deadlines leaks inputs horizon builder trace
  exact ⟨seed, valid.reachable⟩

/-- A player that never had its turn for an event has not submitted for it. -/
theorem eventRecorded_eq_false
    (history : HonestHistory inputs horizon builder bound honest execution) {owner : Player}
    (member : honest owner) {event : graph.EventId}
    (untouched : ∀ entry ∈ execution.logs owner,
      ¬ entry.beforeView.application.publicView.EventReady event) :
    eventRecorded deadlines leaks (execution.logs owner) event = false := by
  by_contra recorded
  obtain ⟨entry, remembered, submitted⟩ := (eventRecorded_iff deadlines leaks _ event).mp
    (Bool.eq_true_of_not_eq_false recorded)
  exact untouched entry remembered (entry.beforeView.application.publicView.ownTurn?_spec owner
    event ((history.submissions owner member).atTurn entry remembered event submitted)).1

end HonestHistory

end Vegas
