module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Setup
public import Vegas.Game.Ledger.CanonicalSlots
public import Vegas.Game.Ledger.TurnPolicy
public import Vegas.Source.Choice.AttemptBehavioral
public import Vegas.Ledger.Client.RetainedResponses

@[expose] public section

/-! # The bounded raw menu admits the clients

As long as a player has followed its client, the prepared slots that it has used are canonical, and
its next response fits the finite raw menu. After a mistake of its own it may have used up its
slots, and then nothing is claimed. This is enough for play from the start
(`Interaction.ReactiveApplication.ResponseMenu.AdmitsPlay`). To omit a binding is to be silent. A
binding that hides its value, a covered successful binding, and an opening are packets, whatever the
guards say about them.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability
open Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Menu

variable [Fintype Player]

variable {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps))}
  (bounds : MessageBounds (compiledGraph setup deps))

/-- Turn-counted clients of unrestricted source profiles use bounded canonical
responses wherever their own previous responses follow the client. -/
theorem compiledClient_canonical_of_slots
    (serial : (compiledGraph setup deps).ActorSerial)
    (bounds : MessageBounds (compiledGraph setup deps)) (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (ledgerInitialDistribution setup deps).support,
      bounds.CandidateValues state)
    (capacity : (compiledGraph setup deps).order.eventCount ≤ bounds.candidateCount)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) {horizon remaining : Nat}
    {builder : (ledgerApplication setup deps duration leaks).Builder}
    (execution : (ledgerApplication setup deps duration leaks).Execution)
    (trace : ((bounds.rawMenu (ledgerDeadlines setup deps duration) leaks).protocol
      (ledgerInitialDistribution setup deps) horizon builder).Trace
      (some ⟨remaining, some who, execution⟩))
    (atTurn : OwnSubmissionsAtTurn (ledgerDeadlines setup deps duration) leaks execution who)
    (valid : CanonicalSlotsUsed (ledgerDeadlines setup deps duration) leaks execution who)
    (response : (ledgerApplication setup deps duration leaks).Action)
    (supported : response ∈ (compiledClient setup deps duration leaks bound turns timing
      profile who (execution.logs who)
        (execution.observe (ledgerApplication setup deps duration leaks) who)).support) :
    response ∈ bounds.canonicalActions (ledgerDeadlines setup deps duration) leaks who
      (execution.logs who)
      (execution.observe (ledgerApplication setup deps duration leaks) who) := by
  cases sent : response.transmission with
  | none =>
      have silent : response = ⟨none⟩ := congrArg
        (fun transmission => (⟨transmission⟩ :
          (ledgerApplication setup deps duration leaks).Action)) sent
      rw [silent]
      exact bounds.silence_canonical (ledgerDeadlines setup deps duration) leaks who _ _
  | some material =>
      obtain ⟨event, choice, turn, unsent, fits, rfl⟩ :=
        compiledClient_submission supported sent
      exact canonicalResponse_of_slots bounds covered initialCovered
        capacity who execution trace atTurn valid event (serial event) turn fits.withinDeadline
        unsent choice

abbrev ConsistentSlots (bound : (compiledGraph setup deps).EventId → Nat) (turns
  : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (execution : (ledgerApplication setup deps duration leaks).Execution) : Prop :=
  ∀ who, (compiledClient setup deps duration leaks bound turns timing profile who).Consistent
      (execution.logs who) →
    OwnSubmissionsAtTurn
      (ledgerDeadlines setup deps duration) leaks execution who ∧
        CanonicalSlotsUsed (ledgerDeadlines setup deps duration) leaks execution who

theorem consistentSlots_transition
    (serial : (compiledGraph setup deps).ActorSerial)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
    (profile : BehavioralProfile setup.program)
    {horizon : Nat} {builder : (ledgerApplication setup deps duration leaks).Builder}
    (before after : (ledgerApplication setup deps duration leaks).ProtocolState)
    (prior :
        ((bounds.rawMenu (ledgerDeadlines setup deps duration) leaks).protocol
        (ledgerInitialDistribution setup deps) horizon builder).Trace before)
    (joint : Player → Option (ledgerApplication setup deps duration leaks).Action)
    (valid : ReactiveApplication.runInvariant
      (ConsistentSlots bound turns timing profile) before)
    (reached : after ∈
        ((ledgerApplication setup deps duration leaks).transition
          (ledgerInitialDistribution setup deps)
        horizon builder before joint).support) :
    ReactiveApplication.runInvariant (ConsistentSlots bound turns timing profile)
      after := by
  let app := ledgerApplication setup deps duration leaks
  cases before with
  | none =>
      obtain ⟨state, _, rfl⟩ := PMF.support_map .. ▸ reached
      intro who _
      exact ⟨fun entry member => (by cases member), fun serial used => (by cases used)⟩
  | some control =>
      rcases control with ⟨remaining, actor, execution⟩
      cases actor with
      | some who =>
          cases (PMF.mem_support_pure_iff _ _).mp reached
          intro player consistent
          by_cases same : player = who
          · subst same
            obtain ⟨emitted, recalled, _⟩ := respond_recall_self _ leaks execution player
              ((joint player).getD ⟨none⟩)
            change (compiledClient setup deps duration leaks bound turns timing profile
              player).Consistent ((execution.respond app player
                ((joint player).getD ⟨none⟩)).logs player) at consistent
            rw [recalled, ReactiveApplication.Policy.consistent_snoc_iff] at consistent
            obtain ⟨atTurn, slots⟩ := valid player consistent.1
            have rawTrace := (bounds.rawMenu (ledgerDeadlines setup deps duration) leaks).toRawTrace
              (ledgerInitialDistribution setup deps) horizon builder prior
            refine ⟨?_, canonicalSlotsUsed_respond _ _ serial rawTrace
              (compiledClient_submitsCanonically bound turns timing profile player)
              consistent.2 atTurn slots⟩
            intro entry present event submitted
            rw [recalled] at present
            rcases List.mem_append.mp present with old | fresh
            · exact atTurn entry old event submitted
            · obtain rfl := List.mem_singleton.mp fresh
              exact compiledClient_submitsAtTurn setup leaks bound turns timing profile
                player _ _ _ consistent.2 event submitted
          · have recallEq := app.respond_recall_other execution who player same
              ((joint who).getD ⟨none⟩)
            change (compiledClient setup deps duration leaks bound turns timing profile
              player).Consistent ((execution.respond app who ((joint who).getD ⟨none⟩)).logs
                player) at consistent
            rw [recallEq] at consistent
            obtain ⟨atTurn, slots⟩ := valid player consistent
            refine ⟨?_, canonicalSlotsUsed_respond_other (ledgerDeadlines setup deps duration)
              leaks execution same _ slots⟩
            unfold Ledger.OwnSubmissionsAtTurn
            rw [recallEq]
            exact atTurn
      | none =>
          cases remaining with
          | zero =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              exact valid
          | succ remaining =>
              obtain ⟨command, _, moved⟩ :=
                Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
              obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
              intro player consistent
              have recallEq := app.environmentStep_recall execution next command supported
              change (compiledClient setup deps duration leaks bound turns timing profile
                player).Consistent (next.logs player) at consistent
              rw [recallEq] at consistent
              obtain ⟨atTurn, slots⟩ := valid player consistent
              refine ⟨?_, canonicalSlotsUsed_environment (ledgerDeadlines setup deps duration)
                leaks supported player slots⟩
              unfold Ledger.OwnSubmissionsAtTurn
              rw [recallEq]
              exact atTurn

/-- **Consistent clients keep canonical slots.** On every bounded raw history,
a player whose recorded responses all follow the turn-counted policy has
submitted only at its own turns, and its used prepared slots stay canonical,
whatever bounded responses the other players gave. -/
theorem compiledClient_consistent_slots
    (serial : (compiledGraph setup deps).ActorSerial)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
    (profile : BehavioralProfile setup.program)
    {horizon : Nat} {builder : (ledgerApplication setup deps duration leaks).Builder} :
    ∀ {state}
        (_trace :
            ((bounds.rawMenu (ledgerDeadlines setup deps duration) leaks).protocol
            (ledgerInitialDistribution setup deps) horizon builder).Trace state),
        ReactiveApplication.runInvariant
        (fun execution => ∀ who,
            (compiledClient setup deps duration leaks bound turns timing profile who).Consistent
            (execution.logs who) → OwnSubmissionsAtTurn
              (ledgerDeadlines setup deps duration) leaks execution who ∧
            CanonicalSlotsUsed (ledgerDeadlines setup deps duration) leaks execution who) state
  | _, .start => trivial
  | _, .extend prior joint _ reached =>
      consistentSlots_transition bounds serial bound turns
        timing profile
        _ _ prior joint
        (compiledClient_consistent_slots serial bound turns
          timing profile prior) reached

/-- **The bounded raw menu admits what a client sends**, as long as the player has followed the
client. This holds for every source profile, also for failed binding choices, and for every
builder. -/
theorem rawMenu_admits_compiledClient
    (serial : (compiledGraph setup deps).ActorSerial)
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (ledgerInitialDistribution setup deps).support,
      bounds.CandidateValues state)
    (capacity : (compiledGraph setup deps).order.eventCount ≤ bounds.candidateCount)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (horizon : Nat) (builder : (ledgerApplication setup deps duration leaks).Builder)
    (who : Player) :
    (bounds.rawMenu (ledgerDeadlines setup deps duration) leaks).AdmitsPlay
      (ledgerInitialDistribution setup deps) horizon builder who
      (compiledClient setup deps duration leaks bound turns timing profile who) := by
  intro control trace active consistent response supported
  obtain ⟨atTurn, slots⟩ := compiledClient_consistent_slots bounds serial bound turns
    timing profile trace who consistent
  have actorTrace : ((bounds.rawMenu (ledgerDeadlines setup deps duration) leaks).protocol
      (ledgerInitialDistribution setup deps) horizon builder).Trace
      (some ⟨control.remaining, some who, control.execution⟩) := by
    simpa only [← active] using trace
  exact canonicalMenu_in_raw bounds who _ _
    (compiledClient_canonical_of_slots serial bounds covered initialCovered capacity bound turns
      timing profile who control.execution actorTrace atTurn slots response supported)

end Menu

namespace LedgerSetup

variable [Fintype Player] (ledger : LedgerSetup Player L)
  (admission : AdmissionRules ledger.setup.program)

/-- **The bounded raw menu admits every profile's clients**, for every turn timing. -/
theorem rawMenu_admits {turns : Nat}
    (timing : TurnTiming ledger.setup.programOrderGraph turns) :
    ledger.AdmitsClients admission ledger.rawMenu timing := fun _ who =>
  rawMenu_admits_compiledClient ledger.bounds
    (toProgramOrderGraph_barrierOrdered ledger.setup.program).revealRelaxedOrdered.actorSerial
    ledger.values ledger.initialValues ledger.capacity ledger.bound turns timing _
    ledger.horizon ledger.builder who

end LedgerSetup

end Vegas
