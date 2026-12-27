module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Setup
public import Vegas.Game.Ledger.CanonicalSlots
public import Vegas.Game.Ledger.TurnPolicy
public import Vegas.Source.Choice.DisclosureBehavioral
public import Vegas.Ledger.Client.RetainedResponses
public import Interaction.Policy.Recovery

@[expose] public section

/-! # Bounded turn-counted client policies

Completing a client by silence after its own off-policy responses preserves
its execution law. On histories consistent with the prescribed client, used
prepared slots remain canonical and the next response fits the finite raw
menu. Binding omission is silence; opaque admission and covered successful
bindings are submitted separately. Authentic openings are bounded independently
of their eventual public guard result.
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
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}
  (bounds : MessageBounds (compiledGraph setup deps))

/-- Turn-counted clients of unrestricted source profiles use bounded canonical
responses wherever their own previous responses follow the client. -/
theorem compiledTurnPolicy_canonical_of_slots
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
    (trace : ((bounds.rawMenu (ledgerTimeouts setup deps duration) leaks).protocol
      (ledgerInitialDistribution setup deps) horizon builder).Trace
      (some ⟨remaining, some who, execution⟩))
    (atTurn : OwnSubmissionsAtTurn (ledgerTimeouts setup deps duration) leaks execution who)
    (valid : CanonicalSlotsUsed (ledgerTimeouts setup deps duration) leaks execution who)
    (response : (ledgerApplication setup deps duration leaks).Action)
    (supported : response ∈ (compiledTurnPolicy setup deps duration leaks bound turns timing
      profile who (execution.logs who)
        (execution.observe (ledgerApplication setup deps duration leaks) who)).support) :
    response ∈ bounds.canonicalActions (ledgerTimeouts setup deps duration) leaks who
      (execution.logs who)
      (execution.observe (ledgerApplication setup deps duration leaks) who) := by
  cases sent : response.transmission with
  | none =>
      have silent : response = ⟨none⟩ := congrArg
        (fun transmission => (⟨transmission⟩ :
          (ledgerApplication setup deps duration leaks).Action)) sent
      rw [silent]
      exact bounds.silence_canonical (ledgerTimeouts setup deps duration) leaks who _ _
  | some material =>
      obtain ⟨event, choice, turn, unsent, fits, rfl⟩ :=
        compiledTurnPolicy_submission supported sent
      exact canonicalResponse_of_slots bounds covered initialCovered
        capacity who execution trace atTurn valid event (serial event) turn fits.withinDeadline
        unsent choice

abbrev ConsistentSlots (bound : (compiledGraph setup deps).EventId → Nat) (turns
  : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (execution : (ledgerApplication setup deps duration leaks).Execution) : Prop :=
  ∀ who, (compiledTurnPolicy setup deps duration leaks bound turns timing profile who).Consistent
      (execution.logs who) →
    OwnSubmissionsAtTurn
      (ledgerTimeouts setup deps duration) leaks execution who ∧
        CanonicalSlotsUsed (ledgerTimeouts setup deps duration) leaks execution who

theorem consistentSlots_transition
    (serial : (compiledGraph setup deps).ActorSerial)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
    (profile : BehavioralProfile setup.program)
    {horizon : Nat} {builder : (ledgerApplication setup deps duration leaks).Builder}
    (before after : (ledgerApplication setup deps duration leaks).ProtocolState)
    (prior :
        ((bounds.rawMenu (ledgerTimeouts setup deps duration) leaks).protocol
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
            change (compiledTurnPolicy setup deps duration leaks bound turns timing profile
              player).Consistent ((execution.respond app player
                ((joint player).getD ⟨none⟩)).logs player) at consistent
            rw [recalled, ReactiveApplication.Policy.consistent_snoc_iff] at consistent
            obtain ⟨atTurn, slots⟩ := valid player consistent.1
            have rawTrace := (bounds.rawMenu (ledgerTimeouts setup deps duration) leaks).toRawTrace
              (ledgerInitialDistribution setup deps) horizon builder prior
            refine ⟨?_, canonicalSlotsUsed_respond _ _ serial rawTrace
              (compiledTurnPolicy_submitsCanonically bound turns timing profile player)
              consistent.2 atTurn slots⟩
            intro entry present event submitted
            rw [recalled] at present
            rcases List.mem_append.mp present with old | fresh
            · exact atTurn entry old event submitted
            · obtain rfl := List.mem_singleton.mp fresh
              exact compiledTurnPolicy_submitsAtTurn setup leaks bound turns timing profile
                player _ _ _ consistent.2 event submitted
          · have recallEq := app.respond_recall_other execution who player same
              ((joint who).getD ⟨none⟩)
            change (compiledTurnPolicy setup deps duration leaks bound turns timing profile
              player).Consistent ((execution.respond app who ((joint who).getD ⟨none⟩)).logs
                player) at consistent
            rw [recallEq] at consistent
            obtain ⟨atTurn, slots⟩ := valid player consistent
            refine ⟨?_, canonicalSlotsUsed_respond_other (ledgerTimeouts setup deps duration)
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
              change (compiledTurnPolicy setup deps duration leaks bound turns timing profile
                player).Consistent (next.logs player) at consistent
              rw [recallEq] at consistent
              obtain ⟨atTurn, slots⟩ := valid player consistent
              refine ⟨?_, canonicalSlotsUsed_environment (ledgerTimeouts setup deps duration)
                leaks supported player slots⟩
              unfold Ledger.OwnSubmissionsAtTurn
              rw [recallEq]
              exact atTurn

/-- **Consistent clients keep canonical slots.** On every bounded raw history,
a player whose recorded responses all follow the turn-counted policy has
submitted only at its own turns, and its used prepared slots stay canonical,
whatever bounded responses the other players gave. -/
theorem compiledTurnPolicy_consistent_slots
    (serial : (compiledGraph setup deps).ActorSerial)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
    (profile : BehavioralProfile setup.program)
    {horizon : Nat} {builder : (ledgerApplication setup deps duration leaks).Builder} :
    ∀ {state}
        (_trace :
            ((bounds.rawMenu (ledgerTimeouts setup deps duration) leaks).protocol
            (ledgerInitialDistribution setup deps) horizon builder).Trace state),
        ReactiveApplication.runInvariant
        (fun execution => ∀ who,
            (compiledTurnPolicy setup deps duration leaks bound turns timing profile who).Consistent
            (execution.logs who) → OwnSubmissionsAtTurn
              (ledgerTimeouts setup deps duration) leaks execution who ∧
            CanonicalSlotsUsed (ledgerTimeouts setup deps duration) leaks execution who) state
  | _, .start => trivial
  | _, .extend prior joint _ reached =>
      consistentSlots_transition bounds serial bound turns
        timing profile
        _ _ prior joint
        (compiledTurnPolicy_consistent_slots serial bound turns
          timing profile prior) reached

/-- **The client policies are bounded raw responses.** For every source
profile, including failed binding choices, each player's client policy is
admissible in the bounded raw response menu under every builder: where its
own recorded responses all follow the turn-counted policy, its canonical
decisions fit the bounds; elsewhere it is silent. -/
theorem compiledClient_raw_admissible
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
    (bounds.rawMenu (ledgerTimeouts setup deps duration) leaks).Admissible
      (ledgerInitialDistribution setup deps) horizon builder who
      (compiledClient setup deps duration leaks bound turns timing profile who) := by
  intro control trace active response supported
  by_cases consistent : (turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who).Consistent (control.execution.logs who)
  · rw [compiledClient, Ledger.clientPolicy,
      ReactiveApplication.Policy.recover_eq _ _ _ _ consistent]
      at supported
    obtain ⟨atTurn, slots⟩ := compiledTurnPolicy_consistent_slots bounds serial bound turns
      timing profile trace who consistent
    have actorTrace : ((bounds.rawMenu (ledgerTimeouts setup deps duration) leaks).protocol
        (ledgerInitialDistribution setup deps) horizon builder).Trace
        (some ⟨control.remaining, some who, control.execution⟩) := by
      simpa only [← active] using trace
    have member := compiledTurnPolicy_canonical_of_slots serial bounds covered initialCovered
      capacity bound turns timing profile who control.execution actorTrace atTurn slots response
      supported
    have effective := bounds.canonicalActions_effective (ledgerTimeouts setup deps duration) leaks
      who _ _ member
    obtain ⟨original, allowed, normal⟩ :=
      ((reactiveNormalization (ledgerTimeouts setup deps duration)) leaks).menu_mem
        (bounds.rawMenu (ledgerTimeouts setup deps duration) leaks) who _ _ response |>.mp
          effective
    rw [← normal]
    exact bounds.rawMenu_closed (ledgerTimeouts setup deps duration) leaks who _ _ original allowed
  · rw [compiledClient, Ledger.clientPolicy,
      ReactiveApplication.Policy.recover_eq_recovery _ _ _ _ consistent] at supported
    exact canonicalMenu_in_raw bounds who _ _
      (bounds.silent_canonical (ledgerTimeouts setup deps duration) leaks who _ _ response
          supported)

end Menu

namespace LedgerSetup

variable [Fintype Player] (ledger : LedgerSetup Player L)
  (admission : CommitmentInterface ledger.setup.program)

/-- **The bounded raw menu admits every profile's clients.** For every turn
timing and every source profile, each player's client policy is admissible in
the bounded raw response menu. -/
theorem rawMenu_admits {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) (who : Player) :
    ledger.rawMenu.Admissible
      (ledgerInitialDistribution ledger.setup ledger.setup.informationDependencies)
        ledger.horizon
      ledger.builder who
      (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks ledger.bound turns timing
        (normalizeDisclosureProfile ledger.setup.program (ledger.setup.decodeBehavioralProfile
          admission source)) who) :=
  compiledClient_raw_admissible ledger.bounds
    (toInformationGraph_barrierOrdered ledger.setup.program).revealRelaxedOrdered.actorSerial
    ledger.values ledger.initialValues ledger.capacity ledger.bound turns timing _
    ledger.horizon ledger.builder who

end LedgerSetup

end Vegas
