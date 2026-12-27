module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.AsyncServiceSpec
public import Vegas.Game.SourceServiceCanonicalSlots
public import Vegas.Game.SourceServiceTurnPolicy
public import Vegas.Source.DisclosureBehavioral
public import Vegas.Pending.RetainedResponses
public import Interaction.ReactiveRecovery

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
open Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Menu

variable [Fintype Player]

variable {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}
  (bounds : MessageBounds (serviceGraph setup deps))

/-- Turn-counted clients of unrestricted source profiles use bounded canonical
responses wherever their own previous responses follow the client. -/
theorem sourceServiceTurnPolicy_canonical_of_slots
    (serial : (serviceGraph setup deps).ActorSerial)
    (bounds : MessageBounds (serviceGraph setup deps)) (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (serviceInitialDistribution setup deps).support,
      bounds.CandidateValues state)
    (capacity : (serviceGraph setup deps).order.eventCount ≤ bounds.candidateCount)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) {horizon remaining : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (trace : ((bounds.rawMenu (serviceTimeouts setup deps duration) leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace
      (some ⟨remaining, some who, execution⟩))
    (atTurn : OwnSubmissionsAtTurn (serviceTimeouts setup deps duration) leaks execution who)
    (valid : CanonicalSlotsUsed (serviceTimeouts setup deps duration) leaks execution who)
    (response : (serviceApplication setup deps duration leaks).Action)
    (supported : response ∈ (serviceTurnPolicy setup deps duration leaks bound turns timing
      profile who (execution.logs who)
        (execution.observe (serviceApplication setup deps duration leaks) who)).support) :
    response ∈ bounds.canonicalActions (serviceTimeouts setup deps duration) leaks who
      (execution.logs who)
      (execution.observe (serviceApplication setup deps duration leaks) who) := by
  cases sent : response.transmission with
  | none =>
      have silent : response = ⟨none⟩ := congrArg
        (fun transmission => (⟨transmission⟩ :
          (serviceApplication setup deps duration leaks).Action)) sent
      rw [silent]
      exact bounds.silence_canonical (serviceTimeouts setup deps duration) leaks who _ _
  | some material =>
      obtain ⟨event, choice, turn, unsent, fits, rfl⟩ :=
        sourceServiceTurnPolicy_submission supported sent
      exact canonicalServiceDecision_of_slots bounds covered initialCovered
        capacity who execution trace atTurn valid event (serial event) turn fits.withinDeadline
        unsent choice

abbrev ConsistentSlots (bound : (serviceGraph setup deps).EventId → Nat) (turns
  : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (execution : (serviceApplication setup deps duration leaks).Execution) : Prop :=
  ∀ who, (serviceTurnPolicy setup deps duration leaks bound turns timing profile who).Consistent
      (execution.logs who) →
    OwnSubmissionsAtTurn
      (serviceTimeouts setup deps duration) leaks execution who ∧
        CanonicalSlotsUsed (serviceTimeouts setup deps duration) leaks execution who

theorem consistentSlots_transition
    (serial : (serviceGraph setup deps).ActorSerial)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
    (profile : BehavioralProfile setup.program)
    {horizon : Nat} {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    (before after : (serviceApplication setup deps duration leaks).ProtocolState)
    (prior :
        ((bounds.rawMenu (serviceTimeouts setup deps duration) leaks).protocol
        (serviceInitialDistribution setup deps) horizon scheduler).Trace before)
    (joint : Player → Option (serviceApplication setup deps duration leaks).Action)
    (valid : ReactiveApplication.serviceInvariant
      (ConsistentSlots bound turns timing profile) before)
    (reached : after ∈
        ((serviceApplication setup deps duration leaks).transition
          (serviceInitialDistribution setup deps)
        horizon scheduler before joint).support) :
    ReactiveApplication.serviceInvariant (ConsistentSlots bound turns timing profile)
      after := by
  let app := serviceApplication setup deps duration leaks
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
            change (serviceTurnPolicy setup deps duration leaks bound turns timing profile
              player).Consistent ((execution.respond app player
                ((joint player).getD ⟨none⟩)).logs player) at consistent
            rw [recalled, ReactiveApplication.Policy.consistent_snoc_iff] at consistent
            obtain ⟨atTurn, slots⟩ := valid player consistent.1
            have rawTrace := (bounds.rawMenu (serviceTimeouts setup deps duration) leaks).toRawTrace
              (serviceInitialDistribution setup deps) horizon scheduler prior
            refine ⟨?_, canonicalSlotsUsed_respond _ _ serial rawTrace
              (serviceTurnPolicy_submitsCanonically bound turns timing profile player)
              consistent.2 atTurn slots⟩
            intro entry present event submitted
            rw [recalled] at present
            rcases List.mem_append.mp present with old | fresh
            · exact atTurn entry old event submitted
            · obtain rfl := List.mem_singleton.mp fresh
              exact sourceServiceTurnPolicy_submitsAtTurn setup leaks bound turns timing profile
                player _ _ _ consistent.2 event submitted
          · have recallEq := app.respond_recall_other execution who player same
              ((joint who).getD ⟨none⟩)
            change (serviceTurnPolicy setup deps duration leaks bound turns timing profile
              player).Consistent ((execution.respond app who ((joint who).getD ⟨none⟩)).logs
                player) at consistent
            rw [recallEq] at consistent
            obtain ⟨atTurn, slots⟩ := valid player consistent
            refine ⟨?_, canonicalSlotsUsed_respond_other (serviceTimeouts setup deps duration)
              leaks execution same _ slots⟩
            unfold EventGraphRuntime.OwnSubmissionsAtTurn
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
              change (serviceTurnPolicy setup deps duration leaks bound turns timing profile
                player).Consistent (next.logs player) at consistent
              rw [recallEq] at consistent
              obtain ⟨atTurn, slots⟩ := valid player consistent
              refine ⟨?_, canonicalSlotsUsed_environment (serviceTimeouts setup deps duration)
                leaks supported player slots⟩
              unfold EventGraphRuntime.OwnSubmissionsAtTurn
              rw [recallEq]
              exact atTurn

/-- **Consistent clients keep canonical slots.** On every bounded raw history,
a player whose recorded responses all follow the turn-counted policy has
submitted only at its own turns, and its used prepared slots stay canonical,
whatever bounded responses the other players gave. -/
theorem sourceServiceTurnPolicy_consistent_slots
    (serial : (serviceGraph setup deps).ActorSerial)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
    (profile : BehavioralProfile setup.program)
    {horizon : Nat} {scheduler : (serviceApplication setup deps duration leaks).Scheduler} :
    ∀ {state}
        (_trace :
            ((bounds.rawMenu (serviceTimeouts setup deps duration) leaks).protocol
            (serviceInitialDistribution setup deps) horizon scheduler).Trace state),
        ReactiveApplication.serviceInvariant
        (fun execution => ∀ who,
            (serviceTurnPolicy setup deps duration leaks bound turns timing profile who).Consistent
            (execution.logs who) → OwnSubmissionsAtTurn
              (serviceTimeouts setup deps duration) leaks execution who ∧
            CanonicalSlotsUsed (serviceTimeouts setup deps duration) leaks execution who) state
  | _, .start => trivial
  | _, .extend prior joint _ reached =>
      consistentSlots_transition bounds serial bound turns
        timing profile
        _ _ prior joint
        (sourceServiceTurnPolicy_consistent_slots serial bound turns
          timing profile prior) reached

/-- **The client policies are bounded raw responses.** For every source
profile, including failed binding choices, each player's client policy is
admissible in the bounded raw response menu under every scheduler: where its
own recorded responses all follow the turn-counted policy, its canonical
decisions fit the bounds; elsewhere it is silent. -/
theorem sourceServiceClientPolicy_raw_admissible
    (serial : (serviceGraph setup deps).ActorSerial)
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (serviceInitialDistribution setup deps).support,
      bounds.CandidateValues state)
    (capacity : (serviceGraph setup deps).order.eventCount ≤ bounds.candidateCount)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (horizon : Nat) (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (who : Player) :
    (bounds.rawMenu (serviceTimeouts setup deps duration) leaks).Admissible
      (serviceInitialDistribution setup deps) horizon scheduler who
      (serviceClientPolicy setup deps duration leaks bound turns timing profile who) := by
  intro control trace active response supported
  by_cases consistent : (turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who).Consistent (control.execution.logs who)
  · rw [serviceClientPolicy, EventGraphRuntime.clientPolicy,
      ReactiveApplication.Policy.recover_eq _ _ _ _ consistent]
      at supported
    obtain ⟨atTurn, slots⟩ := sourceServiceTurnPolicy_consistent_slots bounds serial bound turns
      timing profile trace who consistent
    have actorTrace : ((bounds.rawMenu (serviceTimeouts setup deps duration) leaks).protocol
        (serviceInitialDistribution setup deps) horizon scheduler).Trace
        (some ⟨control.remaining, some who, control.execution⟩) := by
      simpa only [← active] using trace
    have member := sourceServiceTurnPolicy_canonical_of_slots serial bounds covered initialCovered
      capacity bound turns timing profile who control.execution actorTrace atTurn slots response
      supported
    have effective := bounds.canonicalActions_effective (serviceTimeouts setup deps duration) leaks
      who _ _ member
    obtain ⟨original, allowed, normal⟩ :=
      ((reactiveNormalization (serviceTimeouts setup deps duration)) leaks).menu_mem
        (bounds.rawMenu (serviceTimeouts setup deps duration) leaks) who _ _ response |>.mp
          effective
    rw [← normal]
    exact bounds.rawMenu_closed (serviceTimeouts setup deps duration) leaks who _ _ original allowed
  · rw [serviceClientPolicy, EventGraphRuntime.clientPolicy,
      ReactiveApplication.Policy.recover_eq_recovery _ _ _ _ consistent] at supported
    exact canonicalMenu_in_raw bounds who _ _
      (bounds.silent_canonical (serviceTimeouts setup deps duration) leaks who _ _ response
          supported)

end Menu

namespace AsyncServiceSpec

variable [Fintype Player] (service : AsyncServiceSpec Player L)
  (admission : CommitmentInterface service.setup.program)

/-- **The bounded raw menu admits every profile's clients.** For every turn
timing and every source profile, each player's client policy is admissible in
the bounded raw response menu. -/
theorem rawMenu_admits {turns : Nat}
    (timing : TurnTiming service.setup.informationGraph turns)
    (source : Profile (service.sourceModel admission).behavioralSignature) (who : Player) :
    service.rawMenu.Admissible
      (serviceInitialDistribution service.setup service.setup.informationDependencies)
        service.horizon
      service.scheduler who
      (serviceClientPolicy service.setup service.setup.informationDependencies service.duration
        service.leaks service.bound turns timing
        (normalizeDisclosureProfile service.setup.program (service.setup.decodeBehavioralProfile
          admission source)) who) :=
  sourceServiceClientPolicy_raw_admissible service.bounds
    (toInformationGraph_barrierOrdered service.setup.program).revealRelaxedOrdered.actorSerial
    service.values service.initialValues service.capacity service.bound turns timing _
    service.horizon service.scheduler who

end AsyncServiceSpec

end Vegas
