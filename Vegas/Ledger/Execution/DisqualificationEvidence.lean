module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.FailureEvidence

@[expose] public section

/-! # Native disqualification provenance

The set of disqualified players comes from the graph public record. Inherited disqualifications
account for a saved source frontier; every later disqualification has an owned public failure
witness. Native admission, chance, expiry and automatic service preserve this same invariant.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

section

open EventGraph Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Exact public failure provenance relative to an inherited source frontier. -/
structure DisqualificationEvidence (low : Nat) (inherited : Finset Player)
    (state : State graph) : Prop where
  receipts : state.ReceiptsComplete
  below : ∀ event : graph.EventId, event.val < low → event ∈ state.config.cut.completed
  disqualified : ∀ owner, owner ∈ state.config.disqualified ↔ owner ∈ inherited ∨
    ∃ event : graph.EventId, low ≤ event.val ∧ graph.actor? event = some owner ∧
      state.PublicFailure event

namespace DisqualificationEvidence

variable {low : Nat} {inherited : Finset Player} {state : State graph}

private theorem advance (valid : DisqualificationEvidence low inherited state)
    (next : State graph) (step : CompletionStep state next)
    (newEvidence : ∀ event, event ∉ state.config.cut.completed →
      next.PublicFailure event → ∀ owner, graph.actor? event = some owner →
        owner ∈ next.config.disqualified)
    (newMembers : ∀ owner ∈ next.config.disqualified, owner ∈ state.config.disqualified ∨
      ∃ event, low ≤ event.val ∧ graph.actor? event = some owner ∧ next.PublicFailure event) :
    DisqualificationEvidence low inherited next := by
  refine ⟨valid.receipts.step step, ?_, fun owner => ⟨?_, ?_⟩⟩
  · intro event lower
    exact step.completed_mono (valid.below event lower)
  · intro member
    rcases newMembers owner member with previous | witness
    · rcases (valid.disqualified owner).mp previous with inheritedOwner |
        ⟨query, lower, acting, failed⟩
      · exact Or.inl inheritedOwner
      · exact Or.inr ⟨query, lower, acting,
          (step.publicFailure_iff_of_completed failed.completed).mpr failed⟩
    · exact Or.inr witness
  · rintro (inheritedOwner | ⟨query, lower, acting, failed⟩)
    · exact step.disqualified_mono ((valid.disqualified owner).mpr (Or.inl inheritedOwner))
    · by_cases completed : query ∈ state.config.cut.completed
      · apply step.disqualified_mono
        exact (valid.disqualified owner).mpr (Or.inr ⟨query, lower, acting,
          (step.publicFailure_iff_of_completed completed).mp failed⟩)
      · exact newEvidence query completed failed owner acting

open Classical in
private theorem advance_owned (valid : DisqualificationEvidence low inherited state)
    (next : State graph) (step : CompletionStep state next) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (action : graph.Action event)
    (supported : next.config ∈ (state.config.step event ready action).support)
    (owner : Player) (acting : graph.actor? event = some owner)
    (disqualifications : next.config.disqualified =
      if next.PublicFailure event then insert owner state.config.disqualified
        else state.config.disqualified) : DisqualificationEvidence low inherited next := by
  classical
  apply valid.advance next step ?_ ?_
  · intro query unfinished failed who owned
    have same := State.completed_event_eq_of_step supported unfinished failed.completed
    subst query
    have ownerEq : owner = who := Option.some.inj (acting.symm.trans owned)
    cases ownerEq
    rw [disqualifications, ite_eq_left failed]
    exact Finset.mem_insert_self _ _
  · intro who member
    rw [disqualifications] at member
    by_cases failed : next.PublicFailure event
    · rw [ite_eq_left failed, Finset.mem_insert] at member
      rcases member with rfl | prior
      · right
        refine ⟨event, ?_, acting, failed⟩
        by_contra lower
        exact ready.1 (valid.below event (by omega))
      · exact Or.inl prior
    · exact Or.inl (by simpa only [ite_eq_right failed] using member)

private theorem publication_completion_failure (state : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (owner : Player) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks)
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (disclose : Bool) (result : PublicationResult (L.Val payload)) :
    (state.complete event ready (cast (congrArg EventField.Action outputEq.symm) disclose)
      (cast (congrArg EventField.Value outputEq.symm) result)).PublicFailure event ↔
        result.isFailure = true := by
  cases result <;>
    simp [State.PublicFailure, PublicView.missedBinding, outputEq, State.publicationFailed,
      node, State.complete, Config.complete, PublicationResult.isFailure]

/-- Accepted bindings remain opaque admissions; accepted publication failure records its owner. -/
theorem handle (valid : DisqualificationEvidence low inherited state)
    (timeouts : EventTimeouts graph) (message : Message Player (Payload graph))
    (next : State graph) (accepted : EventGraphRuntime.handle timeouts state message = some next) :
    DisqualificationEvidence low inherited next := by
  classical
  have footprint := completionStep_handle timeouts state next message accepted
  obtain ⟨event, named, ready, action, supported⟩ :=
    handle_config_mem_step timeouts state next message accepted
  rcases message with ⟨id, packet⟩
  cases packet with
  | malformed raw => simp [EventGraphRuntime.handle] at accepted
  | commitment actual candidate =>
      have same : actual = event := Option.some.inj named
      subst event
      obtain ⟨_active, _ready, _timely, owner, payload, outputEq, codeEq, node, _sender,
        _handleOwner, _vacant, _unused, nextEq⟩ :=
        (handle_commitment_iff timeouts state next id actual candidate).mp accepted
      have acting : graph.actor? actual = some owner :=
        (EventCode.actor_cast outputEq (graph.nodes actual)).symm.trans
          (congrArg EventCode.actor codeEq)
      have noFailure : ¬ next.PublicFailure actual := by
        rintro (missed | publication)
        · have receipt : next.publicView.accepted (.inr actual) = some candidate := by
            rw [nextEq]
            exact Function.update_self _ _ _
          rw [next.publicView.missedBinding_of_accepted actual candidate receipt] at missed
          cases missed
        · simp only [State.publicationFailed, node, Bool.false_eq_true] at publication
      have disqualifications : next.config.disqualified = state.config.disqualified := by
        rw [nextEq]
        change (state.config.complete actual _ _ _).disqualifications.disqualified =
          state.config.disqualifications.disqualified
        rw [Config.complete_disqualifications,
          state.config.completion_bind_some_newlyDisqualified actual
          owner payload outputEq codeEq]
        rfl
      apply valid.advance_owned next footprint actual ready action supported owner acting
      simpa only [ite_eq_right noFailure] using disqualifications
  | opening actual candidate raw =>
      have same : actual = event := Option.some.inj named
      subst event
      obtain ⟨_active, _ready, _timely, owner, payload, binding, checks, outputEq, codeEq,
        value, result, node, _sender, _handleOwner, _associated, _rawEq, _verified,
        _stored, _resolved, nextEq⟩ :=
        (handle_opening_iff timeouts state next id actual candidate raw).mp accepted
      have acting : graph.actor? actual = some owner :=
        (EventCode.actor_cast outputEq (graph.nodes actual)).symm.trans
          (congrArg EventCode.actor codeEq)
      have failed : next.PublicFailure actual ↔ result.isFailure = true := by
        rw [nextEq]
        exact publication_completion_failure state actual _ owner payload binding checks
          outputEq codeEq node true result
      apply valid.advance_owned next footprint actual ready action supported owner acting
      rw [failed, nextEq]
      change (state.config.complete actual _ _ _).disqualifications.disqualified = _
      rw [Config.complete_disqualifications, state.config.completion_resolve_newlyDisqualified
        actual owner
        payload binding checks outputEq codeEq]
      cases result <;> by_cases inactive : owner ∈ state.config.disqualifications.disqualified <;>
        simp_all [Config.disqualified, PublicationResult.isFailure]

/-- A public-silent native update with the same graph configuration preserves evidence. -/
theorem sameConfig {before after : State graph}
    (valid : DisqualificationEvidence low inherited before)
    (step : CompletionStep before after) (same : after.config = before.config) :
    DisqualificationEvidence low inherited after := by
  apply valid.advance after step ?_ ?_
  · intro event unfinished failed _owner _acting
    exact (unfinished (same ▸ failed.completed)).elim
  · intro owner member
    exact Or.inl (same ▸ member)

/-- Automatic failure cannot disqualify an owner who was active before the step. -/
theorem completeAutomatic (valid : DisqualificationEvidence low inherited state)
    (event : graph.EventId) (eligible : state.AutomaticReady event) :
    DisqualificationEvidence low inherited (state.completeAutomatic event eligible) := by
  obtain ⟨owner, acting, inactive⟩ := eligible.owned
  obtain ⟨action, supported⟩ := state.completeAutomatic_step event eligible
  have footprint : CompletionStep state (state.completeAutomatic event eligible) :=
    State.completeFailure_completionStep state event eligible.1 acting
  apply valid.advance (state.completeAutomatic event eligible) footprint ?_ ?_
  · intro query unfinished failed who owned
    have same := State.completed_event_eq_of_step supported unfinished failed.completed
    subst query
    have ownerEq : owner = who := Option.some.inj (acting.symm.trans owned)
    rw [state.completeAutomatic_disqualified event eligible]
    exact ownerEq ▸ inactive
  · intro who member
    rw [state.completeAutomatic_disqualified event eligible] at member
    exact Or.inl member

/-- Bounded automatic service preserves exact native failure provenance. -/
theorem drainFuel (fuel : Nat) (valid : DisqualificationEvidence low inherited state) :
    DisqualificationEvidence low inherited (State.drainFuel fuel state) :=
  State.drainFuel_induction (DisqualificationEvidence low inherited)
    (fun _ event eligible previous => previous.completeAutomatic event eligible) fuel state valid

/-- Full automatic service preserves exact native failure provenance. -/
theorem drain (valid : DisqualificationEvidence low inherited state) :
    DisqualificationEvidence low inherited state.drain := valid.drainFuel _

/-- At the initial frontier, every disqualification has an owned public failure witness. -/
theorem disqualified_zero {state : State graph}
    (valid : DisqualificationEvidence 0 ∅ state) (owner : Player) :
    owner ∈ state.config.disqualified ↔
      ∃ event, graph.actor? event = some owner ∧ state.PublicFailure event := by
  simpa only [Finset.notMem_empty, false_or, Nat.zero_le, true_and] using valid.disqualified owner

/-- Initial graph state has no disqualification or public failure evidence. -/
theorem initial (inputs : graph.Inputs) : DisqualificationEvidence 0 ∅ (State.initial inputs) := by
  refine ⟨State.ReceiptsComplete.initial inputs, fun event lower => by omega, fun owner => ?_⟩
  constructor
  · intro member
    change owner ∈ (∅ : Finset Player) at member
    exact (Finset.notMem_empty _ member).elim
  · rintro (inherited | ⟨event, _lower, _acting, failed⟩)
    · exact (Finset.notMem_empty _ inherited).elim
    · have impossible := failed.completed
      change event ∈ (∅ : Finset graph.EventId) at impossible
      exact (Finset.notMem_empty _ impossible).elim

/-- A private submission changes neither graph disqualifications nor public receipt provenance. -/
theorem submit (valid : DisqualificationEvidence low inherited state)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (who : Player) (submission : WitnessedSubmission graph) :
    DisqualificationEvidence low inherited ((reactiveApplication timeouts leaks).submit state who
      submission) := by
  have publicEq := reactiveApplication_submit_publicView timeouts leaks state who submission
  have configEq : ((reactiveApplication timeouts leaks).submit state who submission).config =
      state.config := by
    change (submitStep (submission.call.register state who) who _).config = _
    rw [submitStep_config, (submission.call.register_facts who state).1]
  apply valid.sameConfig _ configEq
  exact Or.inl ⟨configEq, congrArg PublicView.accepted publicEq,
    congrArg PublicView.activatedAt publicEq⟩

/-- An actual owned failure records its owner in the authoritative record of disqualifications. -/
theorem completeFailure (valid : DisqualificationEvidence low inherited state)
    (event : graph.EventId) (ready : state.config.cut.Ready event) (owner : Player)
    (acting : graph.actor? event = some owner) :
    DisqualificationEvidence low inherited (state.completeFailure event ready) := by
  classical
  apply valid.advance_owned _ (State.completeFailure_completionStep state event ready acting)
    event ready _ (state.completeFailure_step event ready acting) owner acting
  rw [ite_eq_left (State.completeFailure_publicFailure state valid.receipts event ready acting)]
  exact State.completeFailure_disqualified state event ready owner acting

private theorem expired_eq_completeFailure (timeouts : EventTimeouts graph)
    (native next : State graph) (event : graph.EventId)
    (reached : next ∈ (environmentStep timeouts native (.expire event)).support)
    (changed : next.config ≠ native.config) (owner : Player)
    (acting : graph.actor? event = some owner) :
    ∃ ready : native.config.cut.Ready event, next = native.completeFailure event ready := by
  obtain same | ⟨ready, action, member⟩ :=
    environmentStep_expire_config_eq_or_mem_step timeouts native next event reached
  · exact (changed same).elim
  have due : ∃ entered, native.activatedAt event = some entered ∧
      timeouts.duration event ≤ native.clock - entered := by
    cases activated : native.activatedAt event with
    | none =>
        rw [environmentStep_expire_of_not_activated timeouts _ event ready activated,
          PMF.mem_support_pure_iff] at reached
        exact (changed (by rw [reached])).elim
    | some entered =>
        by_cases late : timeouts.duration event ≤ native.clock - entered
        · exact ⟨entered, rfl, late⟩
        · rw [environmentStep_expire_of_not_due timeouts _ event ready entered activated late,
            PMF.mem_support_pure_iff] at reached
          exact (changed (by rw [reached])).elim
  obtain ⟨entered, activated, late⟩ := due
  refine ⟨ready, ?_⟩
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have ownerless : graph.actor? event = none :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      rw [ownerless] at acting
      cases acting
  | bind actor payload outputEq codeEq =>
      rw [environmentStep_expire_bind_eq timeouts native event ready entered activated late actor
        payload outputEq codeEq node, PMF.mem_support_pure_iff] at reached
      simpa only [State.completeFailure, node] using reached
  | resolve actor payload binding checks outputEq codeEq =>
      rw [environmentStep_expire_resolve_eq timeouts native event ready entered activated late
        actor payload binding checks outputEq codeEq node, PMF.mem_support_pure_iff] at reached
      simpa only [State.completeFailure, node] using reached

/-- If expiry completes its addressed owned event, the owner is disqualified. -/
theorem disqualified_of_expiry_completion (timeouts : EventTimeouts graph)
    (before after : State graph) (event : graph.EventId) (owner : Player)
    (actor : graph.actor? event = some owner)
    (moved : after ∈ (EventGraphRuntime.environmentStep timeouts before (.expire event)).support)
    (unfinished : event ∉ before.config.cut.completed) (done : event ∈ after.config.cut.completed) :
    owner ∈ after.config.disqualified := by
  obtain ⟨ready, rfl⟩ := expired_eq_completeFailure timeouts before after event moved
    (fun same => unfinished (same ▸ done)) owner actor
  rw [State.completeFailure_disqualified before event ready owner actor]
  exact Finset.mem_insert_self _ _

/-- Native chance, clocks and expiry preserve exact public failure provenance. -/
theorem environmentStep (valid : DisqualificationEvidence low inherited state)
    (timeouts : EventTimeouts graph) (command : EnvironmentCommand graph) (next : State graph)
    (reached : next ∈ (EventGraphRuntime.environmentStep timeouts state command).support) :
    DisqualificationEvidence low inherited next := by
  have footprint := completionStep_environmentStep timeouts state next command reached
  cases command with
  | advanceClock =>
      simp only [EventGraphRuntime.environmentStep, PMF.mem_support_pure_iff] at reached
      subst next
      exact valid.sameConfig footprint rfl
  | executeSample event =>
      obtain ⟨_clock, cases⟩ :=
        environmentStep_executeSample_config_activated timeouts state next event reached
      rcases cases with same | ⟨ready, action, supported, _activated⟩
      · exact valid.sameConfig footprint same.1
      · cases node : nodeView graph event with
        | bind owner payload outputEq codeEq =>
            rw [environmentStep_executeSample_of_nonsample timeouts state event ready
              (by intros; simp [node]), PMF.mem_support_pure_iff] at reached
            subst next
            exact valid
        | resolve owner payload binding checks outputEq codeEq =>
            rw [environmentStep_executeSample_of_nonsample timeouts state event ready
              (by intros; simp [node]), PMF.mem_support_pure_iff] at reached
            subst next
            exact valid
        | sample payload law outputEq codeEq =>
            have ownerless : graph.actor? event = none :=
              (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
                (congrArg EventCode.actor codeEq)
            have disqualifications := EventGraph.Config.step_disqualified_of_actor_none
              state.config next.config event ready
              action supported ownerless
            apply valid.advance next footprint ?_ ?_
            · intro query unfinished failed _owner _acting
              have same := State.completed_event_eq_of_step supported unfinished failed.completed
              subst query
              rw [ownerless] at _acting
              cases _acting
            · intro owner member
              exact Or.inl (disqualifications ▸ member)
  | expire event =>
      by_cases same : next.config = state.config
      · exact valid.sameConfig footprint same
      · obtain _same | ⟨ready, action, supported⟩ :=
          environmentStep_expire_config_eq_or_mem_step timeouts state next event reached
        · exact (same _same).elim
        · cases actor : graph.actor? event with
          | some owner =>
              obtain ⟨ready, rfl⟩ :=
                expired_eq_completeFailure timeouts state next event reached same owner actor
              exact valid.completeFailure event ready owner actor
          | none =>
              have disqualifications := EventGraph.Config.step_disqualified_of_actor_none
                state.config next.config event ready action supported actor
              apply valid.advance next footprint ?_ ?_
              · intro query unfinished failed _owner _acting
                have eq := State.completed_event_eq_of_step supported unfinished failed.completed
                subst query
                rw [actor] at _acting
                cases _acting
              · intro owner member
                exact Or.inl (disqualifications ▸ member)

/-- Included authenticated packets are followed by the same native automatic service. -/
theorem reactiveHandle (valid : DisqualificationEvidence low inherited state)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (message : Message Player (WitnessedPacket graph)) (next : State graph)
    (accepted : (reactiveApplication timeouts leaks).handle state message = some next) :
    DisqualificationEvidence low inherited next := by
  obtain ⟨native, handled, rfl⟩ := reactiveHandle_call accepted
  exact (valid.handle timeouts _ native handled).drain

/-- Environment service and automatic service preserve the same native evidence invariant. -/
theorem environment (valid : DisqualificationEvidence low inherited state)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (command : EnvironmentCommand graph) (next : State graph)
    (reached : next ∈ ((reactiveApplication timeouts leaks).environment state command).support) :
    DisqualificationEvidence low inherited next := by
  change next ∈ ((EventGraphRuntime.environmentStep timeouts state command).map State.drain).support
    at reached
  obtain ⟨native, moved, rfl⟩ := PMF.support_map .. ▸ reached
  exact (valid.environmentStep timeouts command native moved).drain

/-- Every operation preserves the same native evidence invariant. -/
theorem invariant (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :
    (reactiveApplication timeouts leaks).Invariant (DisqualificationEvidence low inherited) where
  submit _state who submission valid := valid.submit timeouts leaks who submission
  handle _state message next valid accepted :=
    valid.reactiveHandle timeouts leaks message next accepted
  environment _state command next valid reached :=
    valid.environment timeouts leaks command next reached

/-- Every initialized native history has exact disqualification provenance. -/
theorem history (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    {state : (reactiveApplication timeouts leaks).ProtocolState}
    (trace : ((reactiveApplication timeouts leaks).protocol (inputs.map State.initial)
      horizon scheduler).Trace state) :
    ReactiveApplication.stateInvariant (DisqualificationEvidence 0 ∅) state := by
  apply (invariant timeouts leaks).history (inputs.map State.initial) horizon scheduler ?_ trace
  intro state supported
  obtain ⟨input, _member, rfl⟩ := PMF.support_map .. ▸ supported
  exact initial input

/-- At native histories disqualification membership is exactly owned public failure. -/
theorem history_disqualified_iff (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    {state : (reactiveApplication timeouts leaks).ProtocolState}
    (trace : ((reactiveApplication timeouts leaks).protocol (inputs.map State.initial)
      horizon scheduler).Trace state) :
    ReactiveApplication.stateInvariant (fun state : State graph => ∀ owner,
      owner ∈ state.config.disqualified ↔
        ∃ event, graph.actor? event = some owner ∧ state.PublicFailure event) state := by
  have valid := history timeouts leaks inputs horizon scheduler trace
  cases state with
  | none => trivial
  | some control => exact fun owner => valid.disqualified_zero owner

end DisqualificationEvidence

end

section

/-! ## Public failure owners in native execution -/

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- Owners of completed public failures, enumerated by the finite event set. -/
def State.failureOwners (state : State graph) : Finset Player := by
  classical
  exact Finset.univ.biUnion fun event =>
    if state.PublicFailure event then (graph.actor? event).toFinset else ∅

/-- Public failure labels require no finite-player hypothesis. -/
theorem State.mem_failureOwners (state : State graph) (owner : Player) :
    owner ∈ state.failureOwners ↔
      ∃ event, graph.actor? event = some owner ∧ state.PublicFailure event := by
  classical
  simp only [State.failureOwners, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨event, member⟩
    by_cases failed : state.PublicFailure event
    · rw [ite_eq_left failed] at member
      exact ⟨event, by simpa using member, failed⟩
    · rw [ite_eq_right failed] at member
      exact (Finset.notMem_empty _ member).elim
  · rintro ⟨event, acting, failed⟩
    refine ⟨event, ?_⟩
    rw [ite_eq_left failed]
    simpa using acting

/-- The native failure readout equals the authoritative graph set of disqualified players. -/
theorem DisqualificationEvidence.failureOwners_eq {state : State graph}
    (valid : DisqualificationEvidence 0 ∅ state) : state.failureOwners = state.config.disqualified
      := by
  ext owner
  exact (state.mem_failureOwners owner).trans (valid.disqualified_zero owner).symm

/-- Initialized native histories identify the owners of failures with the disqualified players. -/
theorem DisqualificationEvidence.history_failureOwners_eq (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    {state : (reactiveApplication timeouts leaks).ProtocolState}
    (trace : ((reactiveApplication timeouts leaks).protocol (inputs.map State.initial)
      horizon scheduler).Trace state) :
    ReactiveApplication.stateInvariant
      (fun native : State graph => native.failureOwners = native.config.disqualified) state := by
  have valid := DisqualificationEvidence.history timeouts leaks inputs horizon scheduler trace
  cases state with
  | none => trivial
  | some control => exact valid.failureOwners_eq

end

end Vegas.EventGraphRuntime
