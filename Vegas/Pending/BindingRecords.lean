module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.FirstCallback
public import Vegas.Pending.TurnSubmissionDiscipline
public import Vegas.Pending.FirstTurnAction
public import Vegas.Pending.ReactiveCompletion
public import Vegas.Pending.UntouchedEvents

@[expose] public section

/-! # Ledger records of a fixed commitment

A decision that is certain at a commitment fixes the call and the recorded value whenever the
player stays active. The event need not be ready at the start, and the other players and the
service are arbitrary.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

private theorem fixed_reference_binding_response
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (action : graph.Action event)
    (fixed : ∀ view active, reference owner event owned view active = PMF.pure action)
    (execution : (app).Execution)
    (response : (app).Action)
    (supported : response ∈ (turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner (execution.logs owner)
        (execution.observe (app) owner)).support)
    (material : (app).Submission)
    (sends : response.transmission = some material)
    (named : material.call.packet.event? graph = some event) :
    response = canonicalServiceDecision timeouts leaks owner
      (execution.logs owner) (execution.observe (app) owner) event action := by
  have submitted : submittedEvent? timeouts leaks response =
      some event := by
    simp only [submittedEvent?, sends]
    exact named
  have turn := turnPolicy_submitsAtTurn timeouts leaks bound turns
    firstTurnTiming reference owner _ _ response supported event submitted
  have first : turnIndex timeouts
    leaks owner event (execution.logs owner)
      (execution.observe (app) owner) = some 0 := by
    by_contra later
    rw [turnPolicy_later owned turn later, PMF.mem_support_pure_iff] at supported
    cases supported
    cases sends
  rw [turnPolicy_first owned first] at supported
  unfold referenceOpportunity at supported
  split at supported
  · cases (PMF.mem_support_pure_iff _ _).mp supported
    cases sends
  · split at supported
    · obtain ⟨chosen, kernel, selected⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
      by_cases silent : chosen.transmission = none
      · rw [ite_eq_left silent, ReactiveApplication.silentPolicy_apply,
          PMF.mem_support_pure_iff] at selected
        subst response
        cases sends
      · rw [ite_eq_right silent, PMF.mem_support_pure_iff] at selected
        subst response
        rw [referencePolicy_at_turn reference owner execution event turn owned] at kernel
        split at kernel
        · cases (PMF.mem_support_pure_iff _ _).mp kernel
          cases sends
        · rw [fixed, PMF.pure_map, PMF.mem_support_pure_iff] at kernel
          exact kernel
    · cases (PMF.mem_support_pure_iff _ _).mp supported
      cases sends

private def BindingCallsFixed (owner : Player) (event : graph.EventId)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (execution : (app).Execution) : Prop :=
  ∀ message ∈ (app).outputs (execution.logs owner),
    message.payload.call.event? graph = some event →
      AcceptanceWitness event message execution.application.config action output
        execution.application

private theorem fixed_reference_binding_witness
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload))
    (action : graph.Action event)
    (actionEq : action = cast (congrArg EventField.Action binding.symm) (some result))
    (fixed : ∀ view active, reference owner event owned view active = PMF.pure action)
    (execution : (app).Execution)
    (response : (app).Action)
    (supported : response ∈ (turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner (execution.logs owner)
        (execution.observe (app) owner)).support)
    (material : (app).Submission)
    (sends : response.transmission = some material)
    (named : material.call.packet.event? graph = some event) :
    AcceptanceWitness event
      (sentEnvelope timeouts leaks execution owner material)
      execution.application.config action (cast (congrArg EventField.Value binding.symm) result)
      (execution.respond (app) owner response).application := by
  have chosen := fixed_reference_binding_response bound turns reference owner event owned
    action fixed execution response supported material sends named
  have submitted : submittedEvent? timeouts leaks response =
      some event := by simp only [submittedEvent?, sends]; exact named
  have turn := turnPolicy_submitsAtTurn timeouts leaks bound turns
    firstTurnTiming reference owner _ _ response supported event submitted
  obtain ⟨output, witness⟩ := canonical_response_witness execution owner event turn action material
    (chosen ▸ sends)
  have certified := witness.binding_action_output binding
  rw [actionEq] at certified
  simp only [cast_cast, cast_eq, Option.some.injEq] at certified
  have valueEq : output = cast (congrArg EventField.Value binding.symm) result := by
    have reversed := congrArg (cast (congrArg EventField.Value binding.symm)) certified.symm
    simpa only [cast_cast, cast_eq] using reversed
  have same : (execution.respond app owner response).application =
      (app).submit execution.application owner material := by
    unfold ReactiveApplication.Execution.respond
    rw [sends]
  rw [same, ← valueEq]
  exact witness

private theorem BindingCallsFixed.respond
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload))
    (action : graph.Action event)
    (actionEq : action = cast (congrArg EventField.Action binding.symm) (some result))
    (fixed : ∀ view active, reference owner event owned view active = PMF.pure action)
    (players : Player → (app).Policy)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    (execution : (app).Execution)
    (actor : Player) (response : (app).Action)
    (valid : BindingCallsFixed owner event action
      (cast (congrArg EventField.Value binding.symm) result) execution)
    (supported : response ∈ (players actor (execution.logs actor)
      (execution.observe (app) actor)).support) :
    BindingCallsFixed owner event action
      (cast (congrArg EventField.Value binding.symm) result)
      (execution.respond (app) actor response) := by
  have old (message) (member : message ∈ (app).outputs (execution.logs owner))
      (named : message.payload.call.event? graph = some event) :
      AcceptanceWitness event message
        (execution.respond app actor response).application.config action
        (cast (congrArg EventField.Value binding.symm) result)
        (execution.respond app actor response).application :=
    ((valid message member named).keep
      ((keepsFixedCandidates_step timeouts leaks).respond
        execution actor response)).binding_rebase binding
  intro message member named
  by_cases same : actor = owner
  · subst actor
    rw [follows] at supported
    rcases response with ⟨transmission⟩
    cases transmission with
    | none =>
        simp only [ReactiveApplication.Execution.respond, ↓reduceIte,
          ReactiveApplication.outputs, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, List.append_nil] at member
        exact old message member named
    | some material =>
        simp only [ReactiveApplication.Execution.respond, ↓reduceIte,
          ReactiveApplication.outputs, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil] at member
        rcases List.mem_append.mp member with previous | fresh
        · exact old message previous named
        · obtain rfl := List.mem_singleton.mp fresh
          have witness := fixed_reference_binding_witness bound turns reference owner event
            owned payload binding result action actionEq fixed execution ⟨some material⟩ supported
            material rfl named
          exact witness.binding_rebase binding
  · rw [(app).respond_recall_other execution actor owner (Ne.symm same) response] at member
    exact old message member named

private def BindingRecordsFixed (owner : Player) (event : graph.EventId)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (execution : (app).Execution) : Prop :=
  owner ∉ execution.application.config.defaulted →
    event ∈ execution.application.config.cut.completed →
      completionOf execution.application.config event =
          some (EventGraph.completion graph event (some action) output) ∧
        execution.application.config.outputs event = some output

private theorem BindingCallsFixed.environment
    (owner : Player) (event : graph.EventId)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (execution next : (app).Execution)
    (command : (app).Command)
    (valid : BindingCallsFixed owner event action output execution)
    (reached : next ∈ (execution.environmentStep (app) command).support) :
    BindingCallsFixed owner event action output next := by
  have recallEq := (app).environmentStep_recall execution next command reached
  intro message member named
  rw [recallEq] at member
  exact ((valid message member named).keep
    ((keepsFixedCandidates_step timeouts leaks).environmentStep
      execution next command reached)).binding_rebase binding

omit [DecidableEq Player] in
/-- At a commitment, an expired action is the default. -/
theorem expired_binding_action {event : graph.EventId}
    {action : graph.Action event} (expired : ExpiredAction event action)
    (owner : Player) (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload) :
    action = cast (congrArg EventField.Action binding.symm)
      (none : Option (PublicationResult (L.Val payload))) := by
  cases expired with
  | binding actor ty other =>
      have same := EventField.binding.inj (other.symm.trans binding)
      rcases same with ⟨rfl, rfl⟩
      rfl
  | publication ty other => cases other.symm.trans binding

private theorem BindingRecordsFixed.environment
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (execution next : (app).Execution)
    (command : (app).Command)
    (provenance : execution.Provenance (app))
    (calls : BindingCallsFixed owner event action output execution)
    (records : BindingRecordsFixed owner event action output execution)
    (reached : next ∈ (execution.environmentStep (app) command).support) :
    BindingRecordsFixed owner event action output next := by
  intro active completed
  have path := (reactiveApplication_graphSteps timeouts leaks).environmentStep execution next
    command reached
  have beforeActive : owner ∉ execution.application.config.defaulted :=
    fun inactive => active (Config.Step.path_defaulted_mono path inactive)
  by_cases previous : event ∈ execution.application.config.cut.completed
  · have saved := records beforeActive previous
    exact ⟨Config.Step.path_completionOf_of_some path event _ saved.1,
      Config.Step.path_store_of_some path (.inr event) output saved.2⟩
  · obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
      ((completionOf_isSome_iff next.application.config event).mpr completed)
    obtain ⟨present, eventEq⟩ :=
      (completionOf_eq_some_iff next.application.config event record).mp found
    subst event
    have fresh : record ∉ execution.application.config.history := by
      intro earlier
      exact previous ((execution.application.config.history_exact record.event).mp
        (List.mem_map.mpr ⟨record, earlier, rfl⟩))
    rcases reactive_new_completion_cases timeouts leaks execution next command reached record fresh
        present with accepted | expired | ownerless | automatic
    · obtain ⟨message, pending, native, _, _, named, sender, handled, drained, _⟩ := accepted
      have senderEq : message.sender = owner := Option.some.inj (sender.symm.trans owned)
      obtain ⟨entry, remembered, material, transmitted, emitted, _⟩ :=
        provenance.pending message pending
      rw [senderEq] at remembered
      have recalled : message ∈ (app).outputs (execution.logs owner) :=
        List.mem_filterMap.mpr ⟨entry, remembered, emitted⟩
      have witness := calls message recalled named
      obtain ⟨ready, actual, nativeEq⟩ := witness.complete timeouts rfl handled
      have nativeRecord : completionOf native.config record.event =
          some (EventGraph.completion graph record.event (some action) output) := by
        rw [nativeEq, completionOf_complete, Function.update_self, actual]
      have stored : native.config.outputs record.event = some output := by
        rw [nativeEq, Config.complete_output_same]
      rw [← drained]
      exact ⟨Config.Step.path_completionOf_of_some native.drain_graph_steps _ _ nativeRecord,
        Config.Step.path_store_of_some native.drain_graph_steps (.inr record.event) output stored⟩
    · obtain ⟨_, _, _, _, expiredAction, value, expired, recordEq⟩ := expired
      have expiredEq := expired_binding_action expired owner payload binding
      have codeEq : cast (congrArg (EventCode graph.layout) binding)
          (graph.nodes record.event) = .bind owner payload := by
        generalize cast (congrArg (EventCode graph.layout) binding)
          (graph.nodes record.event) = code
        cases code
        rfl
      have defaultEq := congrArg EventCompletion.defaultEvent recordEq
      rw [expiredEq] at defaultEq
      have omitted := execution.application.config.completion_bind_none_defaultEvent
        record.event owner payload binding codeEq (cast (congrArg EventField.Value binding) value)
      simp only [cast_cast, cast_eq, ite_eq_right beforeActive] at omitted
      rw [omitted] at defaultEq
      exact (active ((mem_defaulted_iff_completionOf next.application.config owner).mpr
        ⟨record.event, by rw [found]; exact defaultEq⟩)).elim
    · rw [owned] at ownerless
      cases ownerless
    · obtain ⟨native, drained, _, _, _, _, actor, acting, inactive⟩ := automatic
      have same : actor = owner := Option.some.inj (acting.symm.trans owned)
      subst actor
      apply (active ?_).elim
      rw [← drained, native.drain_defaulted]
      exact inactive

private theorem fixed_binding_policyInvariant
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload))
    (action : graph.Action event)
    (actionEq : action = cast (congrArg EventField.Action binding.symm) (some result))
    (fixed : ∀ view active, reference owner event owned view active = PMF.pure action)
    (players : Player → (app).Policy)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner) :
    (app).PolicyInvariant players (fun execution =>
      execution.Provenance (app) ∧
        BindingCallsFixed owner event action
          (cast (congrArg EventField.Value binding.symm) result) execution ∧
        BindingRecordsFixed owner event action
          (cast (congrArg EventField.Value binding.symm) result) execution) where
  respond execution actor response valid supported := by
    refine ⟨(app).respond_provenance execution actor
      response valid.1, BindingCallsFixed.respond bound turns reference owner event owned
        payload binding result action actionEq fixed players follows execution actor response
          valid.2.1 supported, ?_⟩
    intro active completed
    have same := (reactive_respond_application timeouts leaks execution actor response).1
    rw [same] at active completed ⊢
    exact valid.2.2 active completed
  environment execution next command valid reached :=
    ⟨(app).environment_provenance execution next command
        valid.1 reached,
      BindingCallsFixed.environment owner event payload binding action _ execution next
        command valid.2.1 reached,
      BindingRecordsFixed.environment owner event owned payload binding action _ execution
        next command valid.1 valid.2.1 valid.2.2 reached⟩

/-- A fixed graph binding kernel fixes every later active physical binding record.
The event need not be ready initially, other clients remain arbitrary, and own
expiry is retained in the public-default alternative. -/
theorem fixed_reference_binding_record_runRounds
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload))
    (fixed : ∀ view active, reference owner event owned view active =
      PMF.pure (cast (congrArg EventField.Action binding.symm) (some result)))
    (players : Player → (app).Policy)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    {horizon remaining : Nat} {acting : Option Player}
    (execution : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨remaining, acting, execution⟩))
    (truthful : OwnSubmissionsAtTurn timeouts leaks execution owner)
    (untouched : Untouched event execution)
    (unfinished : event ∉ execution.application.config.cut.completed)
    (count : Nat) (next : (app).Execution)
    (reached : next ∈ ((app).runRounds scheduler players count execution).support)
    (completed : event ∈ next.application.config.cut.completed) :
    owner ∈ next.application.config.defaulted ∨
      (completionOf next.application.config event = some
          (EventGraph.completion graph event
            (some (cast (congrArg EventField.Action binding.symm) (some result)))
            (cast (congrArg EventField.Value binding.symm) result)) ∧
        next.application.config.outputs event =
          some (cast (congrArg EventField.Value binding.symm) result)) := by
  have signed := signedCommitments_history timeouts leaks
    (inputs.map State.initial) (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact ⟨_, rfl⟩) horizon scheduler trace
  have clean : BindingCallsFixed owner event
      (cast (congrArg EventField.Action binding.symm) (some result))
      (cast (congrArg EventField.Value binding.symm) result) execution := by
    intro message member named
    obtain ⟨entry, remembered, emitted⟩ := List.mem_filterMap.mp member
    obtain ⟨_, material, transmission, packet⟩ := signed.emissions owner entry remembered message
      emitted
    have submitted : submittedEvent? timeouts leaks entry.action =
        some event := by
      simp only [submittedEvent?, transmission]
      rw [← packet]
      exact named
    have turn := truthful entry remembered event submitted
    exact (untouched owner entry remembered
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1).elim
  have initial : execution.Provenance app ∧
      BindingCallsFixed owner event
        (cast (congrArg EventField.Action binding.symm) (some result))
        (cast (congrArg EventField.Value binding.symm) result) execution ∧
      BindingRecordsFixed owner event
        (cast (congrArg EventField.Action binding.symm) (some result))
        (cast (congrArg EventField.Value binding.symm) result) execution :=
    ⟨signed.provenance, clean, fun _ completed => (unfinished completed).elim⟩
  have valid := (fixed_binding_policyInvariant bound turns reference owner event owned
    payload binding result _ rfl fixed players follows).runRounds scheduler count execution next
      initial reached
  by_cases inactive : owner ∈ next.application.config.defaulted
  · exact Or.inl inactive
  · exact Or.inr (valid.2.2 inactive completed)

end Vegas
