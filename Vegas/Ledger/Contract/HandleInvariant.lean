module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.AssociationInvariant
public import Vegas.Ledger.Contract.AutomaticCompletion

@[expose] public section

/-! # Binding-handle provenance for the event pending runtime

This invariant connects typed graph bindings and their accepted immutable
candidates in both directions. Deadline expiry may complete a binding with
failure without accepting a handle; every accepted handle is already fixed.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open GameTheory.Math.Probability Interaction Vegas.EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

namespace State

/-- Accepted handles are typed, unique, and fixed. Successful bindings and
well-typed openings of their accepted handles determine each other. -/
structure BindingInvariant (state : State graph) : Prop extends AssociationInvariant state where
  accepted_typed : ∀ field handle, state.accepted field = some handle →
    ∃ payload, graph.layout field = .binding handle.1 payload
  accepted_injective : ∀ left right handle,
    state.accepted left = some handle → state.accepted right = some handle →
      left = right
  success_provenance : ∀ {owner payload}
      (ref : FieldRef graph.layout (.binding owner payload)) (value : L.Val payload),
    ref.get? state.config.store = some (.success value) →
      ∃ handle, state.accepted ref.field = some handle ∧ handle.1 = owner ∧
        state.candidates.lookup handle = .openable ⟨payload, value⟩

omit [DecidableEq Player] in
/-- Runtime fields unrelated to the graph store and commitment tables do not
affect binding provenance. -/
theorem BindingInvariant.copy {before after : State graph}
    (invariant : before.BindingInvariant)
    (configEq : after.config = before.config)
    (acceptedEq : after.accepted = before.accepted)
    (candidatesEq : after.candidates = before.candidates) :
    after.BindingInvariant := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact invariant.toAssociationInvariant.transport acceptedEq
      (fun _ _ => by rw [candidatesEq]) (fun _ _ stored => by rw [configEq]; exact stored)
  · intro field handle accepted
    rw [acceptedEq] at accepted
    exact invariant.accepted_typed field handle accepted
  · intro left right handle leftAccepted rightAccepted
    rw [acceptedEq] at leftAccepted rightAccepted
    exact invariant.accepted_injective left right handle leftAccepted rightAccepted
  · intro owner payload ref value stored
    rw [configEq] at stored
    obtain ⟨handle, accepted, ownerEq, candidate⟩ :=
      invariant.success_provenance ref value stored
    refine ⟨handle, ?_, ownerEq, ?_⟩
    · simpa only [acceptedEq] using accepted
    · simpa only [candidatesEq] using candidate

omit [DecidableEq Player] in
/-- Preserve provenance when the commitment tables are unchanged and every
successful binding in the new store was already the same success before. -/
theorem BindingInvariant.of_successes_before {before after : State graph}
    (invariant : before.BindingInvariant)
    (acceptedEq : after.accepted = before.accepted)
    (candidatesEq : after.candidates = before.candidates)
    (storePreserved : ∀ field value, before.config.store field = some value →
      after.config.store field = some value)
    (successBefore : ∀ {owner payload}
      (ref : FieldRef graph.layout (.binding owner payload)) (value : L.Val payload),
      ref.get? after.config.store = some (.success value) →
        ref.get? before.config.store = some (.success value)) :
    after.BindingInvariant := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact invariant.toAssociationInvariant.transport acceptedEq
      (fun _ _ => by rw [candidatesEq]) storePreserved
  · intro field handle accepted
    rw [acceptedEq] at accepted
    exact invariant.accepted_typed field handle accepted
  · intro left right handle leftAccepted rightAccepted
    rw [acceptedEq] at leftAccepted rightAccepted
    exact invariant.accepted_injective left right handle leftAccepted rightAccepted
  · intro owner payload ref value stored
    obtain ⟨handle, accepted, ownerEq, candidate⟩ :=
      invariant.success_provenance ref value (successBefore ref value stored)
    refine ⟨handle, ?_, ownerEq, ?_⟩
    · simpa only [acceptedEq] using accepted
    · simpa only [candidatesEq] using candidate

/-- Completing one field preserves all earlier binding successes when the new
output itself cannot be a binding success. -/
theorem complete_success_before (state : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (noSuccess : ∀ (owner : Player) (payload : L.Ty)
      (outputEq : graph.outputLayout event = .binding owner payload)
      (value : L.Val payload),
      cast (congrArg EventField.Value outputEq) output ≠ .success value)
    {owner payload} (ref : FieldRef graph.layout (.binding owner payload))
    (value : L.Val payload)
    (stored : ref.get? (state.complete event ready action output).config.store =
      some (.success value)) :
    ref.get? state.config.store = some (.success value) := by
  by_cases same : ref.field = .inr event
  · rcases ref with ⟨field, layoutEq⟩
    change field = .inr event at same
    subst field
    change graph.outputLayout event = .binding owner payload at layoutEq
    have outputEq : graph.outputLayout event = .binding owner payload := layoutEq
    have outputStored :
        (state.complete event ready action output).config.store (.inr event) =
          some output := by
      exact EventGraph.Config.complete_output_same state.config event ready action output
    have typedStored : cast
        (congrArg (fun kind : EventField Player L => kind.Value) outputEq) output =
        (PublicationResult.success value : PublicationResult (L.Val payload)) := by
      unfold FieldRef.get? at stored
      rw [outputStored] at stored
      have valueEq : (graph.outputLayout event).Value =
          (EventField.binding owner payload).Value :=
        congrArg (fun kind : EventField Player L => kind.Value) outputEq
      change cast (congrArg Option valueEq) (some output) =
        some (.success value) at stored
      have castSome {alpha beta : Type} (typeEq : alpha = beta) (item : alpha) :
          cast (congrArg Option typeEq) (some item) = some (cast typeEq item) := by
        subst beta
        rfl
      rw [castSome valueEq output] at stored
      have typedOutput : cast valueEq output = .success value := Option.some.inj stored
      exact typedOutput
    exact (noSuccess owner payload outputEq value typedStored).elim
  · have fieldEq :
        (state.complete event ready action output).config.store ref.field =
          state.config.store ref.field := by
      cases field : ref.field with
      | inl input => rfl
      | inr query =>
          have different : query ≠ event := by
            intro queryEq
            apply same
            rw [field, queryEq]
          change (state.complete event ready action output).config.outputs query =
            state.config.outputs query
          exact EventGraph.Config.complete_output_of_ne state.config event query ready
            action output different
    exact (ref.get?_congr _ _ fieldEq).symm.trans stored

/-- State completion preserves binding provenance whenever its new output is
not a successful binding. -/
theorem BindingInvariant.complete_of_no_success {state : State graph}
    (invariant : state.BindingInvariant) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (noSuccess : ∀ (owner : Player) (payload : L.Ty)
      (outputEq : graph.outputLayout event = .binding owner payload)
      (value : L.Val payload),
      cast (congrArg EventField.Value outputEq) output ≠ .success value) :
    (state.complete event ready action output).BindingInvariant := by
  apply BindingInvariant.of_successes_before
    (before := state) (after := state.complete event ready action output)
    invariant rfl rfl (state.config.complete_store_of_some event ready action output)
  intro owner payload ref value stored
  exact complete_success_before state event ready action output noSuccess ref value stored

/-- Completing a non-binding output cannot introduce a successful binding. -/
theorem BindingInvariant.complete_nonbinding {state : State graph}
    (invariant : state.BindingInvariant) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (notBinding : ∀ (owner : Player) (payload : L.Ty),
      graph.outputLayout event ≠ .binding owner payload) :
    (state.complete event ready action output).BindingInvariant := by
  apply invariant.complete_of_no_success event ready action output
  intro owner payload outputEq
  exact (notBinding owner payload outputEq).elim

/-- Initial opaque handles provide exact immutable provenance for every
successful binding input. Event outputs are unavailable initially. -/
theorem initial_bindingInvariant (inputs : graph.Inputs) :
    (State.initial inputs).BindingInvariant := by
  refine ⟨State.initial_associationInvariant inputs, ?_,
    State.initial_accepted_injective inputs, ?_⟩
  · intro field handle accepted
    obtain ⟨input, owner, payload, rfl, kindEq, handleEq⟩ :=
      State.initial_accepted_eq_some inputs field handle accepted
    subst handle
    refine ⟨payload, ?_⟩
    change graph.inputLayout input = .binding owner payload
    exact kindEq
  · intro owner payload ref value stored
    rcases ref with ⟨field, layoutEq⟩
    cases field with
    | inr event =>
        change graph.outputLayout event = .binding owner payload at layoutEq
        have valueEq : (graph.outputLayout event).Value =
            (EventField.binding owner payload).Value :=
          congrArg (fun kind : EventField Player L => kind.Value) layoutEq
        unfold FieldRef.get? EventGraph.Config.store State.initial
          EventGraph.Config.initial at stored
        change cast (congrArg Option valueEq) none = some (.success value) at stored
        have castNone {alpha beta : Type} (typeEq : alpha = beta) :
            cast (congrArg Option typeEq) (none : Option alpha) =
              (none : Option beta) := by
          subst beta
          rfl
        rw [castNone valueEq] at stored
        contradiction
    | inl input =>
        change graph.inputLayout input = .binding owner payload at layoutEq
        have valueEq : (graph.inputLayout input).Value =
            (EventField.binding owner payload).Value :=
          congrArg (fun kind : EventField Player L => kind.Value) layoutEq
        have typedInput : cast valueEq (inputs input) = .success value := by
          unfold FieldRef.get? EventGraph.Config.store State.initial at stored
          change cast (congrArg Option valueEq) (some (inputs input)) =
            some (.success value) at stored
          have castSome {alpha beta : Type} (typeEq : alpha = beta) (item : alpha) :
              cast (congrArg Option typeEq) (some item) =
                some (cast typeEq item) := by
            subst beta
            rfl
          rw [castSome valueEq (inputs input)] at stored
          exact Option.some.inj stored
        refine ⟨(owner, .initial input), ?_, rfl, ?_⟩
        · exact State.initial_accepted_binding inputs input owner payload layoutEq
        · exact State.initial_candidate_binding_success inputs input owner payload
            layoutEq value typedInput

end State

private theorem bindingInvariant_of_nonbinding_step
    {state next : State graph} (invariant : state.BindingInvariant)
    (event : graph.EventId) (ready : state.config.cut.Ready event)
    (action : graph.Action event)
    (member : next.config ∈ (state.config.step event ready action).support)
    (acceptedEq : next.accepted = state.accepted)
    (candidatesEq : next.candidates = state.candidates)
    (notBinding : ∀ owner payload,
      graph.outputLayout event ≠ .binding owner payload) :
    next.BindingInvariant := by
  apply State.BindingInvariant.of_successes_before invariant acceptedEq candidatesEq
    (state.config.step_store_of_some next.config event ready action member)
  intro owner payload ref value stored
  unfold EventGraph.Config.step at member
  rw [PMF.support_map, Set.mem_image] at member
  obtain ⟨output, _, configEq⟩ := member
  have fieldDifferent : ref.field ≠ .inr event := by
    intro same
    rcases ref with ⟨field, layoutEq⟩
    change field = .inr event at same
    subst field
    exact notBinding owner payload layoutEq
  have storeEq : next.config.store ref.field = state.config.store ref.field := by
    rw [← configEq]
    cases fieldCase : ref.field with
    | inl input => rfl
    | inr query =>
        have different : query ≠ event := by
          intro queryEq
          apply fieldDifferent
          rw [fieldCase, queryEq]
        exact EventGraph.Config.complete_output_of_ne state.config event query ready
          action output different
  exact (ref.get?_congr _ _ storeEq).symm.trans stored

/-- Private preparation preserves binding provenance: every handle already
backing a success is permanently openable and candidate meanings are
write-once. -/
theorem privateStep_bindingInvariant (state : State graph)
    (invariant : state.BindingInvariant) (who : Player)
    (command : PrivateCommand graph) :
    (privateStep state who command).BindingInvariant := by
  cases command with
  | prepare serial raw =>
      refine ⟨privateStep_associationInvariant state who (.prepare serial raw)
        invariant.toAssociationInvariant, invariant.accepted_typed,
        invariant.accepted_injective, ?_⟩
      intro owner payload ref value stored
      obtain ⟨handle, accepted, ownerEq, candidate⟩ :=
        invariant.success_provenance ref value stored
      refine ⟨handle, accepted, ownerEq, ?_⟩
      change (state.candidates.prepare who (.prepared serial) raw).lookup handle =
        .openable ⟨payload, value⟩
      rw [state.candidates.lookup_prepare_eq_of_not_fresh handle who (.prepared serial) raw]
      · exact candidate
      · rw [candidate]
        simp

namespace State

/-- Accepting a fresh binding field preserves exact handle provenance. -/
theorem BindingInvariant.acceptBinding {state : State graph}
    (invariant : state.BindingInvariant) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (owner : Player) (payload : L.Ty)
    (outputEq : graph.outputLayout event = .binding owner payload)
    (handle : Handle graph) (handleOwner : handle.1 = owner)
    (unused : state.HandleUnused handle) :
    ({ (state.complete event ready
        (cast (congrArg EventField.Action outputEq.symm)
          (some (state.bindingResult handle payload)))
        (cast (congrArg EventField.Value outputEq.symm)
          (state.bindingResult handle payload))) with
      accepted := Function.update state.accepted (.inr event) (some handle)
      candidates := state.candidates.freeze handle }).BindingInvariant := by
  let result := state.bindingResult handle payload
  let completed := state.complete event ready
    (cast (congrArg EventField.Action outputEq.symm) (some result))
    (cast (congrArg EventField.Value outputEq.symm) result)
  let next : State graph := { completed with
    accepted := Function.update state.accepted (.inr event) (some handle)
    candidates := state.candidates.freeze handle }
  change next.BindingInvariant
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact invariant.toAssociationInvariant.acceptBinding event ready owner payload outputEq handle
  · intro field acceptedHandle accepted
    by_cases same : field = .inr event
    · subst field
      have acceptedEq : handle = acceptedHandle := by simpa [next] using accepted
      subst acceptedHandle
      exact ⟨payload, handleOwner.symm ▸ outputEq⟩
    · have old : state.accepted field = some acceptedHandle := by
        simpa [next, same] using accepted
      exact invariant.accepted_typed field acceptedHandle old
  · intro left right acceptedHandle leftAccepted rightAccepted
    by_cases leftNew : left = .inr event
    · subst left
      have acceptedEq : handle = acceptedHandle := by simpa [next] using leftAccepted
      subst acceptedHandle
      by_cases rightNew : right = .inr event
      · exact rightNew.symm
      · have old : state.accepted right = some handle := by
          simpa [next, rightNew] using rightAccepted
        exact (unused right old).elim
    · by_cases rightNew : right = .inr event
      · subst right
        have acceptedEq : handle = acceptedHandle := by simpa [next] using rightAccepted
        subst acceptedHandle
        have old : state.accepted left = some handle := by
          simpa [next, leftNew] using leftAccepted
        exact (unused left old).elim
      · apply invariant.accepted_injective left right acceptedHandle
        · simpa [next, leftNew] using leftAccepted
        · simpa [next, rightNew] using rightAccepted
  · intro refOwner refPayload ref value stored
    by_cases same : ref.field = .inr event
    · rcases ref with ⟨field, layoutEq⟩
      change field = .inr event at same
      subst field
      change graph.outputLayout event = .binding refOwner refPayload at layoutEq
      have kinds : EventField.binding owner payload =
          .binding refOwner refPayload := outputEq.symm.trans layoutEq
      cases kinds
      have layoutProof : layoutEq = outputEq := Subsingleton.elim _ _
      rw [layoutProof] at stored
      have outputStored : completed.config.store (.inr event) =
          some (cast (congrArg EventField.Value outputEq.symm) result) := by
        exact EventGraph.Config.complete_output_same state.config event ready
          (cast (congrArg EventField.Action outputEq.symm) (some result))
          (cast (congrArg EventField.Value outputEq.symm) result)
      have resultSuccess : result = PublicationResult.success value := by
        unfold FieldRef.get? at stored
        change cast _ (next.config.store (.inr event)) =
          some (PublicationResult.success value) at stored
        rw [show next.config = completed.config by rfl, outputStored] at stored
        change cast (congrArg Option (congrArg EventField.Value outputEq))
          (some (cast (congrArg EventField.Value outputEq.symm) result)) =
            some (PublicationResult.success value) at stored
        have castSome {alpha beta : Type} (typeEq : alpha = beta) (item : alpha) :
            cast (congrArg Option typeEq) (some item) = some (cast typeEq item) := by
          subst beta
          rfl
        rw [castSome (congrArg EventField.Value outputEq)] at stored
        have castInverse {alpha beta : Type} (typeEq : alpha = beta) (item : beta) :
            cast typeEq (cast typeEq.symm item) = item := by
          subst beta
          rfl
        rw [castInverse] at stored
        simpa [result] using Option.some.inj stored
      refine ⟨handle, by simp [next], handleOwner, ?_⟩
      rw [CommitmentCandidates.lookup_freeze_openable_iff]
      exact (bindingResult_eq_success_iff state handle payload value).mp resultSuccess
    · have oldStored : ref.get? state.config.store = some (.success value) := by
        have fieldEq : completed.config.store ref.field =
            state.config.store ref.field := by
          cases fieldCase : ref.field with
          | inl input => rfl
          | inr query =>
              have different : query ≠ event := by
                intro queryEq
                apply same
                rw [fieldCase, queryEq]
              exact EventGraph.Config.complete_output_of_ne state.config event query ready
                (cast (congrArg EventField.Action outputEq.symm) (some result))
                (cast (congrArg EventField.Value outputEq.symm) result) different
        unfold FieldRef.get? at stored ⊢
        rw [show next.config = completed.config by rfl, fieldEq] at stored
        exact stored
      obtain ⟨oldHandle, oldAccepted, oldOwner, oldCandidate⟩ :=
        invariant.success_provenance ref value oldStored
      refine ⟨oldHandle, ?_, oldOwner, ?_⟩
      · simpa [next, same] using oldAccepted
      · rw [CommitmentCandidates.lookup_freeze_openable_iff]
        exact oldCandidate

end State

/-- Every accepted event packet preserves binding-handle provenance. -/
theorem handle_bindingInvariant (timeouts : EventTimeouts graph)
    (state next : State graph) (message : Message Player (Payload graph))
    (invariant : state.BindingInvariant)
    (accepted : handle timeouts state message = some next) :
    next.BindingInvariant := by
  rcases message with ⟨id, packet⟩
  cases packet with
  | malformed raw => simp [handle] at accepted
  | commitment event candidate =>
      obtain ⟨_active, ready, _timely, owner, payload, outputEq, _codeEq, _view, _sender,
        handleOwner, _vacant, unused, nextEq⟩ :=
        (handle_commitment_iff timeouts state next id event candidate).mp accepted
      rw [nextEq]
      exact invariant.acceptBinding event ready owner payload outputEq candidate handleOwner unused
  | opening event candidate raw =>
      obtain ⟨ready, action, member, _clock, _activation, _owner, _payload,
        _binding, _checks, outputEq, _codeEq, _view, _action⟩ :=
        handle_opening_config_step timeouts state next id event candidate raw accepted
      obtain ⟨acceptedEq, candidatesEq⟩ := handle_resolution_tables timeouts state next
        ⟨id, .opening event candidate raw⟩ (by simp) accepted
      apply bindingInvariant_of_nonbinding_step invariant event ready action member
        acceptedEq candidatesEq
      intro owner payload bindingEq
      rw [outputEq] at bindingEq
      cases bindingEq

/-- Every supported environment command preserves binding provenance. -/
theorem environmentStep_bindingInvariant (timeouts : EventTimeouts graph)
    (state next : State graph) (command : EnvironmentCommand graph)
    (invariant : state.BindingInvariant)
    (member : next ∈ (environmentStep timeouts state command).support) :
    next.BindingInvariant := by
  classical
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at member
      subst next
      exact invariant.copy rfl rfl rfl
  | executeSample event =>
      by_cases ready : state.config.cut.Ready event
      · cases view : nodeView graph event with
        | bind | resolve =>
            have stepEq : environmentStep timeouts state (.executeSample event) =
                PMF.pure state := by
              apply environmentStep_executeSample_of_nonsample timeouts state event ready
              intro samplePayload law sampleOutputEq sampleCodeEq sampleEq
              rw [view] at sampleEq
              cases sampleEq
            rw [stepEq] at member
            simp only [PMF.mem_support_pure_iff _ _] at member
            subst next
            exact invariant
        | sample payload law outputEq codeEq =>
            rw [environmentStep_executeSample_eq timeouts state event ready payload law
              outputEq codeEq view, PMF.support_map, Set.mem_image] at member
            obtain ⟨config, configMem, rfl⟩ := member
            apply bindingInvariant_of_nonbinding_step
              (next := { state with
                config := config
                activatedAt := State.refreshActivated config state.clock state.activatedAt })
              invariant event ready
              (cast (congrArg EventField.Action outputEq.symm) PUnit.unit) configMem rfl rfl
            intro owner bindingPayload bindingEq
            rw [outputEq] at bindingEq
            cases bindingEq
      · have stepEq : environmentStep timeouts state (.executeSample event) =
            PMF.pure state := by
          exact environmentStep_executeSample_of_not_ready timeouts state event ready
        rw [stepEq] at member
        simp only [PMF.mem_support_pure_iff _ _] at member
        subst next
        exact invariant
  | expire event =>
      by_cases ready : state.config.cut.Ready event
      · cases activated : state.activatedAt event with
        | none =>
            rw [environmentStep_expire_of_not_activated timeouts state event ready activated]
              at member
            simp only [PMF.mem_support_pure_iff _ _] at member
            subst next
            exact invariant
        | some entered =>
            by_cases due : timeouts.duration event ≤ state.clock - entered
            · cases view : nodeView graph event with
              | sample payload law outputEq codeEq =>
                  rw [environmentStep_expire_sample_eq timeouts state event ready entered
                    activated due payload law outputEq codeEq view] at member
                  simp only [PMF.mem_support_pure_iff _ _] at member
                  subst next
                  exact invariant
              | bind owner payload outputEq codeEq =>
                  rw [environmentStep_expire_bind_eq timeouts state event ready entered
                    activated due owner payload outputEq codeEq view] at member
                  simp only [PMF.mem_support_pure_iff _ _] at member
                  subst next
                  apply invariant.complete_of_no_success
                  intro newOwner newPayload newEq value
                  have kinds : EventField.binding owner payload =
                      .binding newOwner newPayload := outputEq.symm.trans newEq
                  cases kinds
                  simp
              | resolve owner payload binding checks outputEq codeEq =>
                  rw [environmentStep_expire_resolve_eq timeouts state event ready entered
                    activated due owner payload binding checks outputEq codeEq view] at member
                  simp only [PMF.mem_support_pure_iff _ _] at member
                  subst next
                  apply invariant.complete_nonbinding
                  intro bindingOwner bindingPayload bindingEq
                  rw [outputEq] at bindingEq
                  cases bindingEq
            · rw [environmentStep_expire_of_not_due timeouts state event ready entered
                activated due] at member
              simp only [PMF.mem_support_pure_iff _ _] at member
              subst next
              exact invariant
      · rw [environmentStep_expire_of_not_ready timeouts state event ready] at member
        simp only [PMF.mem_support_pure_iff _ _] at member
        subst next
        exact invariant

/-- Freezing a submitted handle preserves every previously accepted opening. -/
theorem submitStep_bindingInvariant (state : State graph)
    (invariant : state.BindingInvariant) (who : Player) (packet : Payload graph) :
    (submitStep state who packet).BindingInvariant := by
  refine ⟨submitStep_associationInvariant state who packet invariant.toAssociationInvariant,
    invariant.accepted_typed, invariant.accepted_injective, ?_⟩
  intro owner payload ref value stored
  obtain ⟨candidate, accepted, owned, meaning⟩ := invariant.success_provenance ref value stored
  refine ⟨candidate, accepted, owned, ?_⟩
  rw [submitStep_lookup_of_not_fresh state who packet candidate]
  · exact meaning
  · simp [meaning]

namespace State

/-- Automatic failure introduces no successful binding and retains all
accepted immutable handle associations. -/
theorem BindingInvariant.completeAutomatic {state : State graph}
    (invariant : state.BindingInvariant) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    (state.completeAutomatic event eligible).BindingInvariant := by
  obtain ⟨owner, acting, _inactive⟩ := eligible.owned
  change (state.completeFailure event eligible.1).BindingInvariant
  cases view : nodeView graph event with
  | bind actor payload outputEq codeEq =>
      rw [completeFailure, view]
      apply invariant.complete_of_no_success
      intro newOwner newPayload newEq value
      have kinds : EventField.binding actor payload = .binding newOwner newPayload :=
        outputEq.symm.trans newEq
      cases kinds
      simp
  | resolve actor payload binding checks outputEq codeEq =>
      rw [completeFailure, view]
      apply invariant.complete_nonbinding
      intro bindingOwner bindingPayload bindingEq
      rw [outputEq] at bindingEq
      cases bindingEq
  | sample payload law outputEq codeEq =>
      have ownerless : graph.actor? event = none :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      rw [ownerless] at acting
      cases acting

/-- Every bounded automatic-completion trace preserves binding provenance. -/
theorem BindingInvariant.drainFuel {state : State graph} (invariant : state.BindingInvariant)
    (fuel : Nat) : (drainFuel fuel state).BindingInvariant :=
  drainFuel_induction (fun current => current.BindingInvariant)
    (fun _ event eligible valid => valid.completeAutomatic event eligible) fuel state invariant

/-- Draining automatic completions preserves exact immutable binding provenance. -/
theorem BindingInvariant.drain {state : State graph} (invariant : state.BindingInvariant) :
    state.drain.BindingInvariant :=
  invariant.drainFuel state.config.remaining

end State

end Vegas.EventGraphRuntime
