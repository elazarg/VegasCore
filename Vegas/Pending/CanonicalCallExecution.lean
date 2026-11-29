module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveAcceptedOutput
public import Vegas.Pending.ReactiveCanonicalDecision

@[expose] public section

/-! # Executing a canonical call on the state where it was sent -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

local notation "App" => reactiveApplication timeouts leaks

private theorem accepted_step (state submitted : State graph)
    (same : submitted.config = state.config)
    (who : Player) (event : graph.EventId) (ready : state.config.cut.Ready event)
    (owned : graph.actor? event = some who) (active : who ∉ state.config.defaulted)
    (action : graph.Action event) (message : Message Player (WitnessedPacket graph))
    (token : message.payload.tokenValid = true)
    (output : (graph.outputLayout event).Value)
    (witness : AcceptanceWitness event message state.config action output submitted)
    (native : State graph)
    (accepted : handle timeouts submitted ⟨message.id, message.payload.call⟩ = some native) :
    (App).handle submitted message = some native.drain ∧
      state.config.step event ready action = PMF.pure native.config := by
  refine ⟨?_, ?_⟩
  · rw [reactiveApplication_handle_of_tokenValid timeouts leaks _ _ token, accepted]
    rfl
  · obtain ⟨_, _, result⟩ := witness.complete timeouts same accepted
    rw [result, witness.step_eq_pure same ready who owned active]

/-- When the application has no intervening configuration change, including
a timely canonical submission performs exactly the owner's graph step.
The native runtime can then drain automatic default completions. -/
theorem canonicalReactiveDecision_accepts
    (state : State graph) (valid : state.BindingInvariant)
    (who : Player) (serial : Nat) (known : List (Message Player (WitnessedPacket graph)))
    (event : graph.EventId) (ready : state.config.cut.Ready event)
    (owned : graph.actor? event = some who) (active : who ∉ state.config.defaulted)
    (timely : state.WithinDeadline timeouts event)
    (action : graph.Action event) (material : WitnessedSubmission graph)
    (sends : (canonicalReactiveDecision timeouts leaks who event action
      (state.playerView who)).transmission = some material) :
    let submitted := (App).submit state who material
    let message : Message Player (WitnessedPacket graph) :=
      ⟨(who, serial), (App).packet submitted who known material⟩
    ∃ native : State graph, (App).handle submitted message = some native.drain ∧
      state.config.step event ready action = PMF.pure native.config := by
  have live : who ∉ (state.playerView who).publicView.observation.defaulted := active
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have chance := nodeView_sample_actor outputEq codeEq
      rw [owned] at chance
      cases chance
  | bind owner payload outputEq codeEq =>
      have sameOwner := Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      subst owner
      obtain ⟨choice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
          action = cast (congrArg EventField.Action outputEq.symm) choice :=
        ⟨cast (congrArg EventField.Action outputEq) action, by simp⟩
      cases choice with
      | none =>
          simp only [canonicalReactiveDecision, ite_eq_right live, node, cast_cast, cast_eq,
            Option.bind_none, reduceCtorEq] at sends
      | some result =>
          cases selected : canonicalFreshSlot who (state.playerView who) with
          | none =>
              simp only [canonicalReactiveDecision, ite_eq_right live, node, cast_cast,
                cast_eq, Option.bind_some, selected, Option.map_none, reduceCtorEq] at sends
          | some slot =>
              let candidate : Handle graph := (who, .prepared slot)
              let call := (bindingSubmission who event payload result slot).call
              have materialEq : (some (bindingSubmission who event payload result slot) :
                  Option (App).Submission) =
                  some material := by
                simpa only [canonicalReactiveDecision, ite_eq_right live, node, cast_cast,
                  cast_eq, Option.bind_some, selected, Option.map_some]
                  using sends
              cases Option.some.inj materialEq
              let submitted := (App).submit state who ⟨call, .none⟩
              let message : Message Player (WitnessedPacket graph) :=
                ⟨(who, serial), (App).packet submitted who known ⟨call, .none⟩⟩
              have fresh : state.candidates.lookup candidate = .fresh :=
                canonicalFreshSlot_spec who _ slot selected
              have vacant : state.accepted (.inr event) = none := by
                cases association : state.accepted (.inr event) with
                | none => rfl
                | some handle =>
                    exact (ready.1 (valid.accepted_complete event handle association)).elim
              have unused : state.HandleUnused candidate :=
                fun field association => valid.accepted_fixed field _ association fresh
              have sameView : submitted.publicView = state.publicView :=
                reactiveApplication_submit_publicView timeouts leaks state who ⟨call, .none⟩
              have sameConfig : submitted.config = state.config := by
                change (submitStep (call.register state who) who call.packet).config = _
                rw [submitStep_config, (call.register_facts who state).1]
              have sameAccepted : submitted.accepted = state.accepted :=
                congrArg PublicView.accepted sameView
              have submittedInTime : submitted.WithinDeadline timeouts event := by
                change submitted.publicView.WithinDeadline timeouts event
                rw [sameView]
                exact timely
              have meaning : submitted.bindingResult candidate payload = result :=
                submit_commitment_bindingResult state who event payload result slot fresh
              have body : message.payload = ⟨.commitment event candidate, none, some ⟨event⟩⟩ := by
                change (App).packet submitted who known ⟨call, .none⟩ = _
                rw [reactiveApplication_packet_none]
                exact congrArg _ (state.publicView_tokenFor_of_ready _ event rfl ready)
              have witness : AcceptanceWitness event message state.config
                  (cast (congrArg EventField.Action outputEq.symm) (some result))
                  (cast (congrArg EventField.Value outputEq.symm) result) submitted := by
                refine Or.inl ⟨candidate, who, payload, outputEq, ?_, ?_, ?_, ?_⟩
                · rw [body]
                · exact submitStep_commitment_fixed _ who event (.prepared slot)
                · rw [meaning]
                · rw [meaning]
              have native := handle_commitment_eq timeouts submitted (who, serial) event candidate
                who payload outputEq codeEq node (by rwa [sameConfig]) submittedInTime
                (by rwa [sameConfig]) rfl rfl (by rwa [sameAccepted])
                (fun field associated => unused field
                  (by simpa only [sameAccepted] using associated))
              have token : message.payload.tokenValid = true := by
                rw [body]
                exact WitnessedPacket.tokenValid_commitment _ _ _
              have wire : message.payload.call = .commitment event candidate :=
                congrArg WitnessedPacket.call body
              rw [← wire] at native
              exact ⟨_, accepted_step timeouts leaks state submitted sameConfig who event ready
                owned active _ message token _ witness _ native⟩
  | resolve owner payload binding checks outputEq codeEq =>
      have sameOwner := Option.some.inj
        ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst owner
      simp only [canonicalReactiveDecision, ite_eq_right live, node] at sends
      rcases reactiveResolutionPacket_shape who event payload binding checks outputEq action
          (state.playerView who) with ⟨candidate, raw, packet⟩ | packet
      · obtain ⟨_, disclosed, _, value, localStored, associated, author, rawEq⟩ :=
          reactiveResolutionPacket_opening_spec who event payload binding checks outputEq action
            (state.playerView who) event candidate raw packet
        subst raw
        have materialEq : material = (disclosureSubmission
            (.opening event candidate ⟨payload, value⟩)).normalizeReactive
              who (state.playerView who) [] := by
          rw [packet, Option.map_some] at sends
          exact (Option.some.inj sends).symm
        have call : material.call.packet = .opening event candidate ⟨payload, value⟩ := by
          rw [materialEq]
          exact Submission.normalizeReactive_packet _ _ _
        have unchanged : (App).submit state who material = state := by
          change submitStep (material.call.register state who) who material.call.packet = state
          cases material with
          | mk material evidence =>
              cases material with
              | mk payload opening =>
                  change payload = _ at call
                  rw [call]
                  rfl
        have stored : binding.get? state.config.store = some (.success value) := by
          change binding.get? (graph.playerStore who state.config.store) = _ at localStored
          rwa [binding.get?_playerStore who state.config.store rfl] at localStored
        obtain ⟨fixed, indexed, _, verified⟩ := valid.success_provenance binding value stored
        have sameCandidate : fixed = candidate := Option.some.inj (indexed.symm.trans associated)
        subst fixed
        have actionEq : action = cast (congrArg EventField.Action outputEq.symm) true := by
          rw [← disclosed, cast_cast, cast_eq]
        have defined := EventCode.resolveOutput?_isSome binding checks true state.config.store
          (fun field read => state.config.read_available ready (by
            rw [← EventCode.readFields_cast outputEq (graph.nodes event), codeEq]
            exact read))
        let result := (EventCode.resolveOutput? binding checks true state.config.store).get defined
        have resolved : EventCode.resolveOutput? binding checks true state.config.store =
            some result := (Option.some_get defined).symm
        let message : Message Player (WitnessedPacket graph) :=
          ⟨(who, serial), (App).packet ((App).submit state who material) who known material⟩
        have tag : message.payload.token = some ⟨event⟩ := by
          change ((App).packet ((App).submit state who material) who known material).token = _
          rw [reactiveApplication_packet_token, call]
          exact state.publicView_tokenFor_of_ready _ event rfl ready
        have wire : message.payload.call = .opening event candidate ⟨payload, value⟩ := call
        have token : message.payload.tokenValid = true :=
          (WitnessedPacket.tokenValid_iff _).mpr ⟨event, by rw [wire]; rfl, tag⟩
        have witness : AcceptanceWitness event message state.config action
            (cast (congrArg EventField.Value outputEq.symm) result) state :=
          Or.inr ⟨candidate, ⟨payload, value⟩, who, payload, binding, checks, outputEq, codeEq,
            result, wire, node, resolved, actionEq, rfl⟩
        have native := handle_opening_eq timeouts state (who, serial) event candidate
          who payload binding checks outputEq codeEq node ready timely active rfl author
          associated value verified stored result resolved
        rw [← wire] at native
        have moved := accepted_step timeouts leaks state state rfl who event ready owned active
          action message token _ witness _ native
        refine ⟨_, ?_, moved.2⟩
        change (App).handle ((App).submit state who material) message = _
        rw [unchanged]
        exact moved.1
      · rw [packet] at sends
        cases sends

end Vegas.EventGraphRuntime
