module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Menu.Canonical
public import Vegas.Ledger.Menu.BoundedValues
public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Client.OwnFreshCalls
public import Vegas.Ledger.Client.Turn
public import Interaction.ReactiveRecovery

@[expose] public section

/-! # Prescribed policy support on retained service histories

Canonical responses are bounded raw responses. Authentic opening packets carry
values from successful stored bindings and handles from the native accepted
table. These local bounds do not depend on a publication guard succeeding.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

variable [Fintype Player]

/-- The retained menu uses only bounded raw responses. -/
theorem canonicalMenu_in_raw (bounds : MessageBounds graph) :
    (bounds.canonicalMenu timeouts leaks).IncludedIn
      (bounds.rawMenu timeouts leaks) := by
  intro who past view response member
  obtain ⟨original, allowed, normal⟩ :=
      (reactiveNormalization timeouts leaks).menu_mem
      (bounds.rawMenu timeouts leaks) who past view response |>.mp
      (bounds.canonicalActions_effective timeouts leaks who past view member)
  rw [← normal]
  exact bounds.rawMenu_closed timeouts leaks who past view
      original allowed

omit [Fintype Player] in
/-- An authentic opening uses the covered binding value and an admitted accepted
handle, regardless of the eventual publication guard result. -/
theorem resolutionPacket_allowed
    (bounds : MessageBounds graph)
    (execution : (app).Execution)
    (valid : execution.application.BindingInvariant)
    (values : bounds.CandidateValues execution.application)
    (handles : bounds.AcceptedHandles execution.application)
    (who : Player) (event : graph.EventId) (payload : L.Ty)
    (binding : EventGraph.FieldRef graph.layout (.binding who payload))
    (checks : List (EventGraph.GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (choice : graph.Action event) (packet : Payload graph)
    (sent : reactiveResolutionPacket who event payload binding checks outputEq
      choice (execution.observe (app) who).application =
          some packet) :
    bounds.AllowsPacket packet := by
  rcases reactiveResolutionPacket_shape who event payload binding checks outputEq choice
      (execution.observe (app) who).application with
    ⟨candidate, raw, opened⟩ | quiet
  · have same : packet = .opening event candidate raw := Option.some.inj (sent.symm.trans opened)
    subst packet
    obtain ⟨_active, _disclose, _named, value, stored, accepted, _owned, rawEq⟩ :=
      reactiveResolutionPacket_opening_spec who event payload binding checks outputEq choice
        (execution.observe (app) who).application event
        candidate raw opened
    subst raw
    refine ⟨handles binding.field candidate accepted, ?_⟩
    apply bounds.binding_value_covered execution.application valid values binding value
    change binding.get? (graph.playerStore who
      execution.application.config.store) = some (.success value) at stored
    rwa [binding.get?_playerStore who execution.application.config.store rfl] at stored
  · rw [quiet] at sent
    cases sent

/-- Encoding a canonical decision uses the local counted slot and its bound.
The slot may be justified by a global budget or by an invariant of a smaller
response menu. -/
theorem canonicalServiceDecision_of_counted_slot
    (bounds : MessageBounds graph) (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (inputs.map State.initial).support, bounds.CandidateValues state)
    (who : Player)
    {horizon remaining : Nat}
    {scheduler : (app).Scheduler}
    (execution : (app).Execution)
    (trace : ((bounds.rawMenu timeouts leaks).protocol
      (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨remaining, some who, execution⟩))
    (counted : execution.application.publicView.bindingCount who < bounds.candidateCount)
    (selected : canonicalFreshSlot who
      (execution.observe (app) who).application =
        some (execution.application.publicView.bindingCount who))
    (event : graph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (timely : execution.application.publicView.WithinDeadline timeouts event)
    (unsent : eventRecorded timeouts leaks (execution.logs who) event = false)
    (choice : graph.Action event) :
    canonicalServiceDecision timeouts leaks who (execution.logs who)
      (execution.observe (app) who) event choice ∈
      bounds.canonicalActions timeouts leaks who
        (execution.logs who)
        (execution.observe (app) who) := by
  classical
  have rawTrace := (bounds.rawMenu timeouts leaks).toRawTrace
    (inputs.map State.initial) horizon scheduler trace
  have facts := legalFacts timeouts leaks inputs horizon scheduler _ rawTrace
  have values := bounds.candidateValues_raw_history timeouts leaks
    (inputs.map State.initial) horizon scheduler initialCovered trace
  have boundedTrace := trace
  have handles := bounds.executionHandles_raw_history timeouts leaks
    inputs horizon scheduler boundedTrace
  have readyView := (PublicView.ownTurn?_spec _ who event turn).1
  have owned := (PublicView.ownTurn?_spec _ who event turn).2
  by_cases inactive : who ∈ execution.application.config.disqualified
  · rw [canonicalServiceDecision_disqualified timeouts leaks who
      (execution.logs who) (execution.observe (app) who)
      event choice inactive]
    exact bounds.silence_canonical timeouts leaks who _ _
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have ownerless := nodeView_sample_actor outputEq codeEq
      rw [owned] at ownerless
      cases ownerless
  | bind actor payload outputEq codeEq =>
      have actorEq : actor = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      subst actorEq
      obtain ⟨result, rfl⟩ : ∃ result : Option (PublicationResult (L.Val payload)),
          choice = cast (congrArg EventGraph.EventField.Action outputEq.symm) result :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) choice, by simp⟩
      cases result with
      | none =>
          rw [canonicalServiceDecision_binding_none timeouts leaks
            actor _ _ event actor payload outputEq codeEq node]
          exact bounds.silence_canonical timeouts leaks actor _ _
      | some result =>
          apply bounds.canonical_decision_retained timeouts leaks
            actor _ _ event _ turn owned readyView timely unsent
          · simp only [MessageBounds.canonicalChoices, node]
            apply Finset.mem_image.mpr
            refine ⟨some result, ?_, rfl⟩
            cases result with
            | failure => simp [MessageBounds.bindingChoices]
            | success value =>
                apply Finset.mem_union_right
                apply Finset.mem_image.mpr
                refine ⟨value, (bounds.typedValues_mem payload value).mpr ?_, rfl⟩
                refine ⟨⟨payload, value⟩, ?_, Raw.as?_mk payload value⟩
                have all := covered event
                rw [outputEq] at all
                exact all value
          · rw [canonicalServiceDecision_binding timeouts leaks
              actor
              (execution.logs actor)
              (execution.observe (app) actor) event payload
              outputEq codeEq node inactive _ selected result]
            rw [← reactiveBinding_normal_of_fresh timeouts leaks
              actor
              (execution.logs actor)
              (execution.observe (app) actor) event payload
              result _ (canonicalFreshSlot_spec actor _ _ selected)]
            apply bounds.binding_normalized_available timeouts leaks
              actor _ _ event payload result _ counted
            intro value _
            have all := covered event
            rw [outputEq] at all
            exact all value
  | resolve actor payload binding checks outputEq codeEq =>
      have actorEq : actor = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst actorEq
      obtain ⟨disclose, rfl⟩ : ∃ disclose : Bool,
          choice = cast (congrArg EventGraph.EventField.Action outputEq.symm) disclose :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) choice, by simp⟩
      apply bounds.canonical_resolution_retained timeouts leaks
        actor _ _ event actor payload binding checks outputEq codeEq node turn owned readyView
          timely unsent disclose
      exact resolutionPacket_allowed bounds execution facts.binding values handles.1
        actor event payload binding checks outputEq _

/-- Every source action, including omission and opaque binding admission, has a
bounded canonical response when the counted prepared slot is available. -/
theorem canonicalServiceDecision_of_slots
    (bounds : MessageBounds graph) (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (inputs.map State.initial).support, bounds.CandidateValues state)
    (capacity : graph.order.eventCount ≤ bounds.candidateCount)
    (who : Player)
    {horizon remaining : Nat}
    {scheduler : (app).Scheduler}
    (execution : (app).Execution)
    (trace : ((bounds.rawMenu timeouts leaks).protocol
      (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨remaining, some who, execution⟩))
    (atTurn : OwnSubmissionsAtTurn timeouts leaks execution who)
    (valid : CanonicalSlotsUsed timeouts leaks execution who)
    (event : graph.EventId)
    (ownerSolitary : graph.OwnerSolitary event)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (timely : execution.application.publicView.WithinDeadline timeouts event)
    (unsent : eventRecorded timeouts leaks (execution.logs who) event = false)
    (choice : graph.Action event) :
    canonicalServiceDecision timeouts leaks who (execution.logs who)
      (execution.observe (app) who) event choice ∈
      bounds.canonicalActions timeouts leaks who
        (execution.logs who)
        (execution.observe (app) who) := by
  have rawTrace := (bounds.rawMenu timeouts leaks).toRawTrace
    (inputs.map State.initial) horizon scheduler trace
  obtain ⟨counted, _, selected⟩ := canonicalSlot_resources_of_used timeouts leaks bounds capacity
      rawTrace who
    atTurn valid event ownerSolitary turn unsent
  exact canonicalServiceDecision_of_counted_slot bounds covered initialCovered who
    execution trace counted selected event turn timely unsent choice

end Vegas
