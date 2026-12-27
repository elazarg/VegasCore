module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Menu.Canonical
public import Vegas.Ledger.Menu.BoundedValues
public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Client.OwnFreshPackets
public import Vegas.Ledger.Client.Turn
public import Interaction.Policy.Recovery

@[expose] public section

/-! # Prescribed policy support on retained histories

Canonical responses are bounded raw responses. Authentic opening packets carry
values from successful stored bindings and handles from the ledger accepted
table. These local bounds do not depend on a publication guard succeeding.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

variable [Fintype Player]

/-- The retained menu uses only bounded raw responses. -/
theorem canonicalMenu_in_raw (bounds : MessageBounds graph) :
    (bounds.canonicalMenu deadlines leaks).IncludedIn
      (bounds.rawMenu deadlines leaks) := by
  intro who past view response member
  obtain ⟨original, allowed, normal⟩ :=
      (reactiveNormalization deadlines leaks).menu_mem
      (bounds.rawMenu deadlines leaks) who past view response |>.mp
      (bounds.canonicalActions_effective deadlines leaks who past view member)
  rw [← normal]
  exact bounds.rawMenu_closed deadlines leaks who past view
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
    (choice : graph.Action event) (packet : Packet graph)
    (sent : reactiveResolutionPacket who event payload binding checks outputEq
      choice (execution.observe (app) who).application =
          some packet) :
    bounds.AllowsPacket packet := by
  rcases reactiveResolutionPacket_shape who event payload binding checks outputEq choice
      (execution.observe (app) who).application with
    ⟨candidate, raw, opened⟩ | quiet
  · have same : packet = .opening event candidate raw := Option.some.inj (sent.symm.trans opened)
    subst packet
    obtain ⟨_active, _attempt, _named, value, stored, accepted, _owned, rawEq⟩ :=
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
theorem canonicalResponse_of_counted_slot
    (bounds : MessageBounds graph) (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (inputs.map State.initial).support, bounds.CandidateValues state)
    (who : Player)
    {horizon remaining : Nat}
    {builder : (app).Builder}
    (execution : (app).Execution)
    (trace : ((bounds.rawMenu deadlines leaks).protocol
      (inputs.map State.initial) horizon builder).Trace
      (some ⟨remaining, some who, execution⟩))
    (counted : execution.application.publicView.bindingCount who < bounds.candidateCount)
    (selected : canonicalFreshSlot who
      (execution.observe (app) who).application =
        some (execution.application.publicView.bindingCount who))
    (event : graph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (meets : execution.application.publicView.WithinDeadline deadlines event)
    (unsent : eventRecorded deadlines leaks (execution.logs who) event = false)
    (choice : graph.Action event) :
    canonicalResponse deadlines leaks who (execution.logs who)
      (execution.observe (app) who) event choice ∈
      bounds.canonicalActions deadlines leaks who
        (execution.logs who)
        (execution.observe (app) who) := by
  classical
  have rawTrace := (bounds.rawMenu deadlines leaks).toRawTrace
    (inputs.map State.initial) horizon builder trace
  have facts := legalFacts deadlines leaks inputs horizon builder _ rawTrace
  have values := bounds.candidateValues_raw_history deadlines leaks
    (inputs.map State.initial) horizon builder initialCovered trace
  have boundedTrace := trace
  have handles := bounds.executionHandles_raw_history deadlines leaks
    inputs horizon builder boundedTrace
  have readyView := (PublicView.ownTurn?_spec _ who event turn).1
  have owned := (PublicView.ownTurn?_spec _ who event turn).2
  by_cases inactive : who ∈ execution.application.config.disqualified
  · rw [canonicalResponse_disqualified deadlines leaks who
      (execution.logs who) (execution.observe (app) who)
      event choice inactive]
    exact bounds.silence_canonical deadlines leaks who _ _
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
          rw [canonicalResponse_binding_none deadlines leaks
            actor _ _ event actor payload outputEq codeEq node]
          exact bounds.silence_canonical deadlines leaks actor _ _
      | some result =>
          apply bounds.canonical_decision_retained deadlines leaks
            actor _ _ event _ turn owned readyView meets unsent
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
          · rw [canonicalResponse_binding deadlines leaks
              actor
              (execution.logs actor)
              (execution.observe (app) actor) event payload
              outputEq codeEq node inactive _ selected result]
            rw [← reactiveBinding_normal_of_fresh deadlines leaks
              actor
              (execution.logs actor)
              (execution.observe (app) actor) event payload
              result _ (canonicalFreshSlot_spec actor _ _ selected)]
            apply bounds.binding_normalized_available deadlines leaks
              actor _ _ event payload result _ counted
            intro value _
            have all := covered event
            rw [outputEq] at all
            exact all value
  | resolve actor payload binding checks outputEq codeEq =>
      have actorEq : actor = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst actorEq
      obtain ⟨attempt, rfl⟩ : ∃ attempt : Bool,
          choice = cast (congrArg EventGraph.EventField.Action outputEq.symm) attempt :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) choice, by simp⟩
      apply bounds.canonical_resolution_retained deadlines leaks
        actor _ _ event actor payload binding checks outputEq codeEq node turn owned readyView
          meets unsent attempt
      exact resolutionPacket_allowed bounds execution facts.binding values handles.1
        actor event payload binding checks outputEq _

/-- Every source action, including omission and opaque binding admission, has a
bounded canonical response when the counted prepared slot is available. -/
theorem canonicalResponse_of_slots
    (bounds : MessageBounds graph) (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (inputs.map State.initial).support, bounds.CandidateValues state)
    (capacity : graph.order.eventCount ≤ bounds.candidateCount)
    (who : Player)
    {horizon remaining : Nat}
    {builder : (app).Builder}
    (execution : (app).Execution)
    (trace : ((bounds.rawMenu deadlines leaks).protocol
      (inputs.map State.initial) horizon builder).Trace
      (some ⟨remaining, some who, execution⟩))
    (atTurn : OwnSubmissionsAtTurn deadlines leaks execution who)
    (valid : CanonicalSlotsUsed deadlines leaks execution who)
    (event : graph.EventId)
    (ownerSolitary : graph.OwnerSolitary event)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (meets : execution.application.publicView.WithinDeadline deadlines event)
    (unsent : eventRecorded deadlines leaks (execution.logs who) event = false)
    (choice : graph.Action event) :
    canonicalResponse deadlines leaks who (execution.logs who)
      (execution.observe (app) who) event choice ∈
      bounds.canonicalActions deadlines leaks who
        (execution.logs who)
        (execution.observe (app) who) := by
  have rawTrace := (bounds.rawMenu deadlines leaks).toRawTrace
    (inputs.map State.initial) horizon builder trace
  obtain ⟨counted, _, selected⟩ := canonicalSlot_resources_of_used deadlines leaks bounds capacity
      rawTrace who
    atTurn valid event ownerSolitary turn unsent
  exact canonicalResponse_of_counted_slot bounds covered initialCovered who
    execution trace counted selected event turn meets unsent choice

end Vegas
