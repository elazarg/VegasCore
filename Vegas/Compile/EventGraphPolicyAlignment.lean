module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphCanonical
public import Vegas.Compile.EventGraphPolicyBacktranslation
public import GameTheory.Math.Probability.ConditionalObservation
public import GameTheory.Math.Probability.ExpectationConditioning

@[expose] public section

/-! # Canonical policy backtranslation law

Recompiling the source policy obtained from one arbitrary graph policy agrees
with that graph policy at every reachable canonical decision.  Consequently a
canonical unilateral graph deviation has exactly the source execution law of
its setup-uniform backtranslation.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

/-- Source profile replacement commutes exactly with policy compilation. -/
theorem compileEventProfile_update
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (profile : BehavioralProfile program)
    (who : Player) (replacement : BehavioralPolicy who program) :
    compileEventProfile program
        (Profile.update (sig := SourceProgram.gameSignature program)
          profile who replacement) =
      Profile.update (sig := (toInformationGraph program).gameSignature)
        (compileEventProfile program profile) who
        (compileEventPolicy program who replacement) := by
  funext owner
  by_cases same : owner = who
  · subst owner
    simp [compileEventProfile, Profile.update_same]
  · simp [compileEventProfile, Profile.update_of_ne _ _ same]

/-- At a reachable canonical decision, recompiling an arbitrary graph
policy's source backtranslation yields its original graph kernel. -/
private theorem compilePolicyTable_backtranslate_eq
    {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
    (whole : SourceProgram Player L wholeΓ wholeOpen)
    (who : Player)
    (replacement : (toInformationGraph whole).BehavioralPolicy who) :
    ∀ {Γ : SourceCtx Player L} {openNames : Finset VarId}
      (program : SourceProgram Player L Γ openNames)
      (refs : ContextRefs (graphLayout whole) Γ)
      (embedding : OutputEmbedding (inputLayout wholeΓ) (outputLayout whole) program)
      (_refsBefore : ContextRefsBefore refs embedding)
      (suffixOffset : Nat),
      (actorEq : ∀ index,
        (toInformationGraph whole).actor? (embedding.event index) =
          eventOwner? program index) →
      (rankEq : ∀ index, (embedding.event index).val = suffixOffset + index.val) →
      refs.CoversPrefix whole suffixOffset →
      ∀ (inputs : (toInformationGraph whole).Inputs)
        (config : (toInformationGraph whole).Config),
      config.Reachable inputs →
      ∀ (selectedOffset : Nat), config.cut.IsPrefix selectedOffset →
      ∀ (index : Fin (eventCount program)),
      (rank : (embedding.event index).val = selectedOffset) →
      (ready : config.cut.Ready (embedding.event index)) →
      (actor : (toInformationGraph whole).actor?
        (embedding.event index) = some who) →
      (active : who ∉ config.disqualified) →
      compilePolicyTable program refs embedding.ref who
          (backtranslatePolicyTable whole who replacement program refs
            embedding actorEq)
          index ((toInformationGraph whole).playerObserve who config).store config.disqualifications
          (decodeCompletions whole
            ((toInformationGraph whole).playerObserve who config).ownActions) =
        cast (congrArg PMF
          (congrArg Vegas.EventGraph.EventField.Action (embedding.layout_eq index)))
          (replacement (embedding.event index) actor
            ((toInformationGraph whole).playerObserve who config) active) := by
  intro Γ openNames program
  induction program with
  | ret payoffs =>
      intro refs embedding refsBefore
        suffixOffset actorEq rankEq covered inputs config reachable selectedOffset ordered index
      exact nomatch index
  | sample name fresh law next ih =>
      intro refs embedding refsBefore
        suffixOffset actorEq rankEq covered inputs config reachable selectedOffset ordered index
      refine Fin.cases ?_ (fun tail => ?_) index <;> intro rank ready actor active
      · let headIndex : Fin (eventCount (.sample name fresh law next)) :=
          ⟨0, by simp [eventCount]⟩
        have ownerless : (toInformationGraph whole).actor?
            (embedding.event headIndex) = none := by
          simpa [headIndex, eventOwner?] using actorEq headIndex
        have strategic : (toInformationGraph whole).actor?
            (embedding.event headIndex) = some who := by
          simpa [headIndex] using actor
        rw [strategic] at ownerless
        contradiction
      · let headIndex : Fin (eventCount (.sample name fresh law next)) :=
          ⟨0, by simp [eventCount]⟩
        let tailEmbedding := embedding.tail next (by simp [eventCount]) (fun _ => rfl)
        let tailRefs := refs.cons (name := name) (cell := .publicData _)
          (embedding.ref headIndex)
        have tailRefsBefore : ContextRefsBefore tailRefs tailEmbedding := by
          exact refsBefore.tail_cons next (by simp [eventCount]) (fun _ => rfl) _ rfl
        have tailActorEq : ∀ current,
            (toInformationGraph whole).actor? (tailEmbedding.event current) =
              eventOwner? next current := by
          intro current
          simpa [tailEmbedding, OutputEmbedding.tail, eventOwner?, eventCount,
            Fin.cases_succ] using actorEq (Fin.succ current)
        have tailRankEq : ∀ current,
            (tailEmbedding.event current).val = suffixOffset + 1 + current.val := by
          intro current
          have indexEq : Fin.cast (by simp) (Fin.succ current) =
              Fin.succ current := Fin.ext rfl
          simpa [tailEmbedding, OutputEmbedding.tail, indexEq, Nat.add_assoc,
            Nat.add_comm 1 current.val] using rankEq (Fin.succ current)
        have headRank : (embedding.event headIndex).val = suffixOffset := by
          simpa [headIndex] using rankEq headIndex
        have tailCovered : tailRefs.CoversPrefix whole (suffixOffset + 1) :=
          covered.cons whole (tailRefs.get HasVar.here) (embedding.event headIndex)
            rfl headRank
        have current :=
          ih tailRefs tailEmbedding tailRefsBefore (suffixOffset + 1)
            tailActorEq tailRankEq tailCovered inputs config reachable selectedOffset
            ordered tail rank ready actor active
        have outputsEq : (fun remaining => embedding.ref (Fin.succ remaining)) =
            tailEmbedding.ref := by
          funext remaining
          rfl
        rw [← outputsEq] at current
        simpa [headIndex, tailEmbedding, tailRefs, OutputEmbedding.tail,
          OutputEmbedding.ref,
          eventCount, Fin.cases_succ, compilePolicyTable, backtranslatePolicyTable,
          outputLayout] using current
  | commit name owner fresh guard next ih =>
      intro refs embedding refsBefore
        suffixOffset actorEq rankEq covered inputs config reachable selectedOffset ordered index
      refine Fin.cases ?_ (fun tail => ?_) index <;> intro rank ready actor active
      · let headIndex : Fin (eventCount (.commit name owner fresh guard next)) :=
          ⟨0, by simp [eventCount]⟩
        have headActor : (toInformationGraph whole).actor?
            (embedding.event headIndex) = some who := by
          simpa [headIndex] using actor
        have ownerEq : owner = who := by
          have this : eventOwner? (.commit name owner fresh guard next) headIndex =
              some who := actorEq headIndex ▸ headActor
          simpa [headIndex, eventOwner?] using this
        have headRank : (embedding.event headIndex).val = suffixOffset := by
          simpa [headIndex] using rankEq headIndex
        have selectedRank : (embedding.event headIndex).val = selectedOffset := by
          simpa [headIndex] using rank
        have offsetEq : selectedOffset = suffixOffset := by omega
        rw [offsetEq] at ordered
        have headReady : config.cut.Ready (embedding.event headIndex) := by
          simpa [headIndex] using ready
        obtain ⟨sourceObservation, decodedStore⟩ :=
          exists_decodeObservation_of_prefix whole refs embedding
            refsBefore headIndex suffixOffset config ordered headRank who
        let view : DecisionView who _ :=
          ⟨sourceObservation, config.disqualifications, decodeCompletions whole
            ((toInformationGraph whole).playerObserve who config).ownActions⟩
        have encoded := encodeDecisionView?_decodeActual_eq
          whole refs suffixOffset covered inputs config reachable
          ordered (embedding.event headIndex) headRank headReady who headActor active
          sourceObservation decodedStore
        have kernel := backtranslatePolicyTable_commit_kernel whole who replacement
          refs embedding actorEq
          ownerEq view active _ encoded active
        change compilePolicyTable (.commit name owner fresh guard next) refs
            embedding.ref who
            (backtranslatePolicyTable whole who replacement
              (.commit name owner fresh guard next) refs embedding actorEq)
            headIndex ((toInformationGraph whole).playerStore who config.store)
              config.disqualifications
            (decodeCompletions whole
              ((toInformationGraph whole).ownCompletions who config.history)) =
          cast (congrArg PMF (congrArg Vegas.EventGraph.EventField.Action
            (embedding.layout_eq headIndex)))
            (replacement (embedding.event headIndex) headActor
              ((toInformationGraph whole).playerObserve who config) active)
        rw [compilePolicyTable_commit_of_decode refs embedding.ref
          (backtranslatePolicyTable whole who replacement
            (.commit name owner fresh guard next) refs embedding actorEq)
          ownerEq _ _ active _ sourceObservation decodedStore]
        rw [cast_eq_map_cast]
        change _ = (replacement (embedding.event headIndex) headActor
          ((toInformationGraph whole).playerObserve who config) active).map
              embedding.commitHeadAction
        simpa [headIndex, view] using kernel
      · let headIndex : Fin (eventCount (.commit name owner fresh guard next)) :=
          ⟨0, by simp [eventCount]⟩
        let tailEmbedding := embedding.tail next (by simp [eventCount]) (fun _ => rfl)
        let tailRefs := refs.cons (name := name) (cell := .commitment owner _)
          (embedding.ref headIndex)
        have tailRefsBefore : ContextRefsBefore tailRefs tailEmbedding := by
          exact refsBefore.tail_cons next (by simp [eventCount]) (fun _ => rfl) _ rfl
        have tailActorEq : ∀ current,
            (toInformationGraph whole).actor? (tailEmbedding.event current) =
              eventOwner? next current := by
          intro current
          simpa [tailEmbedding, OutputEmbedding.tail, eventOwner?, eventCount,
            Fin.cases_succ] using actorEq (Fin.succ current)
        have tailRankEq : ∀ current,
            (tailEmbedding.event current).val = suffixOffset + 1 + current.val := by
          intro current
          have indexEq : Fin.cast (by simp) (Fin.succ current) =
              Fin.succ current := Fin.ext rfl
          simpa [tailEmbedding, OutputEmbedding.tail, indexEq, Nat.add_assoc,
            Nat.add_comm 1 current.val] using rankEq (Fin.succ current)
        have headRank : (embedding.event headIndex).val = suffixOffset := by
          simpa [headIndex] using rankEq headIndex
        have tailCovered : tailRefs.CoversPrefix whole (suffixOffset + 1) :=
          covered.cons whole (tailRefs.get HasVar.here) (embedding.event headIndex)
            rfl headRank
        have current :=
          ih tailRefs tailEmbedding tailRefsBefore (suffixOffset + 1)
            tailActorEq tailRankEq tailCovered inputs config reachable selectedOffset
            ordered tail rank ready actor active
        have outputsEq : (fun remaining => embedding.ref (Fin.succ remaining)) =
            tailEmbedding.ref := by
          funext remaining
          rfl
        rw [← outputsEq] at current
        simpa [headIndex, tailEmbedding, tailRefs,
          OutputEmbedding.tail, OutputEmbedding.ref, eventCount, Fin.cases_succ, compilePolicyTable,
          backtranslatePolicyTable, outputLayout] using current
  | reveal published owner name fresh selected unresolved next ih =>
      intro refs embedding refsBefore
        suffixOffset actorEq rankEq covered inputs config reachable selectedOffset ordered index
      refine Fin.cases ?_ (fun tail => ?_) index <;> intro rank ready actor active
      · let headIndex : Fin (eventCount
            (.reveal published owner name fresh selected unresolved next)) :=
          ⟨0, by simp [eventCount]⟩
        have headActor : (toInformationGraph whole).actor?
            (embedding.event headIndex) = some who := by
          simpa [headIndex] using actor
        have ownerEq : owner = who := by
          have : eventOwner?
              (.reveal published owner name fresh selected unresolved next) headIndex =
                some who := actorEq headIndex ▸ headActor
          simpa [headIndex, eventOwner?] using this
        have headRank : (embedding.event headIndex).val = suffixOffset := by
          simpa [headIndex] using rankEq headIndex
        have selectedRank : (embedding.event headIndex).val = selectedOffset := by
          simpa [headIndex] using rank
        have offsetEq : selectedOffset = suffixOffset := by omega
        rw [offsetEq] at ordered
        have headReady : config.cut.Ready (embedding.event headIndex) := by
          simpa [headIndex] using ready
        obtain ⟨sourceObservation, decodedStore⟩ :=
          exists_decodeObservation_of_prefix whole refs embedding
            refsBefore headIndex suffixOffset config ordered headRank who
        let view : DecisionView who _ :=
          ⟨sourceObservation, config.disqualifications, decodeCompletions whole
            ((toInformationGraph whole).playerObserve who config).ownActions⟩
        have encoded := encodeDecisionView?_decodeActual_eq
          whole refs suffixOffset covered inputs config reachable
          ordered (embedding.event headIndex) headRank headReady who headActor active
          sourceObservation decodedStore
        have kernel := backtranslatePolicyTable_reveal_kernel whole who replacement
          refs embedding actorEq
          ownerEq view active _ encoded active
        change compilePolicyTable
            (.reveal published owner name fresh selected unresolved next) refs
            embedding.ref who
            (backtranslatePolicyTable whole who replacement
              (.reveal published owner name fresh selected unresolved next) refs
                embedding actorEq)
            headIndex ((toInformationGraph whole).playerStore who config.store)
              config.disqualifications
            (decodeCompletions whole
              ((toInformationGraph whole).ownCompletions who config.history)) =
          cast (congrArg PMF (congrArg Vegas.EventGraph.EventField.Action
            (embedding.layout_eq headIndex)))
            (replacement (embedding.event headIndex) headActor
              ((toInformationGraph whole).playerObserve who config) active)
        rw [compilePolicyTable_reveal_of_decode refs embedding.ref
          (backtranslatePolicyTable whole who replacement
            (.reveal published owner name fresh selected unresolved next) refs
              embedding actorEq)
          ownerEq _ _ active _ sourceObservation decodedStore]
        rw [cast_eq_map_cast]
        change _ = (replacement (embedding.event headIndex) headActor
          ((toInformationGraph whole).playerObserve who config) active).map
              embedding.revealHeadAction
        simpa [headIndex, view] using kernel
      · let headIndex : Fin (eventCount
            (.reveal published owner name fresh selected unresolved next)) :=
          ⟨0, by simp [eventCount]⟩
        let resultRef : Vegas.EventGraph.FieldRef (graphLayout whole)
            (.publication _) := by
          simpa [headIndex, outputLayout, eventCount] using embedding.ref headIndex
        let tailEmbedding := embedding.tail next (by simp [eventCount]) (fun _ => rfl)
        let tailRefs := refs.cons (name := published) (cell := .publication _) resultRef
        have tailRefsBefore : ContextRefsBefore tailRefs tailEmbedding := by
          exact refsBefore.tail_cons next (by simp [eventCount]) (fun _ => rfl) _ rfl
        have tailActorEq : ∀ current,
            (toInformationGraph whole).actor? (tailEmbedding.event current) =
              eventOwner? next current := by
          intro current
          simpa [tailEmbedding, OutputEmbedding.tail, eventOwner?, eventCount,
            Fin.cases_succ] using actorEq (Fin.succ current)
        have tailRankEq : ∀ current,
            (tailEmbedding.event current).val = suffixOffset + 1 + current.val := by
          intro current
          have indexEq : Fin.cast (by simp) (Fin.succ current) =
              Fin.succ current := Fin.ext rfl
          simpa [tailEmbedding, OutputEmbedding.tail, indexEq, Nat.add_assoc,
            Nat.add_comm 1 current.val] using rankEq (Fin.succ current)
        have headRank : (embedding.event headIndex).val = suffixOffset := by
          simpa [headIndex] using rankEq headIndex
        have tailCovered : tailRefs.CoversPrefix whole (suffixOffset + 1) :=
          covered.cons whole (tailRefs.get HasVar.here) (embedding.event headIndex)
            rfl headRank
        have current :=
          ih tailRefs tailEmbedding
            tailRefsBefore (suffixOffset + 1) tailActorEq tailRankEq
            tailCovered inputs config reachable selectedOffset ordered tail rank ready actor active
        have outputsEq : (fun remaining => embedding.ref (Fin.succ remaining)) =
            tailEmbedding.ref := by
          funext remaining
          rfl
        rw [← outputsEq] at current
        simpa [headIndex, tailEmbedding, tailRefs, resultRef,
          OutputEmbedding.tail, OutputEmbedding.ref, eventCount, Fin.cases_succ, compilePolicyTable,
          backtranslatePolicyTable, outputLayout] using current

/-- Recompiling an arbitrary graph policy's setup-uniform source
backtranslation agrees with its original graph kernel at every
reachable active canonical decision. -/
theorem compileEventPolicy_backtranslate_at_prefix
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (who : Player)
    (replacement : (toInformationGraph program).BehavioralPolicy who)
    (inputs : (toInformationGraph program).Inputs)
    (config : (toInformationGraph program).Config)
    (reachable : config.Reachable inputs)
    (offset : Nat) (ordered : config.cut.IsPrefix offset)
    (event : Fin (eventCount program)) (ready : config.cut.Ready event)
    (rank : event.val = offset)
    (actor : (toInformationGraph program).actor? event = some who)
    (active : who ∉ config.disqualified) :
    compileEventPolicy program who
        (backtranslateEventPolicy program who replacement)
        event actor ((toInformationGraph program).playerObserve who config) active =
      replacement event actor ((toInformationGraph program).playerObserve who config) active := by
  have aligned := compilePolicyTable_backtranslate_eq
    program who replacement program
    (ContextRefs.initial Γ (outputLayout program))
    (outputEmbedding program) (initialRefsBefore program) 0
    (fun current => (eventOwner?_eq_actor program current).symm)
    (fun current => by simp [outputEmbedding])
    (ContextRefs.initial_coversPrefix program) inputs config reachable offset ordered
    event rank ready actor active
  have refsEq : (outputEmbedding program).ref = outputRef program := by
    funext current
    exact outputEmbedding_ref program current
  rw [refsEq] at aligned
  simpa [compileEventPolicy, backtranslateEventPolicy, outputEmbedding,
    outputEmbedding_ref, toInformationGraph] using aligned

end Vegas
