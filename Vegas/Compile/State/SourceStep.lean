module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.State.Agreement
public import Vegas.EventGraph.Information.Validation
public import Vegas.Source.Choice.AttemptAliases

@[expose] public section

/-! # Typed source variables across graph completion -/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Sampling extends the existing source environment by the actual sampled
value while keeping every earlier typed variable unchanged. -/
theorem complete_sample_agrees {Γ : SourceCtx Player L} {payload : L.Ty}
    (name : VarId) (source : Config Player L Γ) (refs : ContextRefs graph.layout Γ)
    (onLedger : graph.Config)
    (agree : refs.Agrees source.state onLedger.store)
    (event : graph.EventId) (ready : onLedger.cut.Ready event)
    (outputEq : graph.outputLayout event = .publicData payload)
    (before : ∀ {readName kind} (ref : HasVar Γ readName kind),
      FieldBefore event (refs.get ref).field) (value : L.Val payload) :
    (refs.cons (name := name) ⟨.inr event, outputEq⟩).Agrees
      (sampleSuccessor name source value).state
      (onLedger.complete event ready
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) PUnit.unit)
        (cast (congrArg EventGraph.EventField.Value outputEq.symm) value)).store := by
  apply ContextRefs.Agrees.cons
  · exact ContextRefs.Agrees.complete ready _ _ refs source.state agree before
  · rw [EventGraph.store_complete]
    simp only [EventGraph.FieldRef.get?, Function.update_self]
    have castSome {A B : Type} (same : A = B) (value : A) :
        cast (congrArg Option same) (some value) = some (cast same value) := by
      cases same
      rfl
    rw [castSome (congrArg EventGraph.EventField.Value outputEq)]
    have castInverse {A B : Type} (same : A = B) (value : B) :
        cast same (cast same.symm value) = value := by
      cases same
      rfl
    exact congrArg some (castInverse (congrArg EventGraph.EventField.Value outputEq) _)

/-- Completing a binding stores its effective admitted value, including omission
and automatic failure after disqualification. -/
theorem complete_commit_agrees
    {Γ : SourceCtx Player L} {owner : Player} {payload : L.Ty}
    (name : VarId) (guard : SourceGuard L Γ owner name payload)
    (source : Config Player L Γ) (refs : ContextRefs graph.layout Γ)
    (onLedger : graph.Config) (agree : refs.Agrees source.state onLedger.store)
    (event : graph.EventId) (ready : onLedger.cut.Ready event)
    (outputEq : graph.outputLayout event = .binding owner payload)
    (before : ∀ {readName kind} (ref : HasVar Γ readName kind),
      FieldBefore event (refs.get ref).field)
    (choice : Option (PublicationResult (L.Val payload))) :
    (refs.cons (name := name) ⟨.inr event, outputEq⟩).Agrees
      (commitSuccessor name guard source choice).state
      (onLedger.complete event ready
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) choice)
        (cast (congrArg EventGraph.EventField.Value outputEq.symm)
          ((commitSuccessor name guard source choice).state.get .here))).store := by
  change (refs.cons _).Agrees (Env.cons _ source.state) _
  apply ContextRefs.Agrees.cons
  · exact ContextRefs.Agrees.complete ready _ _ refs source.state agree before
  · rw [EventGraph.store_complete]
    simp only [EventGraph.FieldRef.get?, Function.update_self]
    have castSome {A B : Type} (same : A = B) (value : A) :
        cast (congrArg Option same) (some value) = some (cast same value) := by
      cases same
      rfl
    rw [castSome (congrArg EventGraph.EventField.Value outputEq)]
    have castInverse {A B : Type} (same : A = B) (value : B) :
        cast same (cast same.symm value) = value := by
      cases same
      rfl
    exact congrArg some (castInverse (congrArg EventGraph.EventField.Value outputEq) _)

/-- The source successor stores the deferred-check result, including guard
failure. It is unnecessary to discard the registry to obtain store agreement. -/
theorem complete_guarded_reveal_agrees
    {Γ : SourceCtx Player L} {name : VarId} {owner : Player} {payload : L.Ty}
    (published : VarId) (selected : HasVar Γ name (.commitment owner payload))
    (source : Config Player L Γ) (refs : ContextRefs graph.layout Γ)
    (onLedger : graph.Config)
    (agree : refs.Agrees source.state onLedger.store)
    (event : graph.EventId) (ready : onLedger.cut.Ready event)
    (outputEq : graph.outputLayout event = .publication payload)
    (before : ∀ {readName kind} (ref : HasVar Γ readName kind),
      FieldBefore event (refs.get ref).field) (attempt : Bool) :
    (refs.cons (name := published) ⟨.inr event, outputEq⟩).Agrees
      (revealSuccessor published selected source attempt).state
      (onLedger.complete event ready
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) attempt)
        (cast (congrArg EventGraph.EventField.Value outputEq.symm)
          (attemptResult published selected source attempt))).store := by
  change (refs.cons _).Agrees (Env.cons _ source.state) _
  apply ContextRefs.Agrees.cons
  · exact ContextRefs.Agrees.complete ready _ _ refs source.state agree before
  · rw [EventGraph.store_complete]
    simp only [EventGraph.FieldRef.get?, Function.update_self]
    have castSome {A B : Type} (same : A = B) (value : A) :
        cast (congrArg Option same) (some value) = some (cast same value) := by
      cases same
      rfl
    rw [castSome (congrArg EventGraph.EventField.Value outputEq)]
    have castInverse {A B : Type} (same : A = B) (value : B) :
        cast same (cast same.symm value) = value := by
      cases same
      rfl
    exact congrArg some (castInverse (congrArg EventGraph.EventField.Value outputEq) _)

/-- The owner's compiled guard check returns the existing source publication
result, even with deferred obligations from earlier commitments. -/
theorem compiled_attempt_result {Γ : SourceCtx Player L}
    {name : VarId} {owner : Player} {payload : L.Ty}
    (published : VarId) (selected : HasVar Γ name (.commitment owner payload))
    (source : Config Player L Γ) (refs : ContextRefs graph.layout Γ)
    (store : EventGraph.Store graph.layout) (agree : refs.Agrees source.state store)
    (attempt : Bool) :
    EventGraph.EventCode.resolveOutput? (refs.get selected)
        (compileChecks (published := published) refs source.registry source.revelations selected)
        (if owner ∈ source.disqualified then false else attempt) (graph.playerStore owner store) =
      some (attemptResult published selected source attempt) := by
  rw [EventGraph.EventCode.resolveOutput?_playerStore]
  have evaluated := compileResolve_eval? refs source.registry source.revelations
    source.state store agree (published := published) selected
      (if owner ∈ source.disqualified then false else attempt)
  rw [EventGraph.EventCode.resolve_eval?] at evaluated
  change _ = some (PMF.pure (attemptResult published selected source attempt)) at evaluated
  change Option.map PMF.pure _ =
    some (PMF.pure (attemptResult published selected source attempt)) at evaluated
  cases result : EventGraph.EventCode.resolveOutput? (refs.get selected)
      (compileChecks (published := published) refs source.registry source.revelations selected)
      (if owner ∈ source.disqualified then false else attempt) store with
  | none => simp only [result, Option.map_none, reduceCtorEq] at evaluated
  | some value =>
      rw [result, Option.map_some, Option.some.injEq] at evaluated
      have member : value ∈ (PMF.pure value).support := by simp
      rw [evaluated, PMF.mem_support_pure_iff _ _] at member
      exact congrArg some member

end Vegas
