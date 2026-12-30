module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Assembly
public import Vegas.Compile.Lowering.Evaluation
public import Vegas.EventGraph.Execution.Basic

@[expose] public section

/-! # Source-state agreement across event-graph writes

The lowering names every source variable by a typed `ContextRefs` reference. Source
variables are immutable, so this one view suffices. This module proves that
completing the current source-ranked event preserves the view of the earlier
prefix, and that storing a new variable's value extends it.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

omit [DecidableEq Player] in
/-- A field preceding an event cannot be that event's output field. -/
theorem FieldBefore.ne_output {inputCount eventCount : Nat}
    {event : Fin eventCount}
    {field : Vegas.EventGraph.FieldId inputCount eventCount}
    (before : FieldBefore event field) : field ≠ .inr event := by
  cases field with
  | inl input => intro impossible; cases impossible
  | inr producer =>
      intro same
      have producerEq : producer = event := Sum.inr.inj same
      subst producer
      exact (Nat.lt_irrefl event.val) before

/-- Completing the current event leaves every earlier typed reference
unchanged. -/
theorem ContextRefs.Agrees.complete {graph : Vegas.EventGraph Player L}
    {config : graph.Config} {event : graph.EventId}
    (ready : config.cut.Ready event) (action : graph.Action event)
    (value : (graph.outputLayout event).Value)
    {Γ : SourceCtx Player L} (refs : ContextRefs graph.layout Γ)
    (state : State L Γ) (agree : refs.Agrees state config.store)
    (before : ∀ {name kind} (source : HasVar Γ name kind),
      FieldBefore event (refs.get source).field) :
    refs.Agrees state (config.complete event ready action value).store := by
  intro name kind source
  rw [← agree source]
  apply (refs.get source).get?_congr
  rw [Vegas.EventGraph.store_complete]
  simp [Function.update, (before source).ne_output]

namespace ContextRefs

omit [DecidableEq Player] R in
/-- Extending the reference environment preserves agreement when the new head
reference stores the new source variable's exact typed value. -/
theorem Agrees.cons {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ)
    (state : State L Γ) (store : Vegas.EventGraph.Store layout)
    (agree : refs.Agrees state store)
    {name : VarId} {kind : VarTy Player L}
    (headRef : Vegas.EventGraph.FieldRef layout (varField kind))
    (headValue : VarVal L kind)
    (headStored : headRef.get? store = some (varValue headValue)) :
    (refs.cons (name := name) headRef).Agrees
      (Env.cons (x := name) headValue state) store := by
  intro readName readVar source
  cases source with
  | here => exact headStored
  | there source => exact agree source

end ContextRefs

/-- An embedded suffix output reference reads back the uncast source value
written at its whole-graph event. -/
theorem OutputEmbedding.ref_get?_complete
    {Γ0 : SourceCtx Player L} {open0 : Finset VarId}
    (whole : SourceProgram Player L Γ0 open0)
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    {program : SourceProgram Player L Γ openNames}
    (embedding : OutputEmbedding (inputLayout Γ0) (outputLayout whole) program)
    (config : (toProgramOrderGraph whole).Config)
    (index : Fin (eventCount program))
    (ready : config.cut.Ready (embedding.event index))
    (action : (toProgramOrderGraph whole).Action (embedding.event index))
    (outputEq : (toProgramOrderGraph whole).outputLayout (embedding.event index) =
      outputLayout program index)
    (value : (outputLayout program index).Value) :
    (embedding.ref index).get?
        (config.complete (embedding.event index) ready action
          (cast (congrArg Vegas.EventGraph.EventField.Value
            outputEq.symm) value)).store = some value := by
  change outputLayout whole (embedding.event index) = outputLayout program index at outputEq
  rw [Vegas.EventGraph.store_complete]
  simp only [OutputEmbedding.ref, Vegas.EventGraph.FieldRef.get?, Function.update_self]
  change cast (congrArg (fun kind => Option kind.Value) (embedding.layout_eq index))
      (some (cast (congrArg Vegas.EventGraph.EventField.Value
        outputEq.symm) value)) = some value
  have castSome {A B : Type} (same : A = B) (item : A) :
      cast (congrArg Option same) (some item) = some (cast same item) := by
    cases same
    rfl
  rw [castSome (congrArg Vegas.EventGraph.EventField.Value
    (embedding.layout_eq index))]
  have proofEq : congrArg Vegas.EventGraph.EventField.Value
      (embedding.layout_eq index) =
      congrArg Vegas.EventGraph.EventField.Value outputEq := Subsingleton.elim _ _
  rw [proofEq]
  have castInverse {A B : Type} (same : A = B) (item : B) :
      cast same (cast same.symm item) = item := by
    cases same
    rfl
  exact congrArg some
    (castInverse (congrArg Vegas.EventGraph.EventField.Value
      (embedding.layout_eq index)) value)

end Vegas
