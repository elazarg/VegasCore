module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.State.Observation
public import Vegas.Compile.Lowering.Suffix
public import Vegas.EventGraph.Canonical.Step

@[expose] public section

/-! # Constructive encoding of source observations

Source observations determine exactly the public fields and the observing
player's private inputs and bindings.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

/-- Write one value through a typed graph-field reference. -/
def writeField {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {kind : Vegas.EventGraph.EventField Player L}
    (ref : Vegas.EventGraph.FieldRef layout kind) (value : kind.Value)
    (store : Vegas.EventGraph.Store layout) : Vegas.EventGraph.Store layout :=
  Function.update store ref.field
    (some (cast (congrArg Vegas.EventGraph.EventField.Value ref.layout_eq.symm) value))

/-- Restrict an observation past its context head. -/
def observationTail {name : VarId} {kind : VarTy Player L}
    {Γ : SourceCtx Player L} {who : Player}
    (observation : SourceObservation L who ((name, kind) :: Γ)) :
    SourceObservation L who Γ :=
  ⟨fun _ _ source => observation.vars.get (.there source)⟩

/-- Write what `who` observed of one variable. A hidden variable writes nothing. -/
def writeObservationVar {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L} (who : Player)
    (store : Vegas.EventGraph.Store layout) :
    {kind : VarTy Player L} → Vegas.EventGraph.FieldRef layout (varField kind) →
      SourceObservationVal L kind → Vegas.EventGraph.Store layout
  | .publicData _, ref, value => writeField ref value store
  | .publication _, ref, value => writeField ref value store
  | .commitment owner _, ref, value | .privateInput owner _, ref, value =>
      if owner = who then value.elim store (writeField ref · store) else store

/-- Construct the graph store represented by a source observation. Public
variables are written unconditionally; own inputs and bindings are written when
present, while foreign private values remain absent. -/
def encodeObservationStore {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L} (who : Player) :
    {Γ : SourceCtx Player L} → ContextRefs layout Γ → SourceObservation L who Γ →
      Vegas.EventGraph.Store layout
  | [], _, _ => fun _ => none
  | _ :: _, refs, observation =>
      writeObservationVar who
        (encodeObservationStore who refs.tail (observationTail observation))
        (refs.get HasVar.here) (observation.vars.get HasVar.here)

/-- A reference environment covers a visible graph field when some visible
source variable names that exact field. -/
def ContextRefs.CoversVisible {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ)
    (who : Player) (field : Field) : Prop :=
  ∃ name kind, ∃ source : HasVar Γ name kind,
    varVisibleTo who kind ∧ (refs.get source).field = field

omit [DecidableEq Player] R in
private theorem writeField_of_ne {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {kind : Vegas.EventGraph.EventField Player L}
    (ref : Vegas.EventGraph.FieldRef layout kind) (value : kind.Value)
    (tail : Vegas.EventGraph.Store layout) (field : Field)
    (different : field ≠ ref.field) :
    writeField ref value tail field = tail field := by
  simp [writeField, Function.update, different]

omit [DecidableEq Player] R in
private theorem writeField_eq_of_get? {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {kind : Vegas.EventGraph.EventField Player L}
    (ref : Vegas.EventGraph.FieldRef layout kind) (value : kind.Value)
    (tail store : Vegas.EventGraph.Store layout)
    (stored : ref.get? store = some value) :
    writeField ref value tail ref.field = store ref.field := by
  cases ref with
  | mk field layoutEq =>
      cases layoutEq
      simpa [Vegas.EventGraph.FieldRef.get?, writeField, Function.update] using stored.symm

omit R in
/-- Writing what a variable reads restores its field and leaves the others alone. -/
private theorem writeObservationVar_apply {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L} (who : Player)
    (tail store : Vegas.EventGraph.Store layout) {varKind : VarTy Player L}
    (ref : Vegas.EventGraph.FieldRef layout (varField varKind))
    (value : SourceObservationVal L varKind) (field : Field)
    (read : readObservationVar? who store ref = some value)
    (rest : ¬ (varVisibleTo who varKind ∧ ref.field = field) → tail field = store field) :
    writeObservationVar who tail ref value field = store field := by
  have written {kind : Vegas.EventGraph.EventField Player L}
      (target : Vegas.EventGraph.FieldRef layout kind) (stored : kind.Value)
      (found : target.get? store = some stored)
      (others : field ≠ target.field → tail field = store field) :
      writeField target stored tail field = store field := by
    by_cases same : field = target.field
    · subst field
      exact writeField_eq_of_get? target stored tail store found
    · rw [writeField_of_ne target stored tail field same, others same]
  cases varKind with
  | publicData payload | publication payload =>
      exact written ref value read fun other => rest fun hit => other hit.2.symm
  | commitment owner payload | privateInput owner payload =>
      by_cases same : owner = who
      · simp only [readObservationVar?, same, ↓reduceIte, Option.map_eq_some_iff] at read
        obtain ⟨stored, found, rfl⟩ := read
        simp only [writeObservationVar, same, ↓reduceIte, Option.elim_some]
        exact written ref stored found fun other => rest fun hit => other hit.2.symm
      · simp only [writeObservationVar, same, ↓reduceIte]
        exact rest fun hit => same hit.1

omit R in
/-- A successful observation decode is a right inverse of the constructive
encoder whenever all available fields are covered by visible source refs. -/
theorem encodeObservationStore_decodeObservation?_eq
    {Field : Type} [DecidableEq Field]
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ) (who : Player)
    (store : Vegas.EventGraph.Store layout)
    (observation : SourceObservation L who Γ)
    (decoded : decodeObservation? who refs store = some observation)
    (coverage : ∀ field, ¬ refs.CoversVisible who field → store field = none) :
    encodeObservationStore who refs observation = store := by
  funext field
  have reads := @readObservationVar?_of_decoded _ _ _ _ _ _ who refs store observation decoded
  replace coverage := coverage field
  clear decoded
  induction Γ with
  | nil => exact (coverage fun ⟨_, _, source, _⟩ => nomatch source).symm
  | cons entry Γ ih =>
      refine writeObservationVar_apply who _ store _ _ field (reads HasVar.here) fun missed => ?_
      refine ih refs.tail (observationTail observation) (fun source => reads (.there source))
        fun absent => coverage ?_
      rintro ⟨name, var, source, visible, found⟩
      cases source with
      | here => exact missed ⟨visible, found⟩
      | there source => exact absent ⟨name, var, source, visible, found⟩

/-- Under semantic agreement, the constructive encoding equals the actual
masked store whenever the reference environment covers every available
visible field. -/
theorem encodeObservationStore_eq_playerStore
    {graph : Vegas.EventGraph Player L} (who : Player)
    {Γ : SourceCtx Player L} (refs : ContextRefs graph.layout Γ)
    (state : State L Γ) (store : Vegas.EventGraph.Store graph.layout)
    (agree : refs.Agrees state store)
    (coverage : ∀ field, ¬ refs.CoversVisible who field →
      graph.playerStore who store field = none) :
    encodeObservationStore who refs (sourceObserve who state) =
      graph.playerStore who store :=
  encodeObservationStore_decodeObservation?_eq refs who _ _
    (decodeObservation?_playerStore_eq_some refs who state store agree) coverage

/-- A field structurally preceding the next source-ranked event is present at
the corresponding completed graph prefix. -/
private theorem store_isSome_of_before
    {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
    (whole : SourceProgram Player L wholeΓ wholeOpen)
    (config : (toProgramOrderGraph whole).Config) {offset : Nat}
    (ordered : config.cut.IsPrefix offset)
    (event : Fin (eventCount whole)) (rank : event.val = offset)
    (field : Vegas.EventGraph.FieldId wholeΓ.length (eventCount whole))
    (before : FieldBefore event field) :
    (config.store field).isSome = true := by
  cases field with
  | inl input => simp [Vegas.EventGraph.Config.store]
  | inr producer =>
      rw [Vegas.EventGraph.Config.store_output, config.output_available]
      exact (ordered.2 producer).mpr (rank ▸ before)

/-- At a canonical compiled prefix, the source observation decoder succeeds
on the actual masked player store. This is purely structural: references to
visible variables all precede the current event. -/
theorem exists_decodeObservation_of_prefix
    {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
    (whole : SourceProgram Player L wholeΓ wholeOpen)
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    {program : SourceProgram Player L Γ openNames}
    (refs : ContextRefs (graphLayout whole) Γ)
    (embedding : OutputEmbedding (inputLayout wholeΓ) (outputLayout whole) program)
    (refsBefore : ContextRefsBefore refs embedding)
    (index : Fin (eventCount program)) (offset : Nat)
    (config : (toProgramOrderGraph whole).Config)
    (ordered : config.cut.IsPrefix offset)
    (rank : (embedding.event index).val = offset) (who : Player) :
    ∃ observation, decodeObservation? who refs
        ((toProgramOrderGraph whole).playerStore who config.store) = some observation := by
  apply exists_decodeObservation_of_available who refs
  intro name kind source visible
  let ref := refs.get source
  have visibleKind : (varField kind).VisibleTo who := by
    cases kind <;> exact visible
  rw [ref.get?_playerStore (graph := toProgramOrderGraph whole) who config.store
    visibleKind]
  exact ref.get?_isSome config.store
    (store_isSome_of_before whole config ordered (embedding.event index) rank
      ref.field (refsBefore source index))

omit [DecidableEq Player] R in
@[simp] theorem varVisibleTo_iff_fieldVisibleTo (who : Player)
    (kind : VarTy Player L) :
    varVisibleTo who kind ↔
      (varField kind).VisibleTo who := by
  cases kind <;> rfl

/-- The references carried at a source suffix cover every graph input and
every event output preceding that suffix's source rank. -/
def ContextRefs.CoversPrefix
    {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
    (whole : SourceProgram Player L wholeΓ wholeOpen)
    {Γ : SourceCtx Player L} (refs : ContextRefs (graphLayout whole) Γ)
    (offset : Nat) : Prop :=
  (∀ input : Fin wholeΓ.length,
      ∃ name kind, ∃ source : HasVar Γ name kind,
        (refs.get source).field = .inl input) ∧
    (∀ event : Fin (eventCount whole), event.val < offset →
      ∃ name kind, ∃ source : HasVar Γ name kind,
        (refs.get source).field = .inr event)

omit [DecidableEq Player] R in
/-- Every initial input index is represented by its source-context member. -/
private theorem exists_source_inputId : (Γ : SourceCtx Player L) →
    ∀ input : Fin Γ.length,
      ∃ name kind, ∃ source : HasVar Γ name kind, inputId source = input
  | [], input => nomatch input
  | (name, kind) :: Γ, input => by
      refine Fin.cases ?_ (fun tail => ?_) input
      · exact ⟨name, kind, HasVar.here, rfl⟩
      · obtain ⟨readName, readVar, source, found⟩ :=
          exists_source_inputId Γ tail
        exact ⟨readName, readVar, .there source, congrArg Fin.succ found⟩

/-- Initial compiler references cover the rank-zero prefix. -/
theorem ContextRefs.initial_coversPrefix
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) :
    (ContextRefs.initial Γ (outputLayout program)).CoversPrefix program 0 := by
  constructor
  · intro input
    obtain ⟨name, var, source, found⟩ := exists_source_inputId Γ input
    exact ⟨name, var, source, by
      simp only [ContextRefs.initial]
      exact congrArg Sum.inl found⟩
  · intro event earlier
    omega

/-- Adding the output at the current rank extends reference coverage by one. -/
theorem ContextRefs.CoversPrefix.cons
    {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
    (whole : SourceProgram Player L wholeΓ wholeOpen)
    {Γ : SourceCtx Player L} {name : VarId} {kind : VarTy Player L}
    {refs : ContextRefs (graphLayout whole) Γ} {offset : Nat}
    (covered : refs.CoversPrefix whole offset)
    (head : Vegas.EventGraph.FieldRef (graphLayout whole) (varField kind))
    (event : Fin (eventCount whole)) (headField : head.field = .inr event)
    (headRank : event.val = offset) :
    (refs.cons (name := name) head).CoversPrefix whole (offset + 1) := by
  constructor
  · intro input
    obtain ⟨readName, readVar, source, found⟩ := covered.1 input
    exact ⟨readName, readVar, .there source, found⟩
  · intro prior earlier
    by_cases before : prior.val < offset
    · obtain ⟨readName, readVar, source, found⟩ := covered.2 prior before
      exact ⟨readName, readVar, .there source, found⟩
    · have rankEq : prior.val = offset := by omega
      have eventEq : event = prior := Fin.ext (headRank.trans rankEq.symm)
      exact ⟨name, kind, HasVar.here, headField.trans (congrArg Sum.inr eventEq)⟩

/-- Prefix coverage implies that every available player-visible field is named
by a visible source variable. -/
theorem ContextRefs.CoversPrefix.available_visible
    {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
    (whole : SourceProgram Player L wholeΓ wholeOpen)
    {Γ : SourceCtx Player L} (refs : ContextRefs (graphLayout whole) Γ)
    (offset : Nat) (covered : refs.CoversPrefix whole offset)
    (config : (toProgramOrderGraph whole).Config)
    (ordered : config.cut.IsPrefix offset) (who : Player)
    (field : (toProgramOrderGraph whole).Field)
    (absent : ¬ refs.CoversVisible who field) :
    (toProgramOrderGraph whole).playerStore who config.store field = none := by
  let graph := toProgramOrderGraph whole
  by_cases visible : graph.fieldVisibleTo who field
  · rw [graph.playerStore_of_visible who config.store field visible]
    cases field with
    | inl input =>
        obtain ⟨name, var, source, found⟩ := covered.1 input
        exfalso
        apply absent
        refine ⟨name, var, source, ?_, found⟩
        rw [varVisibleTo_iff_fieldVisibleTo]
        change ((graphLayout whole) (.inl input)).VisibleTo who at visible
        rw [← found, (refs.get source).layout_eq] at visible
        exact visible
    | inr event =>
        by_cases earlier : event.val < offset
        · obtain ⟨name, var, source, found⟩ := covered.2 event earlier
          exfalso
          apply absent
          refine ⟨name, var, source, ?_, found⟩
          rw [varVisibleTo_iff_fieldVisibleTo]
          change ((graphLayout whole) (.inr event)).VisibleTo who at visible
          rw [← found, (refs.get source).layout_eq] at visible
          exact visible
        · rw [Vegas.EventGraph.Config.store_output]
          have unavailable : (config.outputs event).isSome = false := by
            rw [Bool.eq_false_iff]
            intro available
            have completed := (config.output_available event).mp available
            exact earlier ((ordered.2 event).mp completed)
          cases outputEq : config.outputs event with
          | none => rfl
          | some value => simp [outputEq] at unavailable
  · exact graph.playerStore_of_hidden who config.store field visible

end Vegas
