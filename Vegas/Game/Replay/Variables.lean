module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Replay.Points
public import Vegas.Game.Graph.FieldVars
public import Vegas.Game.Graph.VisibleVars
public import Vegas.Source.Protocol.VariableLookup

@[expose] public section

/-! # The variables of a decoded point are the stored fields

The decoded point of a ledger configuration holds a value for the variable of a field exactly if the
store holds one at the field, and the two are the same (`Vegas.decodedPoint_store`). Inputs are
stored from the start. An event before the completed prefix ends is stored, and its variable is in
the decoded context (`Vegas.decodeSourcePrefix?_var_of_lt`). A later event has no output, and the
name of its variable is fresh (`Vegas.decodeSourcePrefix?_var_of_le`).
-/

noncomputable section

namespace Vegas

open SourceProgram Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Decoding a later source point preserves agreement for every variable of the
program's original context. -/
theorem SourceProgram.decodeSourcePrefix?_base_agrees {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} :
    ∀ (count : Nat) {Γ : SourceCtx Player L} {O : Finset VarId}
      (program : SourceProgram Player L Γ O) (refs : ContextRefs layout Γ)
      (registry : Registry Γ) (revelations : Revelations Γ)
      (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
      (store : EventGraph.Store layout) (history : History Player L)
      (disqualifications : Disqualifications Player)
      (point : ProtocolState program),
      decodeSourcePrefix? program refs registry revelations outputs count
        store history disqualifications =
        some point → refs.Agrees (ProtocolState.base program point) store
  | 0, _, _, program, refs, registry, revelations, outputs, store, history, disqualifications,
    point,
      decoded => by
      simp only [decodeSourcePrefix?] at decoded
      obtain ⟨vars, varsDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
      rw [ProtocolState.base_entry]
      exact decodeState?_agrees refs store vars varsDecoded
  | count + 1, _, _, program, refs, registry, revelations, outputs, store, history,
    disqualifications, point,
      decoded => by
      cases program with
      | ret _ => simp [decodeSourcePrefix?] at decoded
      | sample _ _ _ next =>
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          intro source
          exact decodeSourcePrefix?_base_agrees count next _ _ _ _ store history disqualifications
            rest
            restDecoded (.there source)
      | commit _ _ _ _ next =>
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          intro source
          exact decodeSourcePrefix?_base_agrees count next _ _ _ _ store history disqualifications
            rest
            restDecoded (.there source)
      | reveal _ _ _ _ _ _ next =>
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          intro source
          exact decodeSourcePrefix?_base_agrees count next _ _ _ _ store history disqualifications
            rest
            restDecoded (.there source)

/-- The names an event binds are fresh in the program's context. -/
theorem eventVar_fresh : ∀ {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (event : Fin (eventCount program)),
    (eventVar program event).1 ∉ Γ.map Prod.fst
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ fresh _ next, event => by
      cases event using Fin.cases with
      | zero => exact fresh
      | succ event =>
          exact fun member => eventVar_fresh next event (List.mem_cons_of_mem _ member)
  | _, _, .commit _ _ fresh _ next, event => by
      cases event using Fin.cases with
      | zero => exact fresh
      | succ event =>
          exact fun member => eventVar_fresh next event (List.mem_cons_of_mem _ member)
  | _, _, .reveal _ _ _ fresh _ _ next, event => by
      cases event using Fin.cases with
      | zero => exact fresh
      | succ event =>
          exact fun member => eventVar_fresh next event (List.mem_cons_of_mem _ member)

section Decode

variable {Field : Type} [DecidableEq Field] {layout : Field → EventGraph.EventField Player L}

/-- **The instructions remaining at a decoded point** are those after the
decoded prefix. -/
theorem decodeSourcePrefix?_remaining : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (disqualifications : Disqualifications Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history
      disqualifications =
      some state →
    ProtocolState.remaining program state + count = instructionCount program
  | 0, _, _, program, _, _, _, _, _, _, _, _, decoded => by
      rw [decodeSourcePrefix?] at decoded
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      rw [ProtocolState.remaining_entry, Nat.add_zero]
  | count + 1, _, _, program, _, _, _, _, store, history, disqualifications, _, decoded => by
      cases program with
      | ret _ => cases decoded
      | sample _ _ _ next | commit _ _ _ _ next | reveal _ _ _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have after := decodeSourcePrefix?_remaining count next _ _ _ _ store history
              disqualifications
            rest restDecoded
          change ProtocolState.remaining next rest + (count + 1) = instructionCount next + 1
          omega

variable [DecidableEq (VarTy Player L)]

/-- **A decoded event's variable is found with its stored value.** -/
theorem decodeSourcePrefix?_var_of_lt : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (disqualifications : Disqualifications Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history
      disqualifications =
      some state →
    (Γ.map Prod.fst).Nodup → ∀ event : Fin (eventCount program), event.val < count →
    ∃ value, ProtocolState.lookup? program state (eventVar program event).1
        (eventVar program event).2 = some value ∧
      (outputs event).get? store = some (cast (congrArg EventGraph.EventField.Value
        (outputLayout_eventVar program event).symm) (varValue value))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, below => absurd below (Nat.not_lt_zero _)
  | count + 1, _, _, program, refs, registry, revelations, outputs, store, history,
    disqualifications,
      state, decoded, distinct, event, below => by
      cases program with
      | ret _ => cases decoded
      | sample _ fresh _ next | commit _ _ fresh _ next | reveal _ _ _ fresh _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have distinctNext := List.nodup_cons.mpr ⟨fresh, distinct⟩
          cases event using Fin.cases with
          | zero =>
              refine ⟨_, ProtocolState.lookup?_eq_of_base _ _ next rest distinctNext .here, ?_⟩
              exact decodeSourcePrefix?_base_agrees count next _ _ _ _ store history
                disqualifications
                rest restDecoded HasVar.here
          | succ event =>
              exact decodeSourcePrefix?_var_of_lt count next _ _ _ _ store history
                disqualifications
                rest restDecoded distinctNext event (by simpa using below)

/-- **The variable of an event after the decoded prefix is not found.** -/
theorem decodeSourcePrefix?_var_of_le : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (disqualifications : Disqualifications Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history
      disqualifications =
      some state →
    ∀ event : Fin (eventCount program), count ≤ event.val →
    ProtocolState.lookup? program state (eventVar program event).1 (eventVar program event).2 =
      none
  | 0, _, _, program, _, _, _, _, _, _, _, _, decoded, event, _ => by
      rw [decodeSourcePrefix?] at decoded
      obtain ⟨vars, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      rw [ProtocolState.lookup?_entry]
      cases found : State.lookup? vars (eventVar program event).1 (eventVar program event).2 with
      | none => rfl
      | some value =>
          exact (eventVar_fresh program event (State.mem_of_lookup?_eq_some found)).elim
  | count + 1, _, _, program, _, _, _, _, store, history, disqualifications, _, decoded, event,
    above => by
      cases program with
      | ret _ => cases decoded
      | sample _ _ _ next | commit _ _ _ _ next | reveal _ _ _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          cases event using Fin.cases with
          | zero => simp at above
          | succ event =>
              exact decodeSourcePrefix?_var_of_le count next _ _ _ _ store history
                disqualifications
                rest restDecoded event (by simpa using above)

end Decode

variable {setup : Setup (Player := Player) (L := L)}

variable [DecidableEq (VarTy Player L)]

variable (setup) in
/-- The store of a program point: at a field, the value of the field's variable when
the point finds it. -/
def pointStore (point : ProtocolState setup.program) :
    EventGraph.Store setup.programOrderGraph.layout := fun field =>
  (ProtocolState.lookup? setup.program point (fieldVar setup field).1
    (fieldVar setup field).2).map fun value =>
      cast (congrArg EventGraph.EventField.Value (layout_fieldVar setup field).symm)
        (varValue value)

omit [DecidableEq Player] [IExpr.ResultTypes L] [DecidableEq (VarTy Player L)] in
theorem varValue_injective {kind : VarTy Player L} :
    Function.Injective (varValue : VarVal L kind → (varField kind).Value) := by
  cases kind <;> exact fun _ _ same => same

/-- Points with the same stored value at a field have the same variable there. -/
theorem lookup?_eq_of_pointStore_eq {p q : ProtocolState setup.program}
    {field : setup.programOrderGraph.Field}
    (same : pointStore setup p field = pointStore setup q field) :
    ProtocolState.lookup? setup.program p (fieldVar setup field).1 (fieldVar setup field).2 =
      ProtocolState.lookup? setup.program q (fieldVar setup field).1
        (fieldVar setup field).2 :=
  Option.map_injective ((cast_bijective _).injective.comp varValue_injective) same

/-- Points with the same variable at a field have the same stored value there. -/
theorem pointStore_eq_of_lookup?_eq {p q : ProtocolState setup.program}
    {field : setup.programOrderGraph.Field}
    (same : ProtocolState.lookup? setup.program p (fieldVar setup field).1
        (fieldVar setup field).2 =
      ProtocolState.lookup? setup.program q (fieldVar setup field).1 (fieldVar setup field).2) :
    pointStore setup p field = pointStore setup q field := by
  unfold pointStore
  rw [same]

/-- **The store holds the variables of the decoded point.** A field is stored
exactly when the decoded point finds its variable, with the same value. -/
theorem decodedPoint_store {config : setup.programOrderGraph.Config}
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    (field : setup.programOrderGraph.Field) :
    config.store field = pointStore setup point field := by
  unfold pointStore
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    cases field with
    | inl input =>
        obtain ⟨name, kind, source, rfl⟩ := exists_hasVar_of_inputId setup.context input
        have varKind : fieldVar setup (.inl (inputId source)) = (name, kind) := inputId_get source
        have agrees := decodeSourcePrefix?_base_agrees _ _ _ _ _ _ _ _ _ _ decoded source
        have found := ProtocolState.lookup?_eq_of_base name kind setup.program point
          setup.namesNodup source
        have general : ∀ (varKind' : VarId × VarTy Player L), varKind' = (name, kind) →
            ∀ layoutEq : setup.programOrderGraph.layout (.inl (inputId source)) = varField
                varKind'.2,
            config.store (.inl (inputId source)) =
              (ProtocolState.lookup? setup.program point varKind'.1 varKind'.2).map fun value =>
                cast (congrArg EventGraph.EventField.Value layoutEq.symm) (varValue value) := by
          rintro _ rfl layoutEq
          rw [found, Option.map_some]
          have value : cast (congrArg (fun field : EventGraph.EventField Player L =>
              Option field.Value) layoutEq) (config.store (.inl (inputId source))) =
              some (varValue ((ProtocolState.base setup.program point).get source)) := agrees
          rw [cast_eq_iff_heq] at value
          generalize config.store (.inl (inputId source)) = stored at value ⊢
          generalize setup.programOrderGraph.layout (.inl (inputId source)) = field
            at layoutEq stored value ⊢
          subst layoutEq
          exact eq_of_heq value
        exact general _ varKind (layout_fieldVar setup _)
    | inr event =>
        by_cases below : event.val < ordered.choose
        · obtain ⟨value, found, stored⟩ := decodeSourcePrefix?_var_of_lt _ _ _ _ _ _ _ _ _ _
            decoded setup.namesNodup event below
          change _ = (ProtocolState.lookup? setup.program point (eventVar setup.program event).1
            (eventVar setup.program event).2).map _
          rw [found]
          exact stored
        · have found := decodeSourcePrefix?_var_of_le _ _ _ _ _ _ _ _ _ _ decoded event
            (Nat.le_of_not_lt below)
          change config.outputs event = (ProtocolState.lookup? setup.program point
            (eventVar setup.program event).1 (eventVar setup.program event).2).map _
          rw [found, Option.map_none, ← Option.not_isSome_iff_eq_none, config.output_available]
          exact fun completed => below ((ordered.choose_spec.2 event).mp completed)
  · cases decoded

omit [DecidableEq (VarTy Player L)] in
/-- The players that have failed in the program have failed in the contract. -/
theorem mem_disqualified_of_decoded {config : setup.programOrderGraph.Config}
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    {who : Player} :
    who ∈ ProtocolState.disqualified setup.program point ↔ who ∈ config.disqualified := by
  rw [ProtocolState.disqualified_eq_disqualifications, decodedPoint_disqualifications decoded]
  rfl

open Classical in
/-- A stored commitment of a player who follows the rules holds a value. -/
theorem pointStore_binding_success {point : ProtocolState setup.program} {owner : Player}
    (regular : ProtocolState.RegularFor owner setup.program point) {payload : L.Ty}
    (binding : EventGraph.FieldRef setup.programOrderGraph.layout (.binding owner payload))
    (available : (pointStore setup point binding.field).isSome) :
    ∃ value, binding.get? (pointStore setup point) = some (.success value) := by
  obtain ⟨name, kind⟩ : ∃ name, fieldVar setup binding.field =
      (name, .commitment owner payload) :=
    ⟨_, Prod.ext rfl (varField_eq_binding
      ((layout_fieldVar setup binding.field).symm.trans binding.layout_eq))⟩
  have read : ∀ (target : VarId × VarTy Player L) (_ : target = (name, .commitment owner payload))
      (layoutEq : setup.programOrderGraph.layout binding.field = varField target.2)
      (stored : Option (setup.programOrderGraph.layout binding.field).Value),
      stored = (ProtocolState.lookup? setup.program point target.1 target.2).map (fun value =>
        cast (congrArg EventGraph.EventField.Value layoutEq.symm) (varValue value)) →
      cast (congrArg (fun kind => Option (EventGraph.EventField.Value kind)) binding.layout_eq)
        stored = ProtocolState.lookup? setup.program point name (.commitment owner payload) := by
    rintro _ rfl layoutEq stored same
    rw [cast_eq_iff_heq]
    generalize setup.programOrderGraph.layout binding.field = field at layoutEq stored same ⊢
    subst layoutEq
    rw [same]
    refine heq_of_eq ?_
    cases ProtocolState.lookup? setup.program point name (.commitment owner payload) <;> rfl
  have found := read _ kind (layout_fieldVar setup binding.field) _ rfl
  have present : (ProtocolState.lookup? setup.program point (fieldVar setup binding.field).1
      (fieldVar setup binding.field).2).isSome := Option.isSome_map.symm.trans available
  rw [kind] at present
  obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨success, rfl⟩ := ProtocolState.lookup?_commitment_success regular held
  exact ⟨success, found.trans held⟩

end Vegas
