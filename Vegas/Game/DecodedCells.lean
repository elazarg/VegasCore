module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.DecodedRevelations
public import Vegas.Game.SourcePrefixPublications

@[expose] public section

/-! # The cells of a decoded point are the stored fields

The decoded point of a native configuration finds the cell of a field exactly
when the store holds a value at the field, and the two values are the same
(`Vegas.decodedPoint_store`). An input is stored and found from the start. An
event before the length of the completed prefix is stored, and its cell is in the
decoded context (`Vegas.decodeSourcePrefix?_cell_of_lt`). A later event has no
output, and its cell's name is fresh in the decoded context
(`Vegas.decodeSourcePrefix?_cell_of_le`).

So the pair of the swap between two points at a field consists of the two values
stored there (`Vegas.betweenPair_eq_pointStore`).

The instructions remaining at a decoded point are those after the completed
prefix (`Vegas.decodeSourcePrefix?_remaining`), so configurations with the same
completed events decode to points with the same number of remaining instructions
(`Vegas.decodedPoint_remaining_eq`).
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The names an event binds are fresh in the program's context. -/
theorem eventCell_fresh : ∀ {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (event : Fin (eventCount program)),
    (eventCell program event).1 ∉ Γ.map Prod.fst
  | _, _, .ret _, event => Fin.elim0 event
  | _, _, .sample _ fresh _ next, event => by
      cases event using Fin.cases with
      | zero => exact fresh
      | succ event =>
          exact fun member => eventCell_fresh next event (List.mem_cons_of_mem _ member)
  | _, _, .commit _ _ fresh _ next, event => by
      cases event using Fin.cases with
      | zero => exact fresh
      | succ event =>
          exact fun member => eventCell_fresh next event (List.mem_cons_of_mem _ member)
  | _, _, .reveal _ _ _ fresh _ _ next, event => by
      cases event using Fin.cases with
      | zero => exact fresh
      | succ event =>
          exact fun member => eventCell_fresh next event (List.mem_cons_of_mem _ member)

section Decode

variable {Field : Type} [DecidableEq Field] {layout : Field → EventGraph.EventField Player L}

/-- **The instructions remaining at a decoded point** are those after the
decoded prefix. -/
theorem decodeSourcePrefix?_remaining : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (defaults : DefaultHistory Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history defaults =
      some state →
    ProtocolState.remaining program state + count = instructionCount program
  | 0, _, _, program, _, _, _, _, _, _, _, _, decoded => by
      rw [decodeSourcePrefix?] at decoded
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      rw [ProtocolState.remaining_entry, Nat.add_zero]
  | count + 1, _, _, program, _, _, _, _, store, history, defaults, _, decoded => by
      cases program with
      | ret _ => cases decoded
      | sample _ _ _ next | commit _ _ _ _ next | reveal _ _ _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have after := decodeSourcePrefix?_remaining count next _ _ _ _ store history defaults
            rest restDecoded
          change ProtocolState.remaining next rest + (count + 1) = instructionCount next + 1
          omega

variable [DecidableEq (CellTy Player L)]

/-- **A decoded event's cell is found with its stored value.** -/
theorem decodeSourcePrefix?_cell_of_lt : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (defaults : DefaultHistory Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history defaults =
      some state →
    (Γ.map Prod.fst).Nodup → ∀ event : Fin (eventCount program), event.val < count →
    ∃ value, ProtocolState.cell? program state (eventCell program event).1
        (eventCell program event).2 = some value ∧
      (outputs event).get? store = some (cast (congrArg EventGraph.EventField.Value
        (outputLayout_eventCell program event).symm) (cellValue value))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, below => absurd below (Nat.not_lt_zero _)
  | count + 1, _, _, program, refs, registry, revelations, outputs, store, history, defaults,
      state, decoded, distinct, event, below => by
      cases program with
      | ret _ => cases decoded
      | sample _ fresh _ next | commit _ _ fresh _ next | reveal _ _ _ fresh _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have distinctNext := List.nodup_cons.mpr ⟨fresh, distinct⟩
          cases event using Fin.cases with
          | zero =>
              refine ⟨_, ProtocolState.cell?_eq_of_base _ _ next rest distinctNext .here, ?_⟩
              exact decodeSourcePrefix?_base_agrees count next _ _ _ _ store history defaults
                rest restDecoded HasVar.here
          | succ event =>
              exact decodeSourcePrefix?_cell_of_lt count next _ _ _ _ store history defaults
                rest restDecoded distinctNext event (by simpa using below)

/-- **The cell of an event after the decoded prefix is not found.** -/
theorem decodeSourcePrefix?_cell_of_le : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (defaults : DefaultHistory Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history defaults =
      some state →
    ∀ event : Fin (eventCount program), count ≤ event.val →
    ProtocolState.cell? program state (eventCell program event).1 (eventCell program event).2 =
      none
  | 0, _, _, program, _, _, _, _, _, _, _, _, decoded, event, _ => by
      rw [decodeSourcePrefix?] at decoded
      obtain ⟨cells, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      rw [ProtocolState.cell?_entry]
      cases found : State.cell? cells (eventCell program event).1 (eventCell program event).2 with
      | none => rfl
      | some value =>
          exact (eventCell_fresh program event (State.mem_of_cell?_eq_some found)).elim
  | count + 1, _, _, program, _, _, _, _, store, history, defaults, _, decoded, event, above => by
      cases program with
      | ret _ => cases decoded
      | sample _ _ _ next | commit _ _ _ _ next | reveal _ _ _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          cases event using Fin.cases with
          | zero => simp at above
          | succ event =>
              exact decodeSourcePrefix?_cell_of_le count next _ _ _ _ store history defaults
                rest restDecoded event (by simpa using above)

end Decode

variable {setup : Setup (Player := Player) (L := L)}

/-- **Equal completed events, equally many remaining instructions.** -/
theorem decodedPoint_remaining_eq {first second : setup.informationGraph.Config}
    {p q : ProtocolState setup.program} (firstDecoded : decodedPoint setup first = some p)
    (secondDecoded : decodedPoint setup second = some q) (sameCut : first.cut = second.cut) :
    ProtocolState.remaining setup.program p = ProtocolState.remaining setup.program q := by
  have countOf : ∀ {config : setup.informationGraph.Config} {point : ProtocolState setup.program},
      decodedPoint setup config = some point → ∃ rank, config.cut.IsPrefix rank ∧
        ProtocolState.remaining setup.program point + rank = instructionCount setup.program := by
    intro config point decoded
    have found := decoded
    unfold decodedPoint at decoded
    split at decoded
    · rename_i ordered
      exact ⟨_, ordered.choose_spec, decodeSourcePrefix?_remaining _ _ _ _ _ _ _ _ _ _ decoded⟩
    · cases decoded
  obtain ⟨firstRank, firstOrdered, firstCount⟩ := countOf firstDecoded
  obtain ⟨secondRank, secondOrdered, secondCount⟩ := countOf secondDecoded
  rw [sameCut] at firstOrdered
  rw [firstOrdered.unique secondOrdered] at firstCount
  omega

variable [DecidableEq (CellTy Player L)]

variable (setup) in
/-- The store of a program point: at a field, the value of the field's cell when
the point finds it. -/
def pointStore (point : ProtocolState setup.program) :
    EventGraph.Store setup.informationGraph.layout := fun field =>
  (ProtocolState.cell? setup.program point (fieldCell setup field).1
    (fieldCell setup field).2).map fun value =>
      cast (congrArg EventGraph.EventField.Value (layout_fieldCell setup field).symm)
        (cellValue value)

omit [DecidableEq Player] [IExpr.ResultTypes L] [DecidableEq (CellTy Player L)] in
theorem cellValue_injective {kind : CellTy Player L} :
    Function.Injective (cellValue : CellVal L kind → (cellField kind).Value) := by
  cases kind <;> exact fun _ _ same => same

/-- Points with the same stored value at a field have the same cell there. -/
theorem cell?_eq_of_pointStore_eq {p q : ProtocolState setup.program}
    {field : setup.informationGraph.Field}
    (same : pointStore setup p field = pointStore setup q field) :
    ProtocolState.cell? setup.program p (fieldCell setup field).1 (fieldCell setup field).2 =
      ProtocolState.cell? setup.program q (fieldCell setup field).1
        (fieldCell setup field).2 :=
  Option.map_injective ((cast_bijective _).injective.comp cellValue_injective) same

/-- Points with the same cell at a field have the same stored value there. -/
theorem pointStore_eq_of_cell?_eq {p q : ProtocolState setup.program}
    {field : setup.informationGraph.Field}
    (same : ProtocolState.cell? setup.program p (fieldCell setup field).1
        (fieldCell setup field).2 =
      ProtocolState.cell? setup.program q (fieldCell setup field).1 (fieldCell setup field).2) :
    pointStore setup p field = pointStore setup q field := by
  unfold pointStore
  rw [same]

open Classical in
/-- The pair of two found values, when both are found and differ. -/
def foundPair {Value : Type} (first second : Option Value) : Option (Value × Value) :=
  match first, second with
  | some left, some right => if left = right then none else some (left, right)
  | _, _ => none

/-- **The pair at a field between two points** consists of the two stored values,
when both points store one and they differ. -/
theorem betweenPair_eq_pointStore (p q : ProtocolState setup.program)
    (field : setup.informationGraph.Field) :
    betweenPair setup p q field =
      foundPair (pointStore setup p field) (pointStore setup q field) := by
  have general : ∀ (kind : EventGraph.EventField Player L) (cell : VarId × CellTy Player L)
      (kindEq : kind = cellField cell.2),
      cellPairAt setup p q cell kindEq =
        foundPair ((ProtocolState.cell? setup.program p cell.1 cell.2).map fun value =>
            cast (congrArg EventGraph.EventField.Value kindEq.symm) (cellValue value))
          ((ProtocolState.cell? setup.program q cell.1 cell.2).map fun value =>
            cast (congrArg EventGraph.EventField.Value kindEq.symm) (cellValue value)) := by
    rintro _ cell rfl
    unfold cellPairAt
    rcases ProtocolState.cell? setup.program p cell.1 cell.2 with _ | left <;>
    rcases ProtocolState.cell? setup.program q cell.1 cell.2 with _ | right
    all_goals try rfl
    by_cases same : left = right
    · subst same
      simp [cellPair, transportPair, foundPair]
    · have valuesNe : cellValue left ≠ cellValue right := fun equal =>
        same (cellValue_injective equal)
      simp [cellPair, transportPair, foundPair, same, valuesNe]
  exact general _ (fieldCell setup field) (layout_fieldCell setup field)

/-- **The store holds the cells of the decoded point.** A field is stored
exactly when the decoded point finds its cell, with the same value. -/
theorem decodedPoint_store {config : setup.informationGraph.Config}
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    (field : setup.informationGraph.Field) :
    config.store field = pointStore setup point field := by
  unfold pointStore
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    cases field with
    | inl input =>
        obtain ⟨name, kind, source, rfl⟩ := exists_hasVar_of_inputId setup.context input
        have cell : fieldCell setup (.inl (inputId source)) = (name, kind) := inputId_get source
        have agrees := decodeSourcePrefix?_base_agrees _ _ _ _ _ _ _ _ _ _ decoded source
        have found := ProtocolState.cell?_eq_of_base name kind setup.program point
          setup.namesNodup source
        have general : ∀ (cell' : VarId × CellTy Player L), cell' = (name, kind) →
            ∀ layoutEq : setup.informationGraph.layout (.inl (inputId source)) = cellField cell'.2,
            config.store (.inl (inputId source)) =
              (ProtocolState.cell? setup.program point cell'.1 cell'.2).map fun value =>
                cast (congrArg EventGraph.EventField.Value layoutEq.symm) (cellValue value) := by
          rintro _ rfl layoutEq
          rw [found, Option.map_some]
          have value : cast (congrArg (fun field : EventGraph.EventField Player L =>
              Option field.Value) layoutEq) (config.store (.inl (inputId source))) =
              some (cellValue ((ProtocolState.base setup.program point).get source)) := agrees
          rw [cast_eq_iff_heq] at value
          generalize config.store (.inl (inputId source)) = stored at value ⊢
          generalize setup.informationGraph.layout (.inl (inputId source)) = field
            at layoutEq stored value ⊢
          subst layoutEq
          exact eq_of_heq value
        exact general _ cell (layout_fieldCell setup _)
    | inr event =>
        by_cases below : event.val < ordered.choose
        · obtain ⟨value, found, stored⟩ := decodeSourcePrefix?_cell_of_lt _ _ _ _ _ _ _ _ _ _
            decoded setup.namesNodup event below
          change _ = (ProtocolState.cell? setup.program point (eventCell setup.program event).1
            (eventCell setup.program event).2).map _
          rw [found]
          exact stored
        · have found := decodeSourcePrefix?_cell_of_le _ _ _ _ _ _ _ _ _ _ decoded event
            (Nat.le_of_not_lt below)
          change config.outputs event = (ProtocolState.cell? setup.program point
            (eventCell setup.program event).1 (eventCell setup.program event).2).map _
          rw [found, Option.map_none, ← Option.not_isSome_iff_eq_none, config.output_available]
          exact fun completed => below ((ordered.choose_spec.2 event).mp completed)
  · cases decoded

end Vegas
