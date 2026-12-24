module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.DecodedCells

@[expose] public section

/-! # The swap between two source points at accepted handles

At a table of accepted handles, the swap between two source points swaps the
value prepared at a handle accepted for a commitment cell whose values at the
two points are two different successes: the transposition of the two typed
values (`Vegas.betweenHandlePairs`).

Any handle pairs that carry this transposition at every accepted handle
(`Vegas.ReadsAccepted`) fit the swap of the cells between the two points: every
handle accepted at a binding event is compatible with the swap
(`Vegas.bindCompatible_of_readsAccepted`), so are the initial handles
(`Vegas.initialHandlesCompatible_of_readsAccepted`), and a reveal of a binding
both points hold alike is fixed (`Vegas.revealFixed_of_readsAccepted`).
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [DecidableEq (CellTy Player L)]

section Pairs

variable (setup) (first second : ProtocolState setup.program)

open Classical in
/-- The pair of prepared values of a commitment cell between two points: the two
typed values, when both cells hold different successes. -/
def commitmentRawPair : VarId × CellTy Player L → Option (Raw L × Raw L)
  | (name, .commitment owner payload) =>
      match ProtocolState.cell? setup.program first name (.commitment owner payload),
        ProtocolState.cell? setup.program second name (.commitment owner payload) with
      | some (.success left), some (.success right) =>
          if left = right then none else some (⟨payload, left⟩, ⟨payload, right⟩)
      | _, _ => none
  | (_, .publicData _) | (_, .privateInput _ _) | (_, .publication _) => none

open Classical in
/-- **The handle pairs between two points at a table of accepted handles.** -/
def betweenHandlePairs (table : AcceptedHandles setup.informationGraph) (handle : Handle
  setup.informationGraph) :
    Option (Raw L × Raw L) :=
  if accepted : ∃ field, table field = some handle then
    commitmentRawPair setup first second (fieldCell setup accepted.choose)
  else none

end Pairs

/-- A table of accepted handles is injective. -/
def AcceptedInjective (table : AcceptedHandles setup.informationGraph) : Prop :=
  ∀ left right handle, table left = some handle → table right = some handle → left = right

variable {first second : ProtocolState setup.program}
  {publicAgree : PublicCellsAgree setup first second}
  {succeed : CommitmentCellsSucceed setup first second}

theorem betweenHandlePairs_of_accepted {table : AcceptedHandles setup.informationGraph}
    (injective : AcceptedInjective table) {field : setup.informationGraph.Field}
    {handle : Handle setup.informationGraph} (accepted : table field = some handle) :
    betweenHandlePairs setup first second table handle =
      commitmentRawPair setup first second (fieldCell setup field) := by
  unfold betweenHandlePairs
  have found : ∃ field, table field = some handle := ⟨field, accepted⟩
  rw [dite_eq_left_of_eq_true (eq_true found),
    injective _ _ _ found.choose_spec accepted]

theorem betweenPair_eq {field : setup.informationGraph.Field} {name : VarId} {kind : CellTy Player
  L}
    (cell : fieldCell setup field = (name, kind))
    (layoutEq : setup.informationGraph.layout field = cellField kind) :
    betweenPair setup first second field = transportPair layoutEq.symm
      (cellPair (ProtocolState.cell? setup.program first name kind)
        (ProtocolState.cell? setup.program second name kind)) := by
  unfold betweenPair
  have general : ∀ (found : VarId × CellTy Player L)
      (fieldEq : setup.informationGraph.layout field = cellField found.2), found = (name, kind) →
      cellPairAt setup first second found fieldEq = transportPair layoutEq.symm
        (cellPair (ProtocolState.cell? setup.program first name kind)
          (ProtocolState.cell? setup.program second name kind)) := by
    rintro found fieldEq rfl
    rfl
  exact general _ _ cell

variable (setup first second) in
/-- Handle pairs **read the accepted handles** of a table when the pair at every
accepted handle is the pair of the commitment cell accepting it. -/
def ReadsAccepted (table : AcceptedHandles setup.informationGraph)
    (handlePairs : Handle setup.informationGraph → Option (Raw L × Raw L)) : Prop :=
  ∀ field handle, table field = some handle →
    handlePairs handle = commitmentRawPair setup first second (fieldCell setup field)

/-- **The pairs of a binding field and of its commitment cell match**: both are
absent, or they are two typed successes and their raw values. -/
theorem betweenPair_binding (succeed : CommitmentCellsSucceed setup first second)
    {field : setup.informationGraph.Field} {owner : Player} {payload : L.Ty}
    (layoutEq : setup.informationGraph.layout field = .binding owner payload) :
    (betweenPair setup first second field = none ∧
        commitmentRawPair setup first second (fieldCell setup field) = none) ∨
      ∃ left right : L.Val payload,
        betweenPair setup first second field =
          some (cast (congrArg EventGraph.EventField.Value layoutEq.symm) (.success left),
            cast (congrArg EventGraph.EventField.Value layoutEq.symm) (.success right)) ∧
        commitmentRawPair setup first second (fieldCell setup field) =
          some (⟨payload, left⟩, ⟨payload, right⟩) := by
  have kind := cellField_eq_binding ((layout_fieldCell setup field).symm.trans layoutEq)
  have cell : fieldCell setup field =
      ((fieldCell setup field).1, .commitment owner payload) := Prod.ext rfl kind
  generalize (fieldCell setup field).1 = name at cell
  have pairEq := betweenPair_eq (first := first) (second := second) cell layoutEq
  rw [cell]
  cases foundFirst : ProtocolState.cell? setup.program first name (.commitment owner payload) with
  | none =>
      rw [foundFirst] at pairEq
      exact Or.inl ⟨pairEq.trans (transportPair_none _), by
        simp only [commitmentRawPair, foundFirst]⟩
  | some firstValue =>
      cases foundSecond : ProtocolState.cell? setup.program second name
          (.commitment owner payload) with
      | none =>
          rw [foundFirst, foundSecond] at pairEq
          exact Or.inl ⟨pairEq.trans (transportPair_none _), by
            simp only [commitmentRawPair, foundFirst, foundSecond]⟩
      | some secondValue =>
          rw [foundFirst, foundSecond] at pairEq
          by_cases same : firstValue = secondValue
          · subst same
            simp only [cellPair, ↓reduceIte] at pairEq
            refine Or.inl ⟨pairEq.trans (transportPair_none _), ?_⟩
            cases firstValue <;> simp [commitmentRawPair, foundFirst, foundSecond]
          · obtain ⟨firstOk, secondOk⟩ := succeed name owner payload firstValue secondValue
              foundFirst foundSecond same
            cases firstValue with
            | failure => exact (firstOk rfl).elim
            | success left =>
                cases secondValue with
                | failure => exact (secondOk rfl).elim
                | success right =>
                    have distinct : left ≠ right := fun equal => same (by rw [equal])
                    simp only [cellPair, same, ↓reduceIte, transportPair_some] at pairEq
                    refine Or.inr ⟨left, right, pairEq, ?_⟩
                    simp only [commitmentRawPair, foundFirst, foundSecond, distinct, ↓reduceIte]

/-- **Accepted handles are compatible with the swap between two points.** -/
theorem bindCompatible_of_readsAccepted {table : AcceptedHandles setup.informationGraph}
    {handlePairs : Handle setup.informationGraph → Option (Raw L × Raw L)}
    (reads : ReadsAccepted setup first second table handlePairs)
    {event : setup.informationGraph.EventId} {handle : Handle setup.informationGraph}
    (accepted : table (.inr event) = some handle) :
    BindCompatible (HiddenSwap.ofPairs (betweenPairs publicAgree succeed) handlePairs)
      event handle := by
  intro owner payload outputEq candidate
  have handleEq := reads _ _ accepted
  rcases betweenPair_binding succeed (field := .inr event) outputEq with
    ⟨eventNone, rawNone⟩ | ⟨left, right, eventPair, rawPair⟩
  · exact HiddenSwap.bindCompatible_ofPairs_none _ _ eventNone (handleEq.trans rawNone) owner
      payload outputEq candidate
  · exact HiddenSwap.bindCompatible_ofPairs _ _ outputEq left right eventPair
      (handleEq.trans rawPair) owner payload outputEq candidate

/-- **Initial handles are compatible with the swap** at a table accepting every
initial binding input's handle. -/
theorem initialHandlesCompatible_of_readsAccepted
    {table : AcceptedHandles setup.informationGraph}
    {handlePairs : Handle setup.informationGraph → Option (Raw L × Raw L)}
    (reads : ReadsAccepted setup first second table handlePairs)
    (initialAccepted : ∀ input owner payload,
      setup.informationGraph.inputLayout input = .binding owner payload →
        table (.inl input) = some (owner, .initial input)) :
    (HiddenSwap.ofPairs (betweenPairs publicAgree succeed)
      handlePairs).InitialHandlesCompatible := by
  apply HiddenSwap.initialHandlesCompatible_ofPairs
  intro input owner payload layoutEq
  rw [reads _ _ (initialAccepted input owner payload layoutEq)]
  exact betweenPair_binding succeed (field := .inl input) layoutEq

/-- A swap pair at a field whose cells agree at both points is absent. -/
theorem betweenPair_eq_none_of_agree {field : setup.informationGraph.Field} {name : VarId}
    {kind : CellTy Player L} (cell : fieldCell setup field = (name, kind))
    (agree : ProtocolState.cell? setup.program first name kind =
      ProtocolState.cell? setup.program second name kind) :
    betweenPair setup first second field = none := by
  rw [betweenPair_eq cell ((layout_fieldCell setup field).trans (by rw [cell]))]
  rw [agree]
  cases ProtocolState.cell? setup.program second name kind with
  | none => exact transportPair_none _
  | some value =>
      simp only [cellPair, ↓reduceIte]
      exact transportPair_none _

/-- A commitment pair at a cell whose values agree at both points is absent. -/
theorem commitmentRawPair_eq_none_of_agree {name : VarId} {owner : Player} {payload : L.Ty}
    (agree : ProtocolState.cell? setup.program first name (.commitment owner payload) =
      ProtocolState.cell? setup.program second name (.commitment owner payload)) :
    commitmentRawPair setup first second (name, .commitment owner payload) = none := by
  simp only [commitmentRawPair]
  rw [agree]
  cases ProtocolState.cell? setup.program second name (.commitment owner payload) with
  | none => rfl
  | some value => cases value <;> simp

/-- **The swap between two points fixes every reveal of a binding they agree on.** -/
theorem revealFixed_of_readsAccepted {table : AcceptedHandles setup.informationGraph}
    {handlePairs : Handle setup.informationGraph → Option (Raw L × Raw L)}
    (reads : ReadsAccepted setup first second table handlePairs)
    (state : EventGraphRuntime.State setup.informationGraph)
    (kept : ∀ field handle, state.accepted field = some handle → table field = some handle)
    (event : setup.informationGraph.EventId)
    (agree : ∀ owner payload binding checks outputEq codeEq,
      nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq codeEq
        →
      ProtocolState.cell? setup.program first (fieldCell setup binding.field).1
          (.commitment owner payload) =
        ProtocolState.cell? setup.program second (fieldCell setup binding.field).1
          (.commitment owner payload)) :
    RevealFixed (HiddenSwap.ofPairs (betweenPairs publicAgree succeed) handlePairs)
      state event := by
  unfold RevealFixed
  cases view : nodeView setup.informationGraph event with
  | bind | sample => trivial
  | resolve owner payload binding checks outputEq codeEq =>
      have same := agree owner payload binding checks outputEq codeEq view
      obtain ⟨name, _, _, cell⟩ := fieldCell_resolveBinding outputEq codeEq
      rw [cell] at same
      refine ⟨?_, fun handle accepted => ?_⟩
      · change EventGraph.pairSwap (betweenPair setup first second binding.field) = id
        rw [betweenPair_eq_none_of_agree cell same]
        rfl
      · change EventGraph.pairSwap (handlePairs handle) = id
        rw [reads _ _ (kept _ _ accepted), cell, commitmentRawPair_eq_none_of_agree same]
        rfl

end Vegas
