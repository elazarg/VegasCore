module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealService
public import Vegas.Pending.ValueSwapPairs
public import Vegas.Pending.ReactiveAcceptedOutput

@[expose] public section

/-! # The swap between two views of one owner

Two views of a player `who` that agree on everything operational can differ only
in what `who` alone sees: the values of its private fields, its own private
inputs and bindings, and the values prepared at its own handles. The owner swap
between two such views (`Vegas.ownerSwap`) transposes, at each private field of
`who`, the two stored values when both are present, distinct and not failures,
and at each handle of `who`, the two prepared values when both are openable and
distinct.

The owner swap does not depend on the order of the two views
(`Vegas.ownerSwap_comm`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- A field is private to `who`: `who` sees it and it is not public. -/
def PrivateTo (who : Player) (field : setup.informationGraph.Field) : Prop :=
  setup.informationGraph.fieldVisibleTo who field ∧ ¬ setup.informationGraph.fieldPublic field

/-- A binding field of `who` is private to `who`. -/
theorem privateTo_of_binding {who : Player} {field : setup.informationGraph.Field} {payload : L.Ty}
    (layoutEq : setup.informationGraph.layout field = .binding who payload) : PrivateTo who field
      := by
  refine ⟨?_, ?_⟩
  · unfold EventGraph.fieldVisibleTo
    rw [layoutEq]
    rfl
  · unfold EventGraph.fieldPublic
    rw [layoutEq]
    exact id

section Pairs

variable (who : Player) (first second : PlayerView setup.informationGraph)

open Classical in
/-- The pair of two stored values at a field: both present, distinct and not
failures. -/
def ownerValuePair (field : setup.informationGraph.Field) :
    Option ((setup.informationGraph.layout field).Value × (setup.informationGraph.layout
      field).Value) :=
  if PrivateTo who field then
    match first.observation.store field, second.observation.store field with
    | some left, some right =>
        if left = right ∨ (setup.informationGraph.layout field).IsFailure left ∨
            (setup.informationGraph.layout field).IsFailure right then none
        else some (left, right)
    | _, _ => none
  else none

theorem ownerValuePair_public {field : setup.informationGraph.Field}
    (isPublic : setup.informationGraph.fieldPublic field) :
    ownerValuePair who first second field = none := by
  unfold ownerValuePair
  have notPrivate : ¬ PrivateTo who field := fun privateTo => privateTo.2 isPublic
  simp [notPrivate]

/-- **The owner pairs** between two views of `who`. -/
def ownerPairs : setup.informationGraph.SwapPairs where
  pair := ownerValuePair who first second
  public_none _ isPublic := ownerValuePair_public who first second isPublic
  binding_success event owner payload outputEq left right paired := by
    unfold ownerValuePair at paired
    split_ifs at paired with privateTo
    split at paired
    · rename_i firstValue secondValue _ _
      split_ifs at paired with excluded
      cases paired
      have general : ∀ (kind : EventGraph.EventField Player L)
          (kindEq : kind = .binding owner payload),
          kind.IsFailure (cast (congrArg EventGraph.EventField.Value kindEq.symm) .failure) := by
        rintro _ rfl
        rfl
      have notFailure : ∀ value : (setup.informationGraph.layout (.inr event)).Value,
          ¬ (setup.informationGraph.layout (.inr event)).IsFailure value →
            value ≠ cast (congrArg EventGraph.EventField.Value outputEq.symm) .failure := by
        intro value notFailed same
        apply notFailed
        rw [same]
        exact general _ outputEq
      push Not at excluded
      exact ⟨notFailure _ excluded.2.1, notFailure _ excluded.2.2⟩
    · cases paired

open Classical in
/-- **The owner handle pairs**: at each handle of `who`, the two prepared values
when both are openable and distinct. -/
def ownerHandlePairs (handle : Handle setup.informationGraph) : Option (Raw L × Raw L) :=
  if handle.1 = who then
    match first.candidates handle.2, second.candidates handle.2 with
    | .openable left, .openable right => if left = right then none else some (left, right)
    | _, _ => none
  else none

/-- **The owner swap** between two views of `who`. -/
def ownerSwap : HiddenSwap setup.informationGraph :=
  HiddenSwap.ofPairs (ownerPairs who first second) (ownerHandlePairs who first second)


theorem pairSwap_ownerValuePair_comm (field : setup.informationGraph.Field) :
    EventGraph.pairSwap (ownerValuePair who second first field) =
      EventGraph.pairSwap (ownerValuePair who first second field) := by
  unfold ownerValuePair
  split_ifs
  · rcases first.observation.store field with _ | left <;>
    rcases second.observation.store field with _ | right
    all_goals try rfl
    by_cases excluded : left = right ∨ (setup.informationGraph.layout field).IsFailure left ∨
        (setup.informationGraph.layout field).IsFailure right
    · have swapped : right = left ∨ (setup.informationGraph.layout field).IsFailure right ∨
          (setup.informationGraph.layout field).IsFailure left := by
        rcases excluded with same | failed | failed
        · exact Or.inl same.symm
        · exact Or.inr (Or.inr failed)
        · exact Or.inr (Or.inl failed)
      simp only [excluded, swapped, ↓reduceIte]
    · have swapped : ¬ (right = left ∨ (setup.informationGraph.layout field).IsFailure right ∨
          (setup.informationGraph.layout field).IsFailure left) := by
        intro bad
        apply excluded
        rcases bad with same | failed | failed
        · exact Or.inl same.symm
        · exact Or.inr (Or.inr failed)
        · exact Or.inr (Or.inl failed)
      simp only [excluded, swapped, ↓reduceIte]
      exact EventGraph.pairSwap_comm _ _
  · rfl

theorem pairSwap_ownerHandlePairs_comm (handle : Handle setup.informationGraph) :
    EventGraph.pairSwap (ownerHandlePairs who second first handle) =
      EventGraph.pairSwap (ownerHandlePairs who first second handle) := by
  unfold ownerHandlePairs
  split_ifs
  · rcases first.candidates handle.2 with _ | left | _ <;>
    rcases second.candidates handle.2 with _ | right | _
    all_goals try rfl
    by_cases same : left = right
    · subst same
      simp
    · have other : right ≠ left := fun equal => same equal.symm
      simp only [same, other, ↓reduceIte]
      exact EventGraph.pairSwap_comm _ _
  · rfl

/-- **The owner swap does not depend on the order of the two views.** -/
theorem ownerSwap_comm : ownerSwap who second first = ownerSwap who first second := by
  have values := EventGraph.ValueSwap.ofPairs_congr (first := ownerPairs who second first)
    (second := ownerPairs who first second) (pairSwap_ownerValuePair_comm who first second)
  have raws : (fun handle => EventGraph.pairSwap (ownerHandlePairs who second first handle)) =
      (fun handle => EventGraph.pairSwap (ownerHandlePairs who first second handle)) :=
    funext (pairSwap_ownerHandlePairs_comm who first second)
  unfold ownerSwap HiddenSwap.ofPairs
  congr 1

/-- A slot both views hold alike carries no owner pair. -/
theorem ownerHandlePairs_of_candidates_eq {slot : CandidateSlot setup.informationGraph}
    (same : first.candidates slot = second.candidates slot) :
    ownerHandlePairs who first second (who, slot) = none := by
  unfold ownerHandlePairs
  simp only [↓reduceIte]
  rw [same]
  cases second.candidates slot with
  | openable raw => simp
  | fresh | unopenable => rfl

end Pairs

end Vegas
