module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple

@[expose] public section

/-! # The values of a concrete type, in a list

A check that tries every value of a type, such as `Vegas.SourceProgram.checkWellFormed`, needs these
values in a list. Every finite type has such a list, machine words included. The list of all words
is far too long to go through, but the theorems about the check hold for it as for any other list.
Integers have no such list, and for the types built from them the list here is empty. So a list is
never incomplete without being empty.
-/

namespace Vegas

/-- The values of a type, or the empty list if the type is infinite. -/
def valueList : (type : BaseTy) → List (Val type)
  | .int => []
  | .bool => [false, true]
  | .word => (List.finRange (2 ^ wordBits)).map BitVec.ofFin
  | .range low length => (List.finRange (length + 1)).map fun offset =>
      ⟨low + offset.val, by have := offset.isLt; simp only [Set.mem_Icc]; omega⟩
  | .option payload => match valueList payload with
      | [] => []
      | value :: others => none :: (value :: others).map some
  | .result payload => match valueList payload with
      | [] => []
      | value :: others => .failure :: (value :: others).map .success

private theorem valueList_infinite_or_complete : (type : BaseTy) →
    (valueList type = [] ∧ Infinite (Val type)) ∨ ∀ value, value ∈ valueList type
  | .int => .inl ⟨rfl, Int.infinite⟩
  | .bool => .inr fun value => by cases value <;> simp [valueList]
  | .word => .inr fun value => List.mem_map.mpr ⟨value.toFin, List.mem_finRange _, rfl⟩
  | .range low length => .inr fun ⟨value, above, below⟩ => by
      refine List.mem_map.mpr ⟨⟨(value - low).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      apply Subtype.ext
      change low + ((value - low).toNat : Int) = value
      omega
  | .option payload => by
      rcases valueList_infinite_or_complete payload with ⟨empty, infinite⟩ | complete
      · exact .inl ⟨by rw [valueList, empty], Infinite.of_injective _ (Option.some_injective _)⟩
      · refine .inr fun value => ?_
        rw [valueList]
        split
        · next empty => exact absurd (complete (defaultValue payload)) (by simp [empty])
        · next listed =>
          rw [← listed]
          cases value with
          | none => exact List.mem_cons_self
          | some value => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (complete value))
  | .result payload => by
      rcases valueList_infinite_or_complete payload with ⟨empty, infinite⟩ | complete
      · exact .inl ⟨by rw [valueList, empty], Infinite.of_injective PublicationResult.success
          fun _ _ same => PublicationResult.success.inj same⟩
      · refine .inr fun value => ?_
        rw [valueList]
        split
        · next empty => exact absurd (complete (defaultValue payload)) (by simp [empty])
        · next listed =>
          rw [← listed]
          cases value with
          | failure => exact List.mem_cons_self
          | success value => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (complete value))

/-- The list of a finite type contains every value of the type. -/
theorem valueList_complete (type : BaseTy) (finite : Finite (Val type)) (value : Val type) :
    value ∈ valueList type :=
  (valueList_infinite_or_complete type).resolve_left
    (fun infinite => infinite.2.not_finite finite) value

/-- The list of any type is empty or contains every value of the type. -/
theorem valueList_eq_nil_or_complete (type : BaseTy) :
    valueList type = [] ∨ ∀ value, value ∈ valueList type :=
  (valueList_infinite_or_complete type).imp_left And.left

end Vegas
