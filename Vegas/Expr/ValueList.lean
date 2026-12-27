module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple

@[expose] public section

/-! # The values of a concrete type, in a list

A check that tries every value of a type, such as `Vegas.SourceProgram.checkWellFormed`, needs these
values in a list. Integers have no such list. The list of all machine words exists, but nobody can
go through it. For these two types, and for the types built from them, the list here is empty. So a
list is never incomplete without being empty.
-/

namespace Vegas

/-- The values of a type, or the empty list if the type contains integers or machine words. -/
def valueList : (type : BaseTy) → List (Val type)
  | .int | .word => []
  | .bool => [false, true]
  | .range low length => (List.finRange (length + 1)).map fun offset =>
      ⟨low + offset.val, by have := offset.isLt; simp only [Set.mem_Icc]; omega⟩
  | .option payload => match valueList payload with
      | [] => []
      | value :: others => none :: (value :: others).map some
  | .result payload => match valueList payload with
      | [] => []
      | value :: others => .failure :: (value :: others).map .success

/-- The list of a type is empty or contains every value of the type. -/
theorem valueList_eq_nil_or_complete : (type : BaseTy) →
    valueList type = [] ∨ ∀ value, value ∈ valueList type
  | .int | .word => .inl rfl
  | .bool => .inr fun value => by cases value <;> simp [valueList]
  | .range low length => .inr fun ⟨value, above, below⟩ => by
      refine List.mem_map.mpr ⟨⟨(value - low).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      apply Subtype.ext
      change low + ((value - low).toNat : Int) = value
      omega
  | .option payload => by
      have complete := valueList_eq_nil_or_complete payload
      rw [valueList]
      split
      · exact .inl rfl
      · next listed =>
        rw [listed] at complete
        refine .inr fun value => ?_
        cases value with
        | none => exact List.mem_cons_self
        | some value =>
            exact List.mem_cons_of_mem _
              (List.mem_map_of_mem (complete.resolve_left (List.cons_ne_nil _ _) value))
  | .result payload => by
      have complete := valueList_eq_nil_or_complete payload
      rw [valueList]
      split
      · exact .inl rfl
      · next listed =>
        rw [listed] at complete
        refine .inr fun value => ?_
        cases value with
        | failure => exact List.mem_cons_self
        | success value =>
            exact List.mem_cons_of_mem _
              (List.mem_map_of_mem (complete.resolve_left (List.cons_ne_nil _ _) value))

end Vegas
