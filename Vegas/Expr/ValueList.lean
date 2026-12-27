module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple

@[expose] public section

/-! # The values of a concrete type, in a list

A check that tries every value of a type, such as `Vegas.SourceProgram.checkWellFormed`, needs these
values in a list. Integers have no such list. The list of all machine words exists, but nobody can
go through it, so both types count as unlisted here.
-/

namespace Vegas

/-- Whether `Vegas.valueList` lists the values of the type. -/
def BaseTy.listed : BaseTy → Bool
  | .int | .word => false
  | .bool | .range _ _ => true
  | .option payload | .result payload => payload.listed

/-- The values of a type. The list is of no use if the type is not `Vegas.BaseTy.listed`. -/
def valueList : (type : BaseTy) → List (Val type)
  | .int | .word => []
  | .bool => [false, true]
  | .range low length => (List.finRange (length + 1)).map fun offset =>
      ⟨low + offset.val, by have := offset.isLt; simp only [Set.mem_Icc]; omega⟩
  | .option payload => none :: (valueList payload).map some
  | .result payload => .failure :: (valueList payload).map .success

/-- Every value of a listed type is in the list. -/
theorem mem_valueList : {type : BaseTy} → type.listed = true → ∀ value, value ∈ valueList type
  | .bool, _, value => by cases value <;> simp [valueList]
  | .range low length, _, ⟨value, above, below⟩ => by
      refine List.mem_map.mpr ⟨⟨(value - low).toNat, by omega⟩, List.mem_finRange _, ?_⟩
      apply Subtype.ext
      change low + ((value - low).toNat : Int) = value
      omega
  | .option _, listed, none => List.mem_cons_self
  | .option payload, listed, some value =>
      List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_valueList (type := payload) listed value))
  | .result _, listed, .failure => List.mem_cons_self
  | .result payload, listed, .success value =>
      List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_valueList (type := payload) listed value))

end Vegas
