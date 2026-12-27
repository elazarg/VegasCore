module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.ValueList
public import Vegas.Source.Abstract.WellFormedCheck
public import VegasExamples.TwoGuests.Program

@[expose] public section

/-! # The host can always open a door with four doors, but not with three

Both cases are decided by the check of `Vegas.SourceProgram.checkWellFormed`, which goes through all
plays of the abstract game.
-/

namespace Vegas.Examples.TwoGuests

open SourceProgram

theorem checkWellFormed_iff (n : Nat) :
    (program n).checkWellFormed (L := simpleExpr) valueList [Env.empty _] = true ↔
      (setup n).WellFormed :=
  have all := mem_valueList (type := door n) rfl
  (setup n).checkWellFormed_iff ⟨all, all, all, all, all, all, trivial⟩ (by simp [setup])

theorem wellFormed : (setup 3).WellFormed :=
  (checkWellFormed_iff 3).1 (by decide +kernel)

/-- With three doors, two different picks and the car can cover all of them. -/
theorem three_doors_not_wellFormed : ¬ (setup 2).WellFormed := by
  rw [← checkWellFormed_iff]
  decide +kernel

end Vegas.Examples.TwoGuests
