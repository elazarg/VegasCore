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

theorem wellFormed : (setup 3).WellFormed :=
  (setup 3).wellFormed_of_check (initials := [Env.empty _]) valueList_eq_nil_or_complete
    (by simp [setup]) (by decide +kernel)

/-- With three doors, two different picks and the car can cover all of them. -/
theorem three_doors_not_wellFormed : ¬ (setup 2).WellFormed := by
  have all := (valueList_eq_nil_or_complete (door 2)).resolve_left (by decide)
  rw [← (setup 2).checkWellFormed_iff (values := valueList) (initials := [Env.empty _])
    ⟨all, all, all, all, all, all, trivial⟩ (by simp [setup])]
  decide +kernel

end Vegas.Examples.TwoGuests
