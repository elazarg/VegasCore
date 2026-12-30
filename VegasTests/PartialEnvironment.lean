module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.PartialEnvironment

@[expose] public section

/-! # Typed selection and missing variables in partial environments -/

namespace VegasTests.PartialEnvironment

open Vegas

inductive Var where
  | flag
  | count
  deriving DecidableEq

def Value : Var → Type
  | .flag => Bool
  | .count => Nat

def countsAtZero (name : VarId) (var : Var) : Prop := name = 0 ∧ var = .count

instance (name : VarId) (var : Var) : Decidable (countsAtZero name var) :=
  inferInstanceAs (Decidable (name = 0 ∧ var = .count))

def mixed : Ctx Var := [(0, .flag), (0, .count), (1, .count)]

def mixedLookup : {name : VarId} → {kind : Var} →
    HasVar mixed name kind → Option (Value kind)
  | _, _, .here => none
  | _, _, .there .here => some (7 : Nat)
  | _, _, .there (.there .here) => none
  | _, _, .there (.there (.there ref)) => nomatch ref

/-- A missing flag at the same name, and an irrelevant missing count, do not
block the selected count. Selection distinguishes the two types at name zero. -/
theorem irrelevant_missing_positions :
    (PartialEnvironment.collect? countsAtZero mixed (fun ref _ => mixedLookup ref)).map
      (fun get => get (.there .here) ⟨rfl, rfl⟩) = some (7 : Nat) := by
  rfl

/-- The same lookup fails when the missing flag is selected as well. -/
theorem selected_missing_position :
    PartialEnvironment.collect? (fun name (_ : Var) => name = 0) mixed
      (fun ref _ => mixedLookup ref) = none := by
  rfl

def repeated : Ctx Var := [(0, .count), (0, .count)]

def repeatedLookup : {name : VarId} → {kind : Var} →
    HasVar repeated name kind → Option (Value kind)
  | _, _, .here => some (7 : Nat)
  | _, _, .there .here => some (9 : Nat)
  | _, _, .there (.there ref) => nomatch ref

/-- Even equal names and equal types retain distinct context positions. No
unique-name premise or canonicalized variable lookup is involved. -/
theorem repeated_names_retain_positions :
    (PartialEnvironment.collect? countsAtZero repeated (fun ref _ => repeatedLookup ref)).map
      (fun get => (get .here ⟨rfl, rfl⟩, get (.there .here) ⟨rfl, rfl⟩)) =
        some ((7 : Nat), (9 : Nat)) := by
  rfl

end VegasTests.PartialEnvironment
