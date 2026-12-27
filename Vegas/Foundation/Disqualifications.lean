module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Mathlib.Data.Finset.Image

@[expose] public section

/-! # The record of disqualifications

Each completed instruction contributes one public entry, newest first.
`some player` records a newly disqualified player; `none` records completion without
a new disqualification. Keeping the entries preserves when a disqualification was observed.
The current set of disqualified players is derived from this record.
-/

namespace Vegas

/-- Disqualification events, indexed by their position among completed instructions. -/
structure Disqualifications (Player : Type) where
  events : List (Option Player)
deriving DecidableEq

namespace Disqualifications

variable {Player : Type} [DecidableEq Player]

/-- Players whose disqualification has become public. -/
def disqualified (history : Disqualifications Player) : Finset Player :=
  (history.events.filterMap id).toFinset

/-- Complete one instruction, retaining its disqualification event if any. -/
def record (history : Disqualifications Player) (event : Option Player) : Disqualifications Player
    :=
  ⟨event :: history.events⟩

/-- The public record before the most recently completed instruction. -/
def back (history : Disqualifications Player) : Disqualifications Player := ⟨history.events.tail⟩

omit [DecidableEq Player] in
@[simp] theorem back_record (history : Disqualifications Player) (event : Option Player) :
    (history.record event).back = history := by cases history; rfl

@[simp] theorem disqualified_record_none (history : Disqualifications Player) :
    (history.record none).disqualified = history.disqualified := rfl

@[simp] theorem disqualified_record_some (history : Disqualifications Player) (who : Player) :
    (history.record (some who)).disqualified = insert who history.disqualified := by
  simp [disqualified, record]

/-- Completing another instruction never removes a disqualification. -/
theorem disqualified_mono (history : Disqualifications Player) (event : Option Player) :
    history.disqualified ⊆ (history.record event).disqualified := by
  cases event with
  | none => exact Finset.Subset.refl _
  | some who =>
      simpa only [disqualified_record_some] using Finset.subset_insert who history.disqualified

end Disqualifications

end Vegas
