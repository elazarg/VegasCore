module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Protocol.SingleStep

@[expose] public section

/-! # Games in which a state determines its history

If no two histories of a game end in the same state, then the game can be followed by its
states alone (`GameTheory.Protocol.ExecutionProtocol.historyAt?`).
-/

noncomputable section

namespace GameTheory.Protocol.ExecutionProtocol

open Math.Probability

variable {ι : Type*} (E : ExecutionProtocol ι)

open Classical in
/-- The history that ends in a state, if there is one. -/
def historyAt? (state : E.State) : Option E.History :=
  if found : ∃ h : E.History, h.state = state then some found.choose else none

variable {E}

theorem historyAt?_eq_some (tree : Function.Injective fun h : E.History => h.state)
    {state : E.State} {h : E.History} : E.historyAt? state = some h ↔ h.state = state := by
  unfold historyAt?
  constructor
  · intro same
    split at same
    · rename_i found
      exact Option.some.inj same ▸ found.choose_spec
    · cases same
  · rintro rfl
    have found : ∃ k : E.History, k.state = h.state := ⟨h, rfl⟩
    rw [dite_eq_left found]
    exact congrArg some (tree found.choose_spec)

theorem historyAt?_extend (tree : Function.Injective fun h : E.History => h.state)
    (h : E.History) {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint)
    {target : E.State} (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support) :
    E.historyAt? target = some (h.extend legal reached) :=
  (historyAt?_eq_some tree).mpr rfl

/-- A step of the game, seen at the states. -/
theorem History.follow_map_some (tree : Function.Injective fun h : E.History => h.state)
    (h : E.History) {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint) :
    (h.follow joint).map some = (E.step h.state ⟨joint, legal⟩).map E.historyAt? :=
  h.follow_map_eq legal some E.historyAt? fun _ reached =>
    (historyAt?_extend tree h legal reached).symm

end GameTheory.Protocol.ExecutionProtocol
