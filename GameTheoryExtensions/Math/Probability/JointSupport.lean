module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.Joint

@[expose] public section

namespace GameTheory.Math.Probability

/-- A supported joint draw retains both a supported seed and a supported
conditional sample. -/
theorem mem_support_bindPairLaw {α β : Type*} (prior : PMF α) (kernel : α → PMF β)
    (point : α × β) :
    point ∈ (bindPairLaw prior kernel).support ↔
      point.1 ∈ prior.support ∧ point.2 ∈ (kernel point.1).support := by
  rw [bindPairLaw, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨seed, supported, selected⟩
    obtain ⟨sample, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp selected
    exact ⟨supported, reached⟩
  · intro h
    exact ⟨point.1, h.1, (PMF.mem_support_map_iff ..).mpr ⟨point.2, h.2, rfl⟩⟩

end GameTheory.Math.Probability
