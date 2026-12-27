module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.ConcurrentGraph
public import Vegas.EventGraph.DependencyRounds

@[expose] public section

/-! # Dependency rounds in the two-binding, two-reveal example -/

namespace Vegas.Examples.OddsEvensConcurrent

open OddsEvens SourceProgram EventGraph

/-- Total source order takes four dependency rounds. Relaxing both independent pairs
takes exactly two. Scheduler ticks and actual inclusion latency are separate quantities. -/
theorem dependency_rounds :
    (∀ rounds, compiled.order.FitsRounds rounds ↔ 4 ≤ rounds) ∧
      graph.order.FitsRounds 2 ∧ ¬ graph.order.FitsRounds 1 := by
  classical
  let : NeZero compiled.order.eventCount := ⟨by decide⟩
  refine ⟨EventOrder.sequential_fitsRounds_iff 4, ?_, ?_⟩
  · apply compiled.combinedRelaxation_fits_two 2
    · intro prior event earlier before
      have only : prior.val = 0 ∧ event.val = 1 := by change prior.val < event.val at earlier; omega
      obtain ⟨rfl, rfl⟩ : prior = 0 ∧ event = 1 := ⟨Fin.ext only.1, Fin.ext only.2⟩
      exact bindings_independent
    · intro prior event earlier after
      have size : event.val < 4 := event.isLt
      have only : prior.val = 2 ∧ event.val = 3 := by change prior.val < event.val at earlier; omega
      obtain ⟨rfl, rfl⟩ : prior = 2 ∧ event = 3 := ⟨Fin.ext only.1, Fin.ext only.2⟩
      exact reveals_independent
  · apply EventOrder.not_fits_one (prior := (0 : graph.EventId)) (event := 2)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (EventOrder.sequential.mem_predecessors _ _).mpr (by decide)
    · intro disqualified
      exact disqualified.1
    · rintro ⟨_, _, _, _, _, right, _⟩
      cases right

end Vegas.Examples.OddsEvensConcurrent
