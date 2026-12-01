module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.DependencyRelaxation
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # Parallel rounds required by an event order -/

namespace Vegas.EventOrder

/-- Events in one round may proceed in parallel. Every direct dependency must have
completed in a strictly earlier round. -/
def FitsRounds (order : EventOrder) (rounds : Nat) : Prop :=
  ∃ time : Fin order.eventCount → Fin rounds,
    ∀ ⦃prior event⦄, prior ∈ order.predecessors event → time prior < time event

/-- The source order requires exactly one dependency round per event. -/
theorem sequential_fitsRounds_iff (count rounds : Nat) :
    (EventOrder.sequential count).FitsRounds rounds ↔ count ≤ rounds := by
  constructor
  · rintro ⟨time, valid⟩
    have mono : StrictMono time := fun _ _ earlier => valid ((sequential.mem_predecessors _ _).2
      earlier)
    simpa using Fintype.card_le_of_injective time mono.injective
  · intro enough
    refine ⟨Fin.castLE enough, ?_⟩
    intro prior event member
    exact (sequential.mem_predecessors prior event).1 member

/-- A nonempty dependency precludes a single round. -/
theorem not_fits_one {order : EventOrder} {prior event : Fin order.eventCount}
    (edge : prior ∈ order.predecessors event) : ¬ order.FitsRounds 1 := by
  rintro ⟨time, valid⟩
  have lt := valid edge
  rw [Subsingleton.elim (time prior) (time event)] at lt
  exact (lt_irrefl _ lt)

end Vegas.EventOrder

namespace Vegas.EventGraph

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]

/-- For a block of distinct-owner bindings and a block of independent reveals, the combined
relaxation admits two dependency rounds. The blocks are allowed to have different sizes. -/
theorem combinedRelaxation_fits_two (graph : Vegas.EventGraph Player L) (cutoff : Nat)
    (bindings : ∀ prior event : graph.EventId, prior < event → event.val < cutoff →
      graph.IndependentBindings prior event)
    (reveals : ∀ prior event : graph.EventId, prior < event → cutoff ≤ prior.val →
      graph.IndependentReveals prior event) :
    graph.relaxReveals.relaxBindings.order.FitsRounds 2 := by
  let time := fun event : graph.EventId => if event.val < cutoff then (0 : Fin 2) else 1
  refine ⟨time, ?_⟩
  intro prior event edge
  obtain ⟨inReveal, keepBinding⟩ := (graph.relaxReveals.relaxBindings_predecessors _ _).1 edge
  obtain ⟨original, keepReveal⟩ := (graph.relaxReveals_predecessors _ _).1 inReveal
  have earlier := graph.order.predecessor_lt original
  have first : prior.val < cutoff := by
    by_contra! late
    exact keepReveal (reveals prior event earlier late)
  have second : ¬ event.val < cutoff := fun early =>
    keepBinding (bindings prior event earlier early)
  simp [time, first, second]

end Vegas.EventGraph
