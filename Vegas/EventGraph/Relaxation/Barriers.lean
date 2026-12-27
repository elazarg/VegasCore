module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Information.Basic

@[expose] public section

/-! # Public-barrier event dependencies

Public events form barriers. Between them, dependencies can leave different
players' bindings unordered, while one player's own bindings retain their order.
The construction depends on typed outputs, not source values or player policies.
-/

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr}

namespace EventField

/-- Two hidden binding events are controlled by the same player. -/
def SameBindingOwner : EventField Player L → EventField Player L → Prop
  | .binding left _, .binding right _ => left = right
  | _, _ => False

instance (left right : EventField Player L) : Decidable (left.SameBindingOwner right) := by
  cases left <;> cases right <;> simp only [SameBindingOwner] <;> infer_instance

end EventField

/-- Earlier public events, every event before a public barrier, and a player's
own earlier bindings are dependencies. Transitive dependencies through public
barriers follow from predecessor closure of cuts. -/
def barrierOrder {count : Nat} (outputs : Fin count → EventField Player L) : EventOrder where
  eventCount := count
  predecessors event := Finset.univ.filter fun prior =>
    prior.val < event.val ∧
      ((outputs prior).IsPublic ∨ (outputs event).IsPublic ∨
        (outputs prior).SameBindingOwner (outputs event))
  predecessor_lt := by
    intro event prior member
    exact (Finset.mem_filter.mp member).2.1

@[simp] theorem mem_barrierOrder {count : Nat}
    (outputs : Fin count → EventField Player L) (prior event : Fin count) :
    prior ∈ (barrierOrder outputs).predecessors event ↔
      prior.val < event.val ∧
        ((outputs prior).IsPublic ∨ (outputs event).IsPublic ∨
          (outputs prior).SameBindingOwner (outputs event)) := by
  simp [barrierOrder]

/-- A public event waits for every earlier event. -/
theorem barrierOrder_public_event {count : Nat}
    (outputs : Fin count → EventField Player L) {prior event : Fin count}
    (earlier : prior.val < event.val) (isPublic : (outputs event).IsPublic) :
    prior ∈ (barrierOrder outputs).predecessors event :=
  (mem_barrierOrder outputs prior event).mpr ⟨earlier, Or.inr (Or.inl isPublic)⟩

/-- Every event waits for all earlier public results. -/
theorem barrierOrder_public_prior {count : Nat}
    (outputs : Fin count → EventField Player L) {prior event : Fin count}
    (earlier : prior.val < event.val) (isPublic : (outputs prior).IsPublic) :
    prior ∈ (barrierOrder outputs).predecessors event :=
  (mem_barrierOrder outputs prior event).mpr ⟨earlier, Or.inl isPublic⟩

end Vegas.EventGraph
