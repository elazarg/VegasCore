module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.TwoGuests.Program
public import Vegas.EventGraph.Relaxation.Rounds

@[expose] public section

/-! # What two-guest Monty Hall compiles to

The twelve instructions become twelve events. The declared reads leave the binding of the open
door without predecessors. The reveal of that door carries the two clauses about the picks, and the
reveal of the car carries the clause about the car. The relaxed graph
restores the public barriers and runs in six layers.
-/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram EventGraph

/-- The graph of declared reads. -/
abbrev dataflow : Vegas.EventGraph Player simpleExpr := (setup 3).dataflowGraph

/-- The graph that keeps every earlier instruction. -/
abbrev programOrder : Vegas.EventGraph Player simpleExpr := (setup 3).programOrderGraph

abbrev dependencies := dataflow.bindingDependencies (setup 3).revealDependencies

/-- The relaxed graph: independent bindings and independent reveals are unordered. -/
abbrev relaxed : Vegas.EventGraph Player simpleExpr := dataflow.withDependencies dependencies

theorem event_count : dataflow.order.eventCount = 12 := rfl

/-- The numbers of the events whose outputs each event reads. -/
def reads : Fin 12 → List Nat :=
  ![[], [], [], [1], [2], [], [3, 4, 5], [], [], [6, 7], [6, 8], [0, 6]]

theorem dataflow_predecessors (prior event : dataflow.EventId) :
    prior ∈ dataflow.order.predecessors event ↔ prior.val ∈ reads event := by
  have table : ∀ event prior : Fin 12,
      decide ((show dataflow.EventId from prior) ∈ dataflow.order.predecessors event) =
        decide (prior.val ∈ reads event) := by decide
  exact decide_eq_decide.1 (table event prior)

/-- The layer of each event in the relaxed graph. -/
def layer : Fin 12 → Fin 6 := ![0, 0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 5]

private def bindingsDiffer : EventField Player simpleExpr → EventField Player simpleExpr → Bool
  | .binding left _, .binding right _ => decide (left ≠ right)
  | _, _ => false

private theorem independentBindings_iff (prior event : dataflow.EventId) :
    dataflow.IndependentBindings prior event ↔
      bindingsDiffer (dataflow.outputLayout prior) (dataflow.outputLayout event) = true := by
  constructor
  · rintro ⟨left, right, _, _, leftEq, rightEq, different⟩
    rw [leftEq, rightEq]
    exact decide_eq_true different
  · intro differ
    generalize first : dataflow.outputLayout prior = priorField at differ
    generalize second : dataflow.outputLayout event = eventField at differ
    cases priorField <;> cases eventField <;>
      simp only [bindingsDiffer, Bool.false_eq_true] at differ
    exact ⟨_, _, _, _, first, second, of_decide_eq_true differ⟩

private instance (prior event : dataflow.EventId) :
    Decidable (dataflow.IndependentBindings prior event) :=
  decidable_of_iff _ (independentBindings_iff prior event).symm

private instance (prior event : dataflow.EventId) :
    Decidable (dataflow.IndependentReveals prior event) := by
  unfold IndependentReveals
  infer_instance

private theorem layer_table : ∀ prior event : dataflow.EventId,
    ((prior < event ∧ ¬ dataflow.IndependentReveals prior event) ∧
        ¬ dataflow.IndependentBindings prior event → layer prior < layer event) ∧
      ((layer prior).val + 1 = (layer event).val →
        (prior < event ∧ ¬ dataflow.IndependentReveals prior event) ∧
          ¬ dataflow.IndependentBindings prior event) := by
  decide

private theorem mem_relaxed (prior event : relaxed.EventId) :
    prior ∈ relaxed.order.predecessors event ↔
      (prior < event ∧ ¬ dataflow.IndependentReveals prior event) ∧
        ¬ dataflow.IndependentBindings prior event := by
  exact ((programOrder.relaxReveals.relaxBindings_predecessors prior event).trans
    (and_congr_left' ((programOrder.relaxReveals_predecessors prior event).trans
      (and_congr_left' (EventOrder.sequential.mem_predecessors prior event)))))

theorem layer_lt (prior event : relaxed.EventId)
    (edge : prior ∈ relaxed.order.predecessors event) : layer prior < layer event :=
  (layer_table prior event).1 ((mem_relaxed prior event).1 edge)

theorem adjacent_layers (prior event : relaxed.EventId)
    (adjacent : (layer prior).val + 1 = (layer event).val) :
    prior ∈ relaxed.order.predecessors event :=
  (mem_relaxed prior event).2 ((layer_table prior event).2 adjacent)

/-- An event of the relaxed graph waits, directly or through other events, for exactly the
events of the earlier layers. -/
theorem relaxed_waits_iff (prior event : relaxed.EventId) :
    Relation.TransGen (fun prior event => prior ∈ relaxed.order.predecessors event) prior event ↔
      layer prior < layer event := by
  constructor
  · intro path
    induction path with
    | single edge => exact layer_lt _ _ edge
    | tail _ edge earlier => exact earlier.trans (layer_lt _ _ edge)
  · have inhabited : ∀ index : Fin 6, ∃ event : relaxed.EventId, layer event = index := by
      intro index
      refine ⟨(![0, 3, 5, 6, 7, 9] : Fin 6 → Fin 12) index, ?_⟩
      revert index
      decide
    suffices ∀ distance (event : relaxed.EventId),
        (layer event).val = (layer prior).val + distance + 1 →
          Relation.TransGen (fun prior event => prior ∈ relaxed.order.predecessors event)
            prior event by
      intro earlier
      exact this ((layer event).val - (layer prior).val - 1) event (by
        have : (layer prior).val < (layer event).val := earlier
        omega)
    intro distance
    induction distance with
    | zero => exact fun event same => .single (adjacent_layers _ _ same.symm)
    | succ distance earlier =>
        intro event same
        obtain ⟨middle, at_⟩ := inhabited ⟨(layer prior).val + distance + 1, by
          have := (layer event).isLt
          omega⟩
        have value : (layer middle).val = (layer prior).val + distance + 1 := by rw [at_]
        exact .tail (earlier middle value) (adjacent_layers _ _ (by omega))

/-- Source order needs twelve rounds and the relaxed graph six. -/
theorem dependency_rounds (rounds : Nat) :
    (programOrder.order.FitsRounds rounds ↔ 12 ≤ rounds) ∧
      (relaxed.order.FitsRounds rounds ↔ 6 ≤ rounds) := by
  refine ⟨EventOrder.sequential_fitsRounds_iff 12 rounds, ?_, ?_⟩
  · rintro ⟨time, valid⟩
    let first : Fin 6 → Fin 12 := ![0, 3, 5, 6, 7, 9]
    have mono : StrictMono fun index : Fin 6 => time (first index) := by
      refine Fin.strictMono_iff_lt_succ.2 fun index => valid (adjacent_layers _ _ ?_)
      revert index
      decide
    simpa using Fintype.card_le_of_injective _ mono.injective
  · intro enough
    exact ⟨fun event => Fin.castLE enough (layer event), fun prior event member =>
      layer_lt prior event member⟩

end Vegas.Examples.TwoGuests
