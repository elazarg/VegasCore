module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveEvaluation
public import Interaction.ReactiveRecall

@[expose] public section

/-! # The private recall update of a randomized control step -/

namespace Interaction.ReactiveApplication

open GameTheory.Protocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- The actor's control step appends one entry at its current view. Every
other player keeps its recall. -/
theorem controlStep_recall (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
    (players : Principal → app.Policy)
    (control : app.Control) {next : app.ProtocolState}
    (member : next ∈ (app.controlStep initial horizon scheduler players (some control)).support)
    (who : Principal) :
    ∃ control', next = some control' ∧
      (control.actor = some who → ∃ entry : app.PlayerEntry,
        entry.beforeView = control.execution.observe app who ∧
          control'.execution.logs who = control.execution.logs who ++ [entry]) ∧
      (control.actor ≠ some who →
        control'.execution.logs who = control.execution.logs who) := by
  rcases control with ⟨remaining, actor, execution⟩
  unfold ReactiveApplication.controlStep at member
  cases actor with
  | none =>
      have idle : (none : Option Principal) ≠ some who := fun same => by cases same
      cases remaining with
      | zero =>
          exact ⟨_, (PMF.mem_support_pure_iff _ _).mp member, fun acting => (idle acting).elim,
            fun _ => rfl⟩
      | succ remaining =>
          obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ member)
          obtain ⟨next', supported, rfl⟩ := PMF.support_map .. ▸ moved
          exact ⟨_, rfl, fun acting => (idle acting).elim, fun _ => congrFun
            (app.environmentStep_recall execution next' command
              supported)
            who⟩
  | some actor =>
      simp only [ReactiveApplication.actor, Option.bind_some] at member
      rw [PMF.mem_support_bind_iff] at member
      obtain ⟨action, _, reached⟩ := member
      refine ⟨_, (PMF.mem_support_pure_iff _ _).mp reached, ?_, ?_⟩
      · intro acting
        cases Option.some.inj acting
        simp only [↓reduceIte, Option.getD_some, ReactiveApplication.Execution.respond]
        rcases action with ⟨_ | _⟩ <;> exact ⟨_, rfl, rfl⟩
      · intro idle
        have different : who ≠ actor := fun same => idle (by rw [same])
        simp only [↓reduceIte, Option.getD_some]
        exact app.respond_recall_other execution actor who
          different _

end Interaction.ReactiveApplication
