module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecallInvariant

@[expose] public section

/-! # Persistent state facts certified by a player's remembered view -/

noncomputable section

namespace Interaction.ReactiveApplication

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  {predicate : app.State → Prop}

/-- A remembered response can establish a persistent fact even when its
before-view did not yet satisfy the fact. -/
theorem Invariant.of_recalled_action (inv : app.Invariant predicate) (owner : Principal)
    (signal : app.PlayerView → app.Action → Prop)
    (sound : ∀ (e : app.Execution) x, signal (e.observe app owner) x →
      predicate (e.respond app owner x).application)
    (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
    (control : app.Control) (trace : (app.protocol initial horizon scheduler).Trace (some control))
    (entry : app.PlayerEntry) (member : entry ∈ control.execution.logs owner)
    (seen : signal entry.beforeView entry.action) : predicate control.execution.application := by
  have keep : app.ServiceInvariant scheduler (fun e =>
      ∀ entry ∈ e.logs owner, signal entry.beforeView entry.action → predicate e.application) := {
    respond := by
      intro e who response previous entry recorded known
      by_cases old : entry ∈ e.logs owner
      · exact inv.respond e who response (previous entry old known)
      obtain ⟨rfl, _⟩ :=
        (app.respond_entry_origin e who owner response entry recorded).resolve_left old
      rcases response with ⟨_ | material⟩ <;>
        simp only [Execution.respond, ↓reduceIte] at recorded <;>
        obtain rfl := List.mem_singleton.mp ((List.mem_append.mp recorded).resolve_left old) <;>
        exact sound e _ known
    environment := by
      intro e next command previous _ worked entry recorded known
      rw [app.environmentStep_recall e next command worked] at recorded
      exact inv.environmentStep e next command (previous entry recorded known) worked }
  exact keep.history initial horizon (fun _ _ _ absent => nomatch absent) trace entry member seen

/-- An invariant known from one player's observation still holds whenever that
observation occurs in the player's recall. Other players may lack the signal. -/
theorem Invariant.of_recalled (inv : app.Invariant predicate) (owner : Principal)
    (signal : app.PlayerView → Prop)
    (sound : ∀ execution : app.Execution, signal (execution.observe app owner) →
      predicate execution.application)
    (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
    (control : app.Control) (trace : (app.protocol initial horizon scheduler).Trace (some control))
    (entry : app.PlayerEntry) (member : entry ∈ control.execution.logs owner)
    (seen : signal entry.beforeView) : predicate control.execution.application :=
  inv.of_recalled_action owner (fun view _ => signal view)
    (fun e x seen => inv.respond e owner x (sound e seen)) initial horizon scheduler
    control trace entry member seen

end Interaction.ReactiveApplication
