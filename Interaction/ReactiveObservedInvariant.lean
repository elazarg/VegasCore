module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecallInvariant

@[expose] public section

/-! # Persistent state facts certified by a player's remembered view -/

noncomputable section

namespace Interaction.ReactiveApplication

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  {predicate : app.State → Prop}

/-- An invariant known from one player's observation still holds whenever that
observation occurs in the player's recall. Other players may lack the signal. -/
theorem Invariant.of_recalled (inv : app.Invariant predicate) (owner : Principal)
    (signal : app.PlayerView → Prop)
    (sound : ∀ execution : app.Execution, signal (execution.observe app owner) →
      predicate execution.application)
    (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
    (control : app.Control) (trace : (app.protocol initial horizon scheduler).Trace (some control))
    (entry : app.PlayerEntry) (member : entry ∈ control.execution.logs owner)
    (seen : signal entry.beforeView) : predicate control.execution.application := by
  have keep : app.ServiceInvariant scheduler (fun e =>
      ∀ entry ∈ e.logs owner, signal entry.beforeView → predicate e.application) := {
    respond := by
      intro e who response previous entry recorded known
      apply inv.respond e who response
      rcases app.respond_entry_origin e who owner response entry recorded with old | ⟨rfl, view⟩
      · exact previous entry old known
      · exact sound e (view ▸ known)
    environment := by
      intro e next command previous _ worked entry recorded known
      apply inv.environmentStep e next command _ worked
      rw [app.environmentStep_recall e next command worked] at recorded
      exact previous entry recorded known }
  exact keep.history initial horizon (fun _ _ _ absent => nomatch absent) trace entry member seen

end Interaction.ReactiveApplication
