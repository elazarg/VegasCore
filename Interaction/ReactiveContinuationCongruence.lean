module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRoundTrace
public import Interaction.ReactivePolicyInvariant

@[expose] public section

/-! # Continuation laws from legal activation records -/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu) (initial : PMF app.State) (horizon : Nat)
  (scheduler : app.Scheduler)

/-- Agreement is needed only at legal activations reachable within the invariant.
The continuation starts at any legal idle history, including an unreached one. -/
theorem runRounds_congr_of_trace (players other : Principal → app.Policy)
    (allowed : ∀ who, menu.Admissible initial horizon scheduler who (players who))
    {predicate : app.Execution → Prop} (inv : app.PolicyInvariant players predicate)
    (agree : ∀ n e who, (menu.protocol initial horizon scheduler).Trace (some ⟨n, some who, e⟩) →
      predicate e → players who (e.logs who) (e.observe app who) =
        other who (e.logs who) (e.observe app who))
    (reserve n : Nat) (e : app.Execution)
    (history : (menu.protocol initial horizon scheduler).Trace (some ⟨reserve + n, none, e⟩))
    (valid : predicate e) :
    app.runRounds scheduler players n e = app.runRounds scheduler other n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have step : app.round scheduler players e = app.round scheduler other e := by
      unfold round
      apply bind_congr_on_support _
      intro cmd chosen
      unfold dispatch
      apply bind_congr_on_support _
      intro next moved
      cases actor : cmd.actor? app with
      | none => rfl
      | some who =>
        obtain ⟨trace⟩ := menu.trace_environment initial horizon scheduler (reserve + n) e next cmd
          history chosen moved
        rw [actor] at trace
        exact congrArg (fun law => law.map (next.respond app who))
          (agree (reserve + n) next who trace (inv.environment e next cmd valid moved))
    simp only [runRounds, ← step]
    apply bind_congr_on_support _
    intro next reached
    obtain ⟨past⟩ := menu.trace_round_of_admissible initial horizon scheduler players allowed
      (reserve + n) e next history reached
    obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).1 reached
    exact ih next past (inv.dispatch cmd e next valid moved)

end Interaction.ReactiveApplication.ResponseMenu
