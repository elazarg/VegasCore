module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRoundTrace

@[expose] public section

/-! # Induction over ledger continuations with legal-history response hypotheses -/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu) (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

/-- An operational invariant need only be checked at represented legal activations.
The starting history can have zero probability under the continuation policies. -/
theorem runRounds_preserves_of_legal_activations (players : Principal → app.Policy)
    (admissible : ∀ i, menu.Admissible initial horizon builder i (players i))
    (P : app.Execution → Prop)
    (response : ∀ n e who, (menu.protocol initial horizon builder).Trace
      (some ⟨n, some who, e⟩) → P e → ∀ x ∈ (players who (e.logs who) (e.observe app who)).support,
        P (e.respond app who x))
    (environment : ∀ e next cmd, P e → next ∈ (e.environmentStep app cmd).support → P next)
    (reserve count : Nat) (e final : app.Execution)
    (legal : (menu.protocol initial horizon builder).Trace (some ⟨reserve + count, none, e⟩))
    (before : P e) (reached : final ∈ (app.runRounds builder players count e).support) :
    P final := by
  induction count generalizing e with
  | zero => cases (PMF.mem_support_pure_iff ..).mp reached; exact before
  | succ count ih =>
    obtain ⟨middle, step, rest⟩ := (PMF.mem_support_bind_iff ..).mp reached
    obtain ⟨history⟩ := menu.trace_round_of_admissible initial horizon builder players
      admissible (reserve + count) e middle legal step
    apply ih middle history _ rest
    obtain ⟨cmd, selected, taken⟩ := (PMF.mem_support_bind_iff ..).mp step
    obtain ⟨observed, moved, resumed⟩ := (PMF.mem_support_bind_iff ..).mp taken
    have valid := environment e observed cmd before moved
    obtain ⟨active⟩ := menu.trace_environment initial horizon builder (reserve + count)
      e observed cmd legal selected moved
    change middle ∈ (app.resume players (cmd.actor? app) observed).support at resumed
    cases actor : cmd.actor? app with
    | none =>
      rw [actor, resume, PMF.mem_support_pure_iff] at resumed
      exact resumed ▸ valid
    | some who =>
      rw [actor] at resumed active
      obtain ⟨x, chosen, rfl⟩ := (PMF.mem_support_map_iff ..).mp resumed
      exact response _ observed who active valid x chosen

end Interaction.ReactiveApplication.ResponseMenu
