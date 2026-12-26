module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMenuPolicy
public import Interaction.ReactiveRounds

@[expose] public section

/-! # Properties that know whose turn it is

Between an activation and the response of the player, the ledger waits for this player. A property
of the whole control, with the remaining budget and the player that the ledger waits for, can say
how many turns each player has had. It holds in all histories
(`Interaction.ReactiveApplication.TurnInvariant.history`) and after all rounds
(`Interaction.ReactiveApplication.TurnInvariant.runRounds`) if every step preserves it.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Protocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- Every step of the builder preserves the property, and so does every response that is
`allowed`. -/
structure TurnInvariant (scheduler : app.Scheduler)
    (allowed : Principal → app.Execution → app.Action → Prop) (property : app.Control → Prop) :
    Prop where
  respond : ∀ remaining who execution action, property ⟨remaining, some who, execution⟩ →
    allowed who execution action → property ⟨remaining, none, execution.respond app who action⟩
  environment : ∀ remaining execution next command, property ⟨remaining + 1, none, execution⟩ →
    command ∈ (scheduler execution.environmentRecall (execution.observeEnvironment app)).support →
    next ∈ (execution.environmentStep app command).support →
      property ⟨remaining, command.actor? app, next⟩

/-- Each player only gives responses that its policy allows. -/
def Follows (players : Principal → app.Policy) (who : Principal) (execution : app.Execution)
    (action : app.Action) : Prop :=
  action ∈ (players who (execution.logs who) (execution.observe app who)).support

variable {app} {scheduler : app.Scheduler}
  {allowed : Principal → app.Execution → app.Action → Prop} {property : app.Control → Prop}

namespace TurnInvariant

theorem dispatch (invariant : app.TurnInvariant scheduler allowed property)
    (players : Principal → app.Policy)
    (within : ∀ who execution action, app.Follows players who execution action →
      allowed who execution action)
    (remaining : ℕ) (command : app.Command) (execution next : app.Execution)
    (valid : property ⟨remaining + 1, none, execution⟩)
    (chosen : command ∈ (scheduler execution.environmentRecall
      (execution.observeEnvironment app)).support)
    (reached : next ∈ (app.dispatch players command execution).support) :
    property ⟨remaining, none, next⟩ := by
  obtain ⟨middle, moved, resumed⟩ := (PMF.mem_support_bind_iff ..).mp reached
  have between := invariant.environment remaining execution middle command valid chosen moved
  cases actor : command.actor? app with
  | none =>
      rw [actor] at between resumed
      cases (PMF.mem_support_pure_iff _ _).mp resumed
      exact between
  | some who =>
      rw [actor] at between resumed
      obtain ⟨action, played, rfl⟩ := (PMF.mem_support_map_iff ..).mp resumed
      exact invariant.respond remaining who middle action between (within who middle action played)

theorem runRounds (invariant : app.TurnInvariant scheduler allowed property)
    (players : Principal → app.Policy)
    (within : ∀ who execution action, app.Follows players who execution action →
      allowed who execution action)
    (remaining count : ℕ) (execution next : app.Execution)
    (valid : property ⟨remaining + count, none, execution⟩)
    (reached : next ∈ (app.runRounds scheduler players count execution).support) :
    property ⟨remaining, none, next⟩ := by
  induction count generalizing execution with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact valid
  | succ count ih =>
      obtain ⟨middle, moved, continued⟩ := (PMF.mem_support_bind_iff ..).mp reached
      obtain ⟨command, chosen, dispatched⟩ := (PMF.mem_support_bind_iff ..).mp moved
      exact ih middle (invariant.dispatch players within (remaining + count) command execution
        middle valid chosen dispatched) continued

/-- The property holds in every history if the players may respond as they like. -/
theorem history (invariant : app.TurnInvariant scheduler (fun _ _ _ => True) property)
    (initial : PMF app.State) (horizon : ℕ)
    (start : ∀ state ∈ initial.support, property ⟨horizon, none, Execution.initial app state⟩) :
    ∀ {state} (_ : (app.protocol initial horizon scheduler).Trace state) (control : app.Control),
      state = some control → property control := by
  intro state trace
  induction trace with
  | start => exact fun _ impossible => by cases impossible
  | @extend before _ prior joint legal reached ih =>
      intro after same
      subst same
      cases before with
      | none =>
          obtain ⟨state, supported, same⟩ := (PMF.mem_support_map_iff ..).mp reached
          cases same
          exact start state supported
      | some control =>
          have valid := ih control rfl
          rcases control with ⟨remaining, actor, execution⟩
          cases actor with
          | some who =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              exact invariant.respond remaining who execution _ valid trivial
          | none =>
              cases remaining with
              | zero => cases (PMF.mem_support_pure_iff _ _).mp reached; exact valid
              | succ remaining =>
                  obtain ⟨command, chosen, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
                  obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff ..).mp moved
                  cases same
                  exact invariant.environment remaining execution next command valid chosen
                    stepped

/-- Two profiles give the same law of the next `count` rounds if they agree on all turns in these
rounds. -/
theorem runRounds_congr (invariant : app.TurnInvariant scheduler allowed property)
    (players others : Principal → app.Policy)
    (within : ∀ who execution action, app.Follows players who execution action →
      allowed who execution action)
    (remaining count : ℕ) (execution : app.Execution)
    (valid : property ⟨remaining + count, none, execution⟩)
    (same : ∀ left who execution, remaining ≤ left → property ⟨left, some who, execution⟩ →
      players who (execution.logs who) (execution.observe app who) =
        others who (execution.logs who) (execution.observe app who)) :
    app.runRounds scheduler players count execution =
      app.runRounds scheduler others count execution := by
  induction count generalizing execution with
  | zero => rfl
  | succ count ih =>
      have first : app.round scheduler players execution =
          app.round scheduler others execution := by
        refine bind_congr_on_support _ fun command chosen => ?_
        refine bind_congr_on_support _ fun middle moved => ?_
        cases actor : command.actor? app with
        | none => rfl
        | some who =>
            have between := invariant.environment (remaining + count) execution middle command
              valid chosen moved
            rw [actor] at between
            change (players who _ _).map _ = (others who _ _).map _
            rw [same _ who middle (Nat.le_add_right ..) between]
      change (app.round scheduler players execution).bind _ =
        (app.round scheduler others execution).bind _
      rw [← first]
      refine bind_congr_on_support _ fun middle moved => ?_
      obtain ⟨command, chosen, dispatched⟩ := (PMF.mem_support_bind_iff ..).mp moved
      exact ih middle (invariant.dispatch players within (remaining + count) command execution
        middle valid chosen dispatched)

end TurnInvariant

end Interaction.ReactiveApplication
