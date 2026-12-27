module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Basic
public import Vegas.Ledger.Contract.AutomaticInvariant

@[expose] public section

/-! # Activation origins and deadline protection

A live activation timestamp is either retained from before a transition or
created no earlier than its entry clock. A single transition is exact: it
keeps a timestamp or stamps a newly activated event with the clock at which it
starts. An activation at most one tick old is still within its deadline under
a feasible deadline configuration.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

section

/-! ## Service instructions

A service instruction reserves an opportunity: a player activation, a network opportunity, the
inclusion of an owner's latest packet, a chance sample, a clock tick, or an expiry check. Only
clock ticks advance time.
-/

variable {Player : Type}
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- A service instruction reserves an opportunity, never a player command. -/
inductive ServiceInstruction (graph : Vegas.EventGraph Player L) where
  | player (who : Player)
  | wire
  | includeLatest (event : graph.EventId) (owner : Player)
  | sample (event : graph.EventId)
  | tick
  | expire (event : graph.EventId)

end

section

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

namespace State

/-- A transition either retains a live activation timestamp or creates it no
earlier than the transition's entry clock. -/
def ActivationOrigin (before after : State graph) : Prop :=
  ∀ event entered, after.activatedAt event = some entered →
    event ∉ after.config.cut.completed →
      before.activatedAt event = some entered ∨ before.clock ≤ entered

omit [DecidableEq Player] in
theorem activationOrigin_of_activatedEq {before after : State graph}
    (activatedEq : after.activatedAt = before.activatedAt) :
    ActivationOrigin before after := by
  intro event entered activated unfinished
  exact Or.inl (by simpa only [activatedEq] using activated)

omit [DecidableEq Player] in
theorem activationOrigin_refresh (before : State graph) (config : graph.Config) :
    ActivationOrigin before
      { before with
        config
        activatedAt := refreshActivated config before.clock before.activatedAt } := by
  intro event entered activated unfinished
  change refreshActivated config before.clock before.activatedAt event = some entered at activated
  unfold refreshActivated at activated
  split at activated
  · rename_i ready
    cases actor : graph.actor? event with
    | none => simp [actor] at activated
    | some owner =>
        rw [actor] at activated
        cases prior : before.activatedAt event with
        | none =>
            right
            have same : before.clock = entered := by simpa [prior] using activated
            omega
        | some priorEntered =>
            left
            have same : priorEntered = entered := by simpa [prior] using activated
            exact congrArg some same
  · simp_all

omit [DecidableEq Player] in
theorem activationOrigin_of_refreshEq {before after : State graph}
    (activated : after.activatedAt =
      refreshActivated after.config before.clock before.activatedAt) :
    ActivationOrigin before after := by
  intro event entered value unfinished
  rw [activated] at value
  exact activationOrigin_refresh before after.config event entered value unfinished

omit [DecidableEq Player] in
theorem ActivationOrigin.trans {before middle after : State graph}
    (first : ActivationOrigin before middle)
    (second : ActivationOrigin middle after)
    (clock : before.clock ≤ middle.clock)
    (completed : middle.config.cut.completed ⊆ after.config.cut.completed) :
    ActivationOrigin before after := by
  intro event entered activated unfinished
  rcases second event entered activated unfinished with retained | created
  · have middleUnfinished : event ∉ middle.config.cut.completed := by
      intro done
      exact unfinished (completed done)
    exact first event entered retained middleUnfinished
  · exact Or.inr (clock.trans created)

end State

end

end Vegas.EventGraphRuntime

namespace Vegas.EventGraphRuntime.State

/-! ## Activation origins through automatic completion -/

open EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Automatic completion retains live activation times or starts them at the
unchanged clock, throughout its finite completion path. -/
theorem drainFuel_activationOrigin (fuel : Nat) (state : State graph) :
    ActivationOrigin state (state.drainFuel fuel) := by
  induction fuel generalizing state with
  | zero => exact activationOrigin_of_activatedEq rfl
  | succ fuel ih =>
      unfold drainFuel
      split
      · rename_i pending
        have eligible := Classical.choose_spec pending
        have first := activationOrigin_of_refreshEq
          (state.completeAutomatic_activatedAt _ eligible)
        have clock : state.clock ≤ (state.completeAutomatic _ eligible).clock := by
          change state.clock ≤ (state.completeFailure _ eligible.1).clock
          rw [(state.completeFailure_tables _ eligible.1).2.2]
        exact first.trans (ih _) clock
          ((state.completeAutomatic _ eligible).drainFuel_completed_subset fuel)
      · exact activationOrigin_of_activatedEq rfl

/-- Draining automatic events preserves activation origins without an
initialized-state or service assumption. -/
theorem drain_activationOrigin (state : State graph) :
    ActivationOrigin state state.drain :=
  drainFuel_activationOrigin _ state

end Vegas.EventGraphRuntime.State
