module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Basic
public import Vegas.Ledger.Contract.AutomaticInvariant

@[expose] public section

/-! # Ready times and deadlines

A live ready timestamp is either retained from before a transition or
created no earlier than its entry clock. A single transition is exact: it
keeps a timestamp or stamps a newly ready event with the clock at which it
starts. An activation at most one tick old is still within its deadline under
a feasible deadline configuration.
-/

noncomputable section

namespace Vegas.Ledger

section

/-! ## Instructions of the builder

A builder instruction reserves an opportunity: a player activation, a network opportunity, the
inclusion of an owner's latest packet, a chance sample, a clock tick, or an expiry check. Only
clock ticks advance time.
-/

variable {Player : Type}
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- A builder instruction reserves an opportunity, never a player command. -/
inductive BuilderInstruction (graph : Vegas.EventGraph Player L) where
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

/-- A transition either retains the ready time of a live event or creates it no
earlier than the transition's entry clock. -/
def ReadyOrigin (before after : State graph) : Prop :=
  ∀ event entered, after.readySince event = some entered →
    event ∉ after.config.cut.completed →
      before.readySince event = some entered ∨ before.clock ≤ entered

omit [DecidableEq Player] in
theorem readyOrigin_of_readySinceEq {before after : State graph}
    (readySinceEq : after.readySince = before.readySince) :
    ReadyOrigin before after := by
  intro event entered activated unfinished
  exact Or.inl (by simpa only [readySinceEq] using activated)

omit [DecidableEq Player] in
theorem readyOrigin_refresh (before : State graph) (config : graph.Config) :
    ReadyOrigin before
      { before with
        config
        readySince := refreshReady config before.clock before.readySince } := by
  intro event entered activated unfinished
  change refreshReady config before.clock before.readySince event = some entered at activated
  unfold refreshReady at activated
  split at activated
  · rename_i ready
    cases actor : graph.actor? event with
    | none => simp [actor] at activated
    | some owner =>
        rw [actor] at activated
        cases prior : before.readySince event with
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
theorem readyOrigin_of_refreshEq {before after : State graph}
    (activated : after.readySince =
      refreshReady after.config before.clock before.readySince) :
    ReadyOrigin before after := by
  intro event entered value unfinished
  rw [activated] at value
  exact readyOrigin_refresh before after.config event entered value unfinished

omit [DecidableEq Player] in
theorem ReadyOrigin.trans {before middle after : State graph}
    (first : ReadyOrigin before middle)
    (second : ReadyOrigin middle after)
    (clock : before.clock ≤ middle.clock)
    (completed : middle.config.cut.completed ⊆ after.config.cut.completed) :
    ReadyOrigin before after := by
  intro event entered activated unfinished
  rcases second event entered activated unfinished with retained | created
  · have middleUnfinished : event ∉ middle.config.cut.completed := by
      intro done
      exact unfinished (completed done)
    exact first event entered retained middleUnfinished
  · exact Or.inr (clock.trans created)

end State

end

end Vegas.Ledger

namespace Vegas.Ledger.State

/-! ## Ready times through automatic completion -/

open EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Automatic completion retains live ready times or starts them at the
unchanged clock, throughout its finite completion path. -/
theorem drainFuel_readyOrigin (fuel : Nat) (state : State graph) :
    ReadyOrigin state (state.drainFuel fuel) := by
  induction fuel generalizing state with
  | zero => exact readyOrigin_of_readySinceEq rfl
  | succ fuel ih =>
      unfold drainFuel
      split
      · rename_i pending
        have eligible := Classical.choose_spec pending
        have first := readyOrigin_of_refreshEq
          (state.completeAutomatic_readySince _ eligible)
        have clock : state.clock ≤ (state.completeAutomatic _ eligible).clock := by
          change state.clock ≤ (state.completeFailure _ eligible.1).clock
          rw [(state.completeFailure_tables _ eligible.1).2.2]
        exact first.trans (ih _) clock
          ((state.completeAutomatic _ eligible).drainFuel_completed_subset fuel)
      · exact readyOrigin_of_readySinceEq rfl

/-- Draining automatic events preserves ready times without an
assumption on the initial state or the builder. -/
theorem drain_readyOrigin (state : State graph) :
    ReadyOrigin state state.drain :=
  drainFuel_readyOrigin _ state

end Vegas.Ledger.State
