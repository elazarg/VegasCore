module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.ReadyOrigin
public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.Ledger.Builder.Progress

@[expose] public section

/-! # When an event becomes ready

Inclusions and commands of the builder refresh the ready times and then
complete automatic events at the same clock. A live timestamp is retained or
created no earlier than the operation's entry clock. The statement covers raw
states as well as initialized executions.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- Every application operation retains the ready time of a live event or creates
it no earlier than the operation's entry clock. -/
theorem reactiveReadyOrigin (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).StepRelation State.ReadyOrigin where
  refl _ := State.readyOrigin_of_readySinceEq rfl
  submit state who material := State.readyOrigin_of_readySinceEq
    (congrArg PublicView.readySince
      (reactiveApplication_submit_publicView deadlines leaks state who material))
  handle state message next accepted := by
    obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_packet accepted
    rw [← nextEq]
    have first := State.readyOrigin_of_refreshEq
      (handle_clock_readySince deadlines state onLedger ⟨message.id, message.payload.packet⟩
      handled).2
    exact first.trans onLedger.drain_readyOrigin
      (le_of_eq (handle_clock_readySince deadlines state onLedger
        ⟨message.id, message.payload.packet⟩ handled).1.symm)
      (onLedger.drainFuel_completed_subset _)
  environment state command next reached := by
    change next ∈ ((environmentStep deadlines state command).map State.drain).support at reached
    obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ reached
    have first : State.ReadyOrigin state onLedger := by
      cases command with
      | advanceClock =>
          cases (PMF.mem_support_pure_iff _ _).mp moved
          exact State.readyOrigin_of_readySinceEq rfl
      | executeSample event =>
          rcases ((environmentStep_executeSample_config_readySince deadlines) state onLedger event
            moved).2 with stutter | ⟨_, _, _, activated⟩
          · exact State.readyOrigin_of_readySinceEq stutter.2
          · exact State.readyOrigin_of_refreshEq activated
      | expire event =>
          rcases ((environmentStep_expire_config_readySince deadlines) state onLedger event
            moved).2 with stutter | ⟨_, _, _, activated⟩
          · exact State.readyOrigin_of_readySinceEq stutter.2
          · exact State.readyOrigin_of_refreshEq activated
    exact first.trans onLedger.drain_readyOrigin
      (by rw [environmentStep_clock deadlines state onLedger command moved]; omega)
      (onLedger.drainFuel_completed_subset _)

/-- A ledger response retains ready times, including private candidate
registration and submission. -/
theorem reactive_respond_readyOrigin (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (action : (reactiveApplication deadlines leaks).Action) :
    State.ReadyOrigin execution.application
      (execution.respond (reactiveApplication deadlines leaks) who action).application :=
  (reactiveReadyOrigin deadlines leaks).respond execution who action

/-- Every builder command retains ready times through its finite
automatic completion path. -/
theorem reactive_environmentStep_readyOrigin (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) : State.ReadyOrigin execution.application next.application :=
  (reactiveReadyOrigin deadlines leaks).environmentStep execution next command reached

end Vegas.Ledger
