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
theorem reactiveReadyOrigin (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)) :
    (reactiveApplication timeouts leaks).StepRelation State.ReadyOrigin where
  refl _ := State.readyOrigin_of_readySinceEq rfl
  submit state who material := State.readyOrigin_of_readySinceEq
    (congrArg PublicView.readySince
      (reactiveApplication_submit_publicView timeouts leaks state who material))
  handle state message next accepted := by
    obtain ⟨onLedger, handled, nextEq⟩ := reactiveHandle_call accepted
    rw [← nextEq]
    have first := State.readyOrigin_of_refreshEq
      (handle_clock_readySince timeouts state onLedger ⟨message.id, message.payload.call⟩ handled).2
    exact first.trans onLedger.drain_readyOrigin
      (le_of_eq (handle_clock_readySince timeouts state onLedger
        ⟨message.id, message.payload.call⟩ handled).1.symm)
      (onLedger.drainFuel_completed_subset _)
  environment state command next reached := by
    change next ∈ ((environmentStep timeouts state command).map State.drain).support at reached
    obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ reached
    have first : State.ReadyOrigin state onLedger := by
      cases command with
      | advanceClock =>
          cases (PMF.mem_support_pure_iff _ _).mp moved
          exact State.readyOrigin_of_readySinceEq rfl
      | executeSample event =>
          rcases ((environmentStep_executeSample_config_readySince timeouts) state onLedger event
            moved).2 with stutter | ⟨_, _, _, activated⟩
          · exact State.readyOrigin_of_readySinceEq stutter.2
          · exact State.readyOrigin_of_refreshEq activated
      | expire event =>
          rcases ((environmentStep_expire_config_readySince timeouts) state onLedger event
            moved).2 with stutter | ⟨_, _, _, activated⟩
          · exact State.readyOrigin_of_readySinceEq stutter.2
          · exact State.readyOrigin_of_refreshEq activated
    exact first.trans onLedger.drain_readyOrigin
      (by rw [environmentStep_clock timeouts state onLedger command moved]; omega)
      (onLedger.drainFuel_completed_subset _)

/-- A ledger response retains ready times, including private candidate
registration and submission. -/
theorem reactive_respond_readyOrigin (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (execution : (reactiveApplication timeouts leaks).Execution) (who : Player)
    (action : (reactiveApplication timeouts leaks).Action) :
    State.ReadyOrigin execution.application
      (execution.respond (reactiveApplication timeouts leaks) who action).application :=
  (reactiveReadyOrigin timeouts leaks).respond execution who action

/-- Every builder command retains ready times through its finite
automatic completion path. -/
theorem reactive_environmentStep_readyOrigin (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (execution next : (reactiveApplication timeouts leaks).Execution)
    (command : (reactiveApplication timeouts leaks).Command)
    (reached : next ∈ (execution.environmentStep (reactiveApplication timeouts leaks)
      command).support) : State.ReadyOrigin execution.application next.application :=
  (reactiveReadyOrigin timeouts leaks).environmentStep execution next command reached

end Vegas.Ledger
