module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceFacts
public import Vegas.Pending.CallSettlement
public import Vegas.Pending.ExclusionNativeFailure
public import Vegas.Pending.ReactiveOnePacketMenu

@[expose] public section

/-! # A packet sent in time is settled in time

If the scheduler includes a pending packet within a bound, at every clear history of the one-packet
game, then every packet that is acceptable when it is sent has completed its event by then
(`Vegas.settlesFreshCalls_counted_clear_history`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol Interaction EventGraphRuntime
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph)

local notation "N" => application setup timeouts leaks
local notation "nativeMenu" => MessageBounds.onePacketMenu timeouts leaks bounds

/-- Every fresh call settles at every actual clear native counted history under
pointwise counted inclusion. Service is instantiated only at genuine counted prefixes. -/
theorem settlesFreshCalls_counted_clear_history
    (horizon : Nat) (scheduler : (N).Scheduler) (bound : setup.informationGraph.EventId → Nat)
    (inclusion : ∀ control : (N).Control,
      ((nativeMenu).protocol (initialDistribution setup) horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      ProtectedInclusionAt timeouts leaks control.execution bound)
    (owner : Player) (event : setup.informationGraph.EventId)
    (owned : setup.informationGraph.actor? event = some owner) :
    ∀ {state}
      (_trace : ((nativeMenu).protocol (initialDistribution setup) horizon scheduler).Trace state),
      (∀ current, state = some current → current.execution.application.config.defaulted = ∅) →
      ReactiveApplication.serviceInvariant
        (SettlesFreshCalls timeouts leaks owner event bound) state
  | _, .start, _ => trivial
  | _, .extend (source := before) prior joint _ reached, clear => by
      have rawPrior := (nativeMenu).toRawTrace (initialDistribution setup) horizon
        scheduler prior
      have beforeClear := native_clear_before_transition timeouts leaks
        (initialDistribution setup) horizon
        scheduler joint reached clear
      have valid := settlesFreshCalls_counted_clear_history horizon scheduler
        bound inclusion
        owner event
        owned prior beforeClear
      cases before with
      | none =>
          obtain ⟨draw, _, rfl⟩ := PMF.support_map .. ▸ reached
          intro earlier entry later message split
          simp [ReactiveApplication.Execution.initial] at split
      | some control =>
          rcases control with ⟨remaining, actor, execution⟩
          cases actor with
          | some who =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              exact EventGraphRuntime.settlesFreshCalls_respond _ leaks owner event bound execution
                (legalFacts setup leaks horizon _ _ rawPrior) who _ valid
          | none =>
              cases remaining with
              | zero => cases (PMF.mem_support_pure_iff _ _).mp reached; exact valid
              | succ remaining =>
                  obtain ⟨command, _, moved⟩ :=
                    Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
                  obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
                  have atPrefix := inclusion ⟨remaining + 1, none, execution⟩ prior
                    (beforeClear _ rfl)
                  rw [initialDistribution, serviceInitialDistribution_eq_inputs setup] at rawPrior
                  exact EventGraphRuntime.SettlesFreshCalls.environment timeouts leaks owner event
                    (setup.informationGraph.sequentialize_solitary event).ownerSolitary owned
                    remaining
                    execution atPrefix rawPrior valid command next supported

end Vegas
