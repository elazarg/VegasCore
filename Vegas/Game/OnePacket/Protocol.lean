module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealService
public import Vegas.Pending.ReactiveOnePacketMenu

@[expose] public section

/-! # The one-packet game

The protocol of the one-packet game of a program from its initial law
(`Vegas.onePacketProtocol`), and its information model (`Vegas.onePacketInformation`, and
`Vegas.onePacketModel` for any initial law). A player is informed of what it natively observes
(`Vegas.onePacket_infoOf`). A response is a deterministic step (`Vegas.transition_respond`), and
a scheduler round leaves the recalls as they are (`Vegas.transition_environment`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section Definitions

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph)
  (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

/-- The information model of the one-packet game from an initial law. -/
abbrev onePacketModel :=
  (bounds.onePacketMenu timeouts leaks).information initial horizon scheduler

/-- The native protocol of the one-packet game from the default initial law. -/
abbrev onePacketProtocol :=
  (bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon scheduler

/-- The information model of the one-packet game from the default initial
law. -/
abbrev onePacketInformation :=
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

end Definitions

section Steps

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

variable {setup timeouts leaks bounds horizon scheduler}

/-- The one-packet information of a player is its native observation. -/
theorem onePacket_infoOf (player : Player) {state : (application setup timeouts
  leaks).ProtocolState}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state) :
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf player trace =
      (application setup timeouts leaks).observe player state :=
  (bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon scheduler player
    trace

omit [Fintype Player] in
/-- A response's transition is the point mass at the response. -/
theorem transition_respond (control : (application setup timeouts leaks).Control) {actor : Player}
    (acting : control.actor = some actor)
    (joint : Player → Option (application setup timeouts leaks).Action) :
    (application setup timeouts leaks).transition (initialDistribution setup) horizon scheduler
      (some
      control)
        joint =
      PMF.pure (some { control with
        actor := none
        execution := control.execution.respond (application setup timeouts leaks) actor
          ((joint actor).getD ⟨none⟩) }) := by
  rcases control with ⟨remaining, current, execution⟩
  cases acting
  rfl

omit [Fintype Player] in
/-- A scheduler round from an initialized state reaches an initialized state
with the same recalls. -/
theorem transition_environment (control : (application setup timeouts leaks).Control)
    (idle : control.actor = none) (joint : Player → Option (application setup timeouts
      leaks).Action)
    {after : (application setup timeouts leaks).ProtocolState}
    (reached : after ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup) horizon
      scheduler
      (some control) joint).support) :
    ∃ next : (application setup timeouts leaks).Control, after = some next ∧
      next.execution.logs = control.execution.logs := by
  rcases control with ⟨remaining, current, execution⟩
  cases idle
  cases remaining with
  | zero => exact ⟨_, (PMF.mem_support_pure_iff _ _).mp reached, rfl⟩
  | succ remaining =>
      obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
      exact ⟨_, rfl, (application setup timeouts leaks).environmentStep_recall execution next
        command
        supported⟩

end Steps

end Vegas
