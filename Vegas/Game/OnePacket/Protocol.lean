module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Audit.OnePacketMenu

@[expose] public section

/-! # The one-packet game

The protocol of the one-packet game of a program from its initial law
(`Vegas.onePacketProtocol`), and its information model (`Vegas.onePacketInformation`, and
`Vegas.onePacketModel` for any initial law). A player is informed of what it observes
(`Vegas.onePacket_infoOf`). A response is a deterministic step (`Vegas.transition_respond`), and
a builder round leaves the recalls as they are (`Vegas.transition_environment`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger Filter

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

section Definitions

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph)
  (initial : PMF (application setup deadlines leaks).State) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)

/-- The information model of the one-packet game from an initial law. -/
abbrev onePacketModel :=
  (bounds.onePacketMenu deadlines leaks).information initial horizon builder

/-- The ledger protocol of the one-packet game from the initial law of the program. -/
abbrev onePacketProtocol :=
  (bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon builder

/-- The information model of the one-packet game from the initial
law. -/
abbrev onePacketInformation :=
  onePacketModel setup deadlines leaks bounds (initialDistribution setup) horizon builder

end Definitions

section Steps

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)

variable {setup deadlines leaks bounds horizon builder}

/-- The one-packet information of a player is its ledger observation. -/
theorem onePacket_infoOf (player : Player) {state : (application setup deadlines
  leaks).ProtocolState}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace state) :
    (onePacketInformation setup deadlines leaks bounds horizon builder).infoOf player trace =
      (application setup deadlines leaks).observe player state :=
  (bounds.onePacketMenu deadlines leaks).info (initialDistribution setup) horizon builder player
    trace

omit [Fintype Player] in
/-- A response's transition is the point mass at the response. -/
theorem transition_respond (control : (application setup deadlines leaks).Control) {actor : Player}
    (acting : control.actor = some actor)
    (joint : Player → Option (application setup deadlines leaks).Action) :
    (application setup deadlines leaks).transition (initialDistribution setup) horizon builder
      (some
      control)
        joint =
      PMF.pure (some { control with
        actor := none
        execution := control.execution.respond (application setup deadlines leaks) actor
          ((joint actor).getD ⟨none⟩) }) := by
  rcases control with ⟨remaining, current, execution⟩
  cases acting
  rfl

omit [Fintype Player] in
/-- A builder round from an initialized state reaches an initialized state
with the same recalls. -/
theorem transition_environment (control : (application setup deadlines leaks).Control)
    (idle : control.actor = none) (joint : Player → Option (application setup deadlines
      leaks).Action)
    {after : (application setup deadlines leaks).ProtocolState}
    (reached : after ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup) horizon
      builder
      (some control) joint).support) :
    ∃ next : (application setup deadlines leaks).Control, after = some next ∧
      next.execution.logs = control.execution.logs := by
  rcases control with ⟨remaining, current, execution⟩
  cases idle
  cases remaining with
  | zero => exact ⟨_, (PMF.mem_support_pure_iff _ _).mp reached, rfl⟩
  | succ remaining =>
      obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
      exact ⟨_, rfl, (application setup deadlines leaks).environmentStep_recall execution next
        command
        supported⟩

end Steps

end Vegas
