module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AuthenticOpening
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.Replay.StaticData
public import Vegas.Source.DebtObservation
public import Vegas.Source.IntendedDeparture

@[expose] public section

/-! # A decoded point is intended or somebody owes a failure

A step of the program from an intended point is intended or leaves its player owing a failure, and
debts persist. So the decoded point of every native history is intended, or some player owes a
failure (`Vegas.decodedState_intended_or_owes`). The same holds for one player
(`Vegas.decodedState_intendedFor_or_owes`). A player that owes nothing at the end of a transition
owed nothing before it (`Vegas.notOwes_of_transition`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction GameTheory.Protocol.InformationModel EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section History

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable (setup timeouts) in
/-- A point of the intended game, or one at which some player owes a failed
reveal. -/
def IntendedOrOwed (point : ProtocolState setup.program) : Prop :=
  ProtocolState.Intended setup.program point ∨
    ∃ who, ProtocolState.OwesFailure who setup.program point

theorem intendedOrOwed_stepClosed : StepClosed setup (IntendedOrOwed setup) := by
  intro state joint target holds reached
  rcases holds with intended | ⟨who, owed⟩
  · exact ProtocolState.intended_or_owesFailure_step setup.program state joint target intended
      reached
  · exact Or.inr ⟨who, ProtocolState.owesFailure_step who setup.program state joint target owed
      reached⟩

/-- **Intended or owed along every history.** For a well-formed setup, along
every history of a response menu of the supplied runtime from its initial law,
under any scheduler, the configuration decodes to a point of the intended game
or one at which some player owes a failed reveal. -/
theorem decodedState_intended_or_owes (wellFormed : setup.WellFormed)
    (profile : BehavioralProfile setup.program)
    (menu : (application setup timeouts leaks).ResponseMenu) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) :
    ∀ {state} (_ : (menu.protocol (initialDistribution setup) horizon scheduler).Trace state)
      (control : (application setup timeouts leaks).Control), state = some control →
      DecodedState setup timeouts leaks profile (IntendedOrOwed setup) (some control) := by
  intro state trace control current
  refine decodedState_history_of_stepClosed intendedOrOwed_stepClosed ?_ menu
    horizon scheduler
    trace control current
  intro initial member
  exact Or.inl (ProtocolState.intended_entry setup.program _
    (setup.initialConfig_intended wellFormed member)
    (wellFormed.guardsSatisfiable initial member))

/-- Being intended for a player or owing a failed reveal is closed under every
source step. -/
theorem intendedForOrOwes_stepClosed (who : Player) :
    StepClosed setup (fun point => ProtocolState.IntendedFor who setup.program point ∨
      ProtocolState.OwesFailure who setup.program point) :=
  fun state joint target holds reached =>
    ProtocolState.intendedForOrOwes_step who setup.program state joint target holds reached

/-- **Intended for a player or owing along every history.** For a well-formed
setup, along every history of a response menu of the supplied runtime, under any
scheduler, the configuration decodes to a point intended for the player or at
which the player owes a failed reveal. -/
theorem decodedState_intendedFor_or_owes (wellFormed : setup.WellFormed) (who : Player)
    (profile : BehavioralProfile setup.program)
    (menu : (application setup timeouts leaks).ResponseMenu) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) :
    ∀ {state} (_ : (menu.protocol (initialDistribution setup) horizon scheduler).Trace state)
      (control : (application setup timeouts leaks).Control), state = some control →
      DecodedState setup timeouts leaks profile (fun point =>
        ProtocolState.IntendedFor who setup.program point ∨
          ProtocolState.OwesFailure who setup.program point) (some control) := by
  intro state trace control current
  refine decodedState_history_of_stepClosed (intendedForOrOwes_stepClosed
    who) ?_
    menu horizon scheduler trace control current
  intro initial member
  exact Or.inl (ProtocolState.intendedFor_entry setup.program _
    ((setup.initialConfig_intended wellFormed member).intendedFor who))

end History

section Transition

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- Owing no source failure reaches back along a native transition, including
its complete automatic-completion path. -/
theorem notOwes_of_transition {who : Player} {before after : (application setup timeouts
  leaks).Control}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some before))
    (joint : Player → Option (application setup timeouts leaks).Action)
    (realized : some after ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup)
      horizon scheduler (some before) joint).support)
    (notOwed : ∀ point, decodedPoint setup after.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure who setup.program point) :
    ∀ point, decodedPoint setup before.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure who setup.program point := by
  intro point decoded owes
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts)
    (failureProfile setup.program) (bounds.onePacketMenu timeouts leaks) horizon scheduler
    prior before rfl
  have holds : DecodedState setup timeouts leaks (failureProfile setup.program)
      (ProtocolState.OwesFailure who setup.program) (some before) := by
    refine ⟨rank, ⟨residual⟩, ?_⟩
    intro found read
    have foundEq : decodedPoint setup before.execution.application.config = some found :=
      (decodedPoint_eq residual).trans (residual.decode.symm.trans read)
    cases Option.some.inj (foundEq.symm.trans decoded)
    exact owes
  obtain ⟨_, ⟨next⟩, owed⟩ := decodedHolds_transition (owesFailure_stepClosed who)
    (initialDistribution setup) horizon scheduler (some before) (some after) joint holds realized
  exact notOwed _ (decodedPoint_eq next) (owed _ next.decode)

end Transition

end Vegas
