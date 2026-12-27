module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AuthenticOpening
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.Replay.StaticData
public import Vegas.Source.Abstract.DebtObservation
public import Vegas.Source.Abstract.Departure

@[expose] public section

/-! # A decoded point is regular or somebody owes a failure

A step of the program from a regular point stays regular or leaves its player owing a failure, and
debts persist. So the decoded point of every ledger history is regular, or some player owes a
failure (`Vegas.decodedState_regular_or_owes`). The same holds for one player
(`Vegas.decodedState_regularFor_or_owes`). A player that owes nothing at the end of a transition
owed nothing before it (`Vegas.notOwes_of_transition`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction GameTheory.Protocol.InformationModel Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section History

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

variable (setup deadlines) in
/-- A point of the abstract game, or one at which some player owes a failed
reveal. -/
def RegularOrOwed (point : ProtocolState setup.program) : Prop :=
  ProtocolState.Regular setup.program point ∨
    ∃ who, ProtocolState.OwesFailure who setup.program point

theorem regularOrOwed_stepClosed : StepClosed setup (RegularOrOwed setup) := by
  intro state joint target holds reached
  rcases holds with regular | ⟨who, owed⟩
  · exact ProtocolState.regular_or_owesFailure_step setup.program state joint target regular
      reached
  · exact Or.inr ⟨who, ProtocolState.owesFailure_step who setup.program state joint target owed
      reached⟩

/-- **Regular or owed along every history.** For a well-formed setup, along
every history of a response menu of the supplied ledger from its initial law,
under any builder, the configuration decodes to a point of the abstract game
or one at which some player owes a failed reveal. -/
theorem decodedState_regular_or_owes (wellFormed : setup.WellFormed)
    (profile : BehavioralProfile setup.program)
    (menu : (application setup deadlines leaks).ResponseMenu) (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder) :
    ∀ {state} (_ : (menu.protocol (initialDistribution setup) horizon builder).Trace state)
      (control : (application setup deadlines leaks).Control), state = some control →
      DecodedState setup deadlines leaks profile (RegularOrOwed setup) (some control) := by
  intro state trace control current
  refine decodedState_history_of_stepClosed regularOrOwed_stepClosed ?_ menu
    horizon builder
    trace control current
  intro initial member
  exact Or.inl (ProtocolState.regular_entry setup.program _
    (setup.initialConfig_regular (wellFormed.initialValues _ member))
    (wellFormed.guardsSatisfiable initial member))

/-- Being regular for a player or owing a failed reveal is closed under every
source step. -/
theorem regularForOrOwes_stepClosed (who : Player) :
    StepClosed setup (fun point => ProtocolState.RegularFor who setup.program point ∨
      ProtocolState.OwesFailure who setup.program point) :=
  fun state joint target holds reached =>
    ProtocolState.regularForOrOwes_step who setup.program state joint target holds reached

/-- **Regular for a player or owing along every history.** For a well-formed
setup, along every history of a response menu of the supplied ledger, under any
builder, the configuration decodes to a point regular for the player or at
which the player owes a failed reveal. -/
theorem decodedState_regularFor_or_owes (wellFormed : setup.WellFormed) (who : Player)
    (profile : BehavioralProfile setup.program)
    (menu : (application setup deadlines leaks).ResponseMenu) (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder) :
    ∀ {state} (_ : (menu.protocol (initialDistribution setup) horizon builder).Trace state)
      (control : (application setup deadlines leaks).Control), state = some control →
      DecodedState setup deadlines leaks profile (fun point =>
        ProtocolState.RegularFor who setup.program point ∨
          ProtocolState.OwesFailure who setup.program point) (some control) := by
  intro state trace control current
  refine decodedState_history_of_stepClosed (regularForOrOwes_stepClosed
    who) ?_
    menu horizon builder trace control current
  intro initial member
  exact Or.inl (ProtocolState.regularFor_entry setup.program _
    ((setup.initialConfig_regular (wellFormed.initialValues _ member)).regularFor who))

end History

section Transition

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- Owing no source failure reaches back along a ledger transition, including
its complete automatic-completion path. -/
theorem notOwes_of_transition {who : Player} {before after : (application setup deadlines
  leaks).Control}
    (prior : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some before))
    (joint : Player → Option (application setup deadlines leaks).Action)
    (realized : some after ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup)
      horizon builder (some before) joint).support)
    (notOwed : ∀ point, decodedPoint setup after.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure who setup.program point) :
    ∀ point, decodedPoint setup before.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure who setup.program point := by
  intro point decoded owes
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (deadlines := deadlines)
    (failureProfile setup.program) (bounds.onePacketMenu deadlines leaks) horizon builder
    prior before rfl
  have holds : DecodedState setup deadlines leaks (failureProfile setup.program)
      (ProtocolState.OwesFailure who setup.program) (some before) := by
    refine ⟨rank, ⟨residual⟩, ?_⟩
    intro found read
    have foundEq : decodedPoint setup before.execution.application.config = some found :=
      (decodedPoint_eq residual).trans (residual.decode.symm.trans read)
    cases Option.some.inj (foundEq.symm.trans decoded)
    exact owes
  obtain ⟨_, ⟨next⟩, owed⟩ := decodedHolds_transition (owesFailure_stepClosed who)
    (initialDistribution setup) horizon builder (some before) (some after) joint holds realized
  exact notOwed _ (decodedPoint_eq next) (owed _ next.decode)

end Transition

end Vegas
