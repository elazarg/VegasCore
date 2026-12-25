module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedAuthenticOpening
public import Vegas.Game.OnePacket.Protocol
public import Vegas.Game.SourceDebtObservation
public import Vegas.Source.DebtObservation
public import Vegas.Source.IntendedDeparture

@[expose] public section

/-! # A decoded point is intended or somebody owes a failure

A step of the program from an intended point is intended or leaves its player owing a failure, and
debts persist. So the decoded point of every native history is intended, or some player owes a
failure (`Vegas.decodedState_intended_or_owes`). The same holds for one player
(`Vegas.decodedState_intendedFor_or_owes`). A player that owes nothing at the end of a transition
owed nothing before it (`Vegas.notOwes_of_transition`).

If a decision shows an intended view, then its player owes nothing and nobody has failed publicly,
at any of its histories (`Vegas.decoded_invariants_of_projected_intended_site`).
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

section Site

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler

omit [Fintype Player] in
private theorem input_some_of_projected_intended_site
    {who : Player} (source : setup.intendedModel.InformationSite who)
    (info : (application setup timeouts leaks).Info)
    (projected : source.1 = projectView setup timeouts leaks who info) :
    ∃ past view, info = some (past, view) := by
  cases input : info with
  | none =>
    have sourceNone : source.1 = none := by
      simpa only [input, projectView] using projected
    obtain ⟨_, _, action, offered⟩ := source.2
    change some action ∈ setup.intendedMenu who source.1 at offered
    rw [sourceNone] at offered
    cases (show some action = none from offered)
  | some data => exact ⟨data.1, data.2, rfl⟩

/-- Any decoded point in a native fiber projected to an actual intended source
site has no own source debt and no public exclusion. -/
theorem decoded_invariants_of_projected_intended_site
    (wellFormed : setup.WellFormed)
    {who : Player} (source : setup.intendedModel.InformationSite who)
    (site : (N).InformationSite who)
    (projected : source.1 = projectView setup timeouts leaks who site.1)
    (history : (N).InformationHistory who site.1)
    (point : ProtocolState setup.program)
    (decoded : nativeDecodedState setup timeouts leaks history.1.state = some point) :
    (¬ ProtocolState.OwesFailure who setup.program point) ∧
      ∀ other, ¬ ProtocolState.Excluded other setup.program point := by
  obtain ⟨sourceHistory, _, _⟩ := source.2
  have sourceActive := InformationSite.active setup.intendedModel source sourceHistory
  cases sourceState : sourceHistory.1.state with
  | none =>
    rw [sourceState] at sourceActive
    change False at sourceActive
    exact sourceActive.elim
  | some sourcePoint =>
    have intended :=
      setup.intended_of_history wellFormed sourceHistory.1.trace sourcePoint sourceState
    have sourceStatic : ProtocolState.StaticAt setup.program []
        (Revelations.initial setup.context) sourcePoint := by
      have static := setup.staticState_trace sourceHistory.1.trace
      rw [sourceState] at static
      exact static
    obtain ⟨past, view, input⟩ := input_some_of_projected_intended_site source site.1 projected
    obtain ⟨control, state, observed⟩ := control_of_infoOf (timeouts := timeouts) history.1
      (history.2.trans input)
    rw [state] at decoded
    obtain ⟨rank, ordered, read⟩ := decodedPoint_isPrefix decoded
    have nativeProjection := projectView_observe setup timeouts leaks who control.execution rank
      ordered point read past
    rw [observed] at nativeProjection
    have sourceInfo : source.1 = setup.protocolObserve who (some sourcePoint) := by
      rw [← sourceHistory.2, setup.intended_info, sourceState]
    have projectedHere : source.1 =
        projectView setup timeouts leaks who (some (past, view)) := by
      simpa only [input] using projected
    have sameSome := nativeProjection.symm.trans (projectedHere.symm.trans sourceInfo)
    have same : ProtocolState.observe who setup.program point =
        ProtocolState.observe who setup.program sourcePoint := Option.some.inj sameSome
    constructor
    · exact fun owes => ProtocolState.Intended.not_owesFailure who setup.program sourcePoint
        intended ((ProtocolState.owesFailure_iff_of_observe_eq who setup.program []
          (Revelations.initial setup.context) point sourcePoint (decodedPoint_staticAt decoded)
            sourceStatic same).mp owes)
    · intro other excluded
      exact ProtocolState.not_excluded_of_intended other setup.program sourcePoint intended
        ((ProtocolState.excluded_iff_of_observe_eq other who setup.program point
          sourcePoint same).mp excluded)

end Site

end Vegas
