module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Compile.Readout.Complete
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Game.Replay.StepClosed
public import Vegas.Game.Replay.View

@[expose] public section

/-! # Owed failures in full terminal source readouts -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {profile : BehavioralProfile setup.program}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

/-- A property of decoded source prefixes holds at the source point read from a complete
ledger configuration. -/
theorem decoded_terminal_readout
    (control : (application setup deadlines leaks).Control)
    {property : ProtocolState setup.program → Prop}
    (holds : DecodedState setup deadlines leaks profile property (some control))
    (terminal : Config Player L setup.program.terminalCtx)
    (readout : sourceReadout setup deadlines leaks (some control) = some terminal) :
    ∃ point, control.execution.application.config.cut.IsPrefix (eventCount setup.program) ∧
      orderedPrefix? setup (eventCount setup.program)
        control.execution.application.config = some point ∧
      property point ∧ ProtocolState.readout setup.program point = some terminal := by
  obtain ⟨rank, ⟨residual⟩, valid⟩ := holds
  have complete : control.execution.application.config.cut.Terminal := by
    by_contra incomplete
    simp only [sourceReadout, ledgerReadout, Option.bind_some, incomplete,
      ite_false] at readout
    cases readout
  have atEnd : control.execution.application.config.cut.IsPrefix
      (eventCount setup.program) := by
    refine ⟨le_rfl, ?_⟩
    intro event
    rw [complete]
    exact iff_of_true (Finset.mem_univ event) event.isLt
  have full := residual.reads.checkpoint.ordered.unique atEnd
  subst rank
  rw [sourceReadout, ledgerReadout_eq_decode] at readout
  have read := orderedPrefix?_terminal_readout setup control.execution.application.config
  have decoded : orderedPrefix? setup (eventCount setup.program)
      control.execution.application.config = some
        (residual.point.lift (ProtocolState.entry residual.program residual.source)) :=
      residual.decode
  rw [decoded] at read
  exact ⟨_, atEnd, decoded, valid _ residual.decode, read.trans readout⟩

/-- At an initialized ledger history, an owed failure in a complete readout
publicly disqualifies its owner. The publication provenance is derived from the history. -/
theorem decoded_owesFailure_disqualified_of_readout
    {menu : (application setup deadlines leaks).ResponseMenu} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (owed : DecodedState setup deadlines leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (terminal : Config Player L setup.program.terminalCtx)
    (readout : sourceReadout setup deadlines leaks history.state = some terminal) :
    who ∈ terminal.disqualified := by
  cases current : history.state with
  | none => rw [current] at owed; exact owed.elim
  | some control =>
      rw [current] at owed readout
      obtain ⟨point, ordered, decoded, hasDebt, pointRead⟩ :=
        decoded_terminal_readout control owed terminal readout
      exact ProtocolState.disqualified_of_owesFailure_of_publicationsDisqualified who setup.program
        point (publicationsDisqualified_of_decode history control current ordered decoded)
        hasDebt pointRead

/-- A completed ledger continuation with source debt has the declared disqualification
utility, using the same set of disqualified players as the source readout. -/
theorem decoded_owesFailure_disqualificationBase_of_readout {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    {menu : (application setup deadlines leaks).ResponseMenu} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (owed : DecodedState setup deadlines leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (terminal : Config Player L setup.program.terminalCtx)
    (readout : sourceReadout setup deadlines leaks history.state = some terminal) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks history.state who =
      disqualifiedPayoff who := by
  have disqualified := decoded_owesFailure_disqualified_of_readout who history owed terminal readout
  cases current : history.state with
  | none => rw [current] at owed; exact owed.elim
  | some control =>
      rw [current] at readout
      apply disqualificationBase_of_disqualified
      change who ∈ control.execution.application.config.disqualifications.disqualified
      rw [← ledgerReadout_disqualifications setup setup.programOrderDependencies
        deadlines.duration
        leaks control
        terminal readout]
      exact disqualified

/-! ## Fixed disqualification utility for continuations carrying source debt

Debt follows the ordinary source decoder through every ledger transition.
At completed initialized histories, source publication provenance turns that
debt into the same record of disqualificationsed by the ledger.
-/

/-- Once a ledger history completes, latent source debt has the declared disqualification
utility. Publication provenance is obtained from the initialized history. -/
theorem decoded_owesFailure_disqualificationBase_of_complete {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    {menu : (application setup deadlines leaks).ResponseMenu} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (owed : DecodedState setup deadlines leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (control : (application setup deadlines leaks).Control) (current : history.state = some control)
    (complete : control.execution.application.config.cut.Terminal) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks history.state who =
      disqualifiedPayoff who := by
  obtain ⟨terminal, readout⟩ := ledgerReadout_exists_of_terminal setup
    setup.programOrderDependencies
    deadlines.duration leaks control complete
  exact decoded_owesFailure_disqualificationBase_of_readout parameter utility disqualifiedPayoff who
    history
    owed terminal (current ▸ readout)

end Vegas
