module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Compile.EventGraphReadoutComplete
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Game.Replay.StepClosed
public import Vegas.Game.Replay.View

@[expose] public section

/-! # Owed failures in full terminal source readouts -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {profile : BehavioralProfile setup.program}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- A property of decoded source prefixes holds at the source point read from a complete
native configuration. -/
theorem decoded_terminal_readout
    (control : (application setup timeouts leaks).Control)
    {property : ProtocolState setup.program → Prop}
    (holds : DecodedState setup timeouts leaks profile property (some control))
    (terminal : Config Player L setup.program.terminalCtx)
    (readout : sourceReadout setup timeouts leaks (some control) = some terminal) :
    ∃ point, control.execution.application.config.cut.IsPrefix (eventCount setup.program) ∧
      sourceServicePrefix? setup (eventCount setup.program)
        control.execution.application.config = some point ∧
      property point ∧ ProtocolState.readout setup.program point = some terminal := by
  obtain ⟨rank, ⟨residual⟩, valid⟩ := holds
  have complete : control.execution.application.config.cut.Terminal := by
    by_contra incomplete
    simp only [sourceReadout, serviceSourceReadout, Option.bind_some, incomplete,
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
  rw [sourceReadout, serviceSourceReadout_eq_decode] at readout
  have read := sourceServicePrefix?_terminal_readout setup control.execution.application.config
  have decoded : sourceServicePrefix? setup (eventCount setup.program)
      control.execution.application.config = some
        (residual.point.lift (ProtocolState.entry residual.program residual.source)) :=
      residual.decode
  rw [decoded] at read
  exact ⟨_, atEnd, decoded, valid _ residual.decode, read.trans readout⟩

/-- At an initialized native history, an owed failure in a complete readout
publicly defaults its owner. The publication provenance is derived from the history. -/
theorem decoded_owesFailure_defaulted_of_readout
    {menu : (application setup timeouts leaks).ResponseMenu} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon scheduler).History)
    (owed : DecodedState setup timeouts leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (terminal : Config Player L setup.program.terminalCtx)
    (readout : sourceReadout setup timeouts leaks history.state = some terminal) :
    who ∈ terminal.defaulted := by
  cases current : history.state with
  | none => rw [current] at owed; exact owed.elim
  | some control =>
      rw [current] at owed readout
      obtain ⟨point, ordered, decoded, hasDebt, pointRead⟩ :=
        decoded_terminal_readout control owed terminal readout
      exact ProtocolState.defaulted_of_owesFailure_of_publicationsDefaulted who setup.program
        point (publicationsDefaulted_of_decode history control current ordered decoded)
        hasDebt pointRead

/-- A completed native continuation with source debt has the declared exit
utility, using the same public default set as the source readout. -/
theorem decoded_owesFailure_exclusionBase_of_readout {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ)
    {menu : (application setup timeouts leaks).ResponseMenu} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon scheduler).History)
    (owed : DecodedState setup timeouts leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (terminal : Config Player L setup.program.terminalCtx)
    (readout : sourceReadout setup timeouts leaks history.state = some terminal) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks history.state who =
      excludedPayoff who := by
  have defaulted := decoded_owesFailure_defaulted_of_readout who history owed terminal readout
  cases current : history.state with
  | none => rw [current] at owed; exact owed.elim
  | some control =>
      rw [current] at readout
      apply exclusionBase_of_defaulted
      change who ∈ control.execution.application.config.defaults.defaulted
      rw [← serviceSourceReadout_defaults setup setup.informationDependencies timeouts.duration
        leaks control
        terminal readout]
      exact defaulted

/-! ## Fixed exit utility for continuations carrying source debt

Debt follows the ordinary source decoder through every native transition.
At completed initialized histories, source publication provenance turns that
debt into the same public default recorded by the ledger.
-/

/-- Once a native history completes, latent source debt has the declared exit
utility. Publication provenance is obtained from the initialized history. -/
theorem decoded_owesFailure_exclusionBase_of_complete {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ)
    {menu : (application setup timeouts leaks).ResponseMenu} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon scheduler).History)
    (owed : DecodedState setup timeouts leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (control : (application setup timeouts leaks).Control) (current : history.state = some control)
    (complete : control.execution.application.config.cut.Terminal) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks history.state who =
      excludedPayoff who := by
  obtain ⟨terminal, readout⟩ := serviceSourceReadout_exists_of_terminal setup
    setup.informationDependencies
    timeouts.duration leaks control complete
  exact decoded_owesFailure_exclusionBase_of_readout parameter utility excludedPayoff who history
    owed terminal (current ▸ readout)

end Vegas
