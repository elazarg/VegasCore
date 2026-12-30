module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Compile.Decoding.Complete
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Game.Replay.StepClosed
public import Vegas.Game.Replay.View

@[expose] public section

/-! # Owed failures in terminal configurations -/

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
theorem decoded_terminalConfig
    (control : (application setup deadlines leaks).Control)
    {property : ProtocolState setup.program → Prop}
    (holds : DecodedState setup deadlines leaks profile property (some control))
    (terminal : Config Player L setup.program.terminalCtx)
    (observed : sourceConfig? setup deadlines leaks (some control) = some terminal) :
    ∃ point, control.execution.application.config.cut.IsPrefix (eventCount setup.program) ∧
      orderedPrefix? setup (eventCount setup.program)
        control.execution.application.config = some point ∧
      property point ∧ ProtocolState.terminalConfig? setup.program point = some terminal := by
  obtain ⟨rank, ⟨residual⟩, valid⟩ := holds
  have complete : control.execution.application.config.cut.Terminal := by
    by_contra incomplete
    simp only [sourceConfig?, ledgerSourceConfig?, Option.bind_some, incomplete,
      ite_false] at observed
    cases observed
  have atEnd : control.execution.application.config.cut.IsPrefix
      (eventCount setup.program) := by
    refine ⟨le_rfl, ?_⟩
    intro event
    rw [complete]
    exact iff_of_true (Finset.mem_univ event) event.isLt
  have full := residual.reads.checkpoint.ordered.unique atEnd
  subst rank
  rw [sourceConfig?, ledgerSourceConfig?_eq_decode] at observed
  have read := orderedPrefix?_terminalConfig setup control.execution.application.config
  have decoded : orderedPrefix? setup (eventCount setup.program)
      control.execution.application.config = some
        (residual.point.lift (ProtocolState.entry residual.program residual.source)) :=
      residual.decode
  rw [decoded] at read
  exact ⟨_, atEnd, decoded, valid _ residual.decode, read.trans observed⟩

/-- At an initialized ledger history, an owed failure in a complete terminal configuration
publicly disqualifies its owner. The publication provenance is derived from the history. -/
theorem decoded_owesFailure_disqualified_of_terminalConfig
    {menu : (application setup deadlines leaks).ResponseMenu} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (owed : DecodedState setup deadlines leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (terminal : Config Player L setup.program.terminalCtx)
    (read : sourceConfig? setup deadlines leaks history.state = some terminal) :
    who ∈ terminal.disqualified := by
  cases current : history.state with
  | none => rw [current] at owed; exact owed.elim
  | some control =>
      rw [current] at owed read
      obtain ⟨point, ordered, decoded, hasDebt, pointRead⟩ :=
        decoded_terminalConfig control owed terminal read
      exact ProtocolState.disqualified_of_owesFailure_of_publicationsDisqualified who setup.program
        point (publicationsDisqualified_of_decode history control current ordered decoded)
        hasDebt pointRead

/-- A completed ledger continuation with source debt has the declared disqualification
utility, using the same set of disqualified players as the terminal configuration. -/
theorem decoded_owesFailure_disqualificationBase_of_terminalConfig {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    {menu : (application setup deadlines leaks).ResponseMenu} {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    (who : Player) (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (owed : DecodedState setup deadlines leaks profile (ProtocolState.OwesFailure
      who setup.program) history.state)
    (terminal : Config Player L setup.program.terminalCtx)
    (read : sourceConfig? setup deadlines leaks history.state = some terminal) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks history.state who =
      disqualifiedPayoff who := by
  have disqualified := decoded_owesFailure_disqualified_of_terminalConfig who history owed terminal
      read
  cases current : history.state with
  | none => rw [current] at owed; exact owed.elim
  | some control =>
      rw [current] at read
      apply disqualificationBase_of_disqualified
      change who ∈ control.execution.application.config.disqualifications.disqualified
      rw [← ledgerSourceConfig?_disqualifications setup setup.programOrderDependencies
        deadlines.duration
        leaks control
        terminal read]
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
  obtain ⟨terminal, read⟩ := ledgerSourceConfig?_exists_of_terminal setup
    setup.programOrderDependencies
    deadlines.duration leaks control complete
  exact decoded_owesFailure_disqualificationBase_of_terminalConfig parameter utility
      disqualifiedPayoff who
    history
    owed terminal (current ▸ read)

end Vegas
