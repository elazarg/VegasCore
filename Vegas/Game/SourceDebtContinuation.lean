module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceFailureReadout

@[expose] public section

/-! # Fixed exit utility for continuations carrying source debt

Debt follows the ordinary source decoder through every native transition.
At completed initialized histories, source publication provenance turns that
debt into the same public default recorded by the ledger.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {profile : BehavioralProfile setup.program}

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
