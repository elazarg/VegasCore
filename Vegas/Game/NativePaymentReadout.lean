module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.ExclusionPayoff
public import Vegas.Game.ProgramPayoffs
public import GameTheoryExtensions.Analysis.QuasilinearSettlement

@[expose] public section

/-! # Valuation and actual receipts under native public default

Valuation and cash use the same authoritative public default and full source
readout. Their sum is the total utility, so a joint utility law determines the
joint realized cash law without changing any retained source data.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Enforcement GameTheory.Math.Probability
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {Parameter : Type} (parameter : State L setup.context → Parameter)

/-- On native support without public defaults, valuation factors through the
full typed source readout, even when the readout is absent. -/
theorem exclusionBase_valuation_factors
    (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
    (exitValuation : Player → ℝ)
    (law : PMF (application setup timeouts leaks).ProtocolState)
    (clear : ∀ control, some control ∈ law.support →
      control.execution.application.config.defaulted = ∅) :
    ∀ state ∈ law.support,
      exclusionBase setup timeouts parameter valuation exitValuation leaks state =
        fun who => (sourceReadout setup timeouts leaks state).elim 0
          (fun terminal => valuation (setup.parameterOutcome parameter terminal) who) := by
  intro state supported
  funext who
  cases state with
  | none => rfl
  | some control =>
      have active : who ∉ control.execution.application.config.defaulted := by
        rw [clear control supported]
        exact Finset.notMem_empty _
      rw [exclusionBase_of_not_defaulted setup timeouts parameter valuation exitValuation leaks
        control who active]
      cases read : sourceReadout setup timeouts leaks (some control) with
      | none => rfl
      | some terminal =>
          apply exclusionTerminalUtility_of_not_defaulted
          change who ∉ terminal.defaults.defaulted
          rw [serviceSourceReadout_defaults setup setup.informationDependencies timeouts.duration
            leaks control
            terminal read]
          exact active

end Vegas
