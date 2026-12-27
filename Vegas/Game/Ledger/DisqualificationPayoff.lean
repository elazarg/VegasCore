module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.ExitPayoff
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Ledger.Audit.OnePacketMenu

@[expose] public section

/-! # The disqualification payoff on the supplied runtime

The payoff of a program in which a failed player gets a fixed amount
(`Vegas.disqualificationReadoutUtility`) is read here on native protocol states of the supplied
runtime (`Vegas.disqualificationBase`). Disqualification fixes the native payoff even when the
service horizon ends without a terminal readout. Both sides share the typed readout of the program
(`Vegas.SourceProgram.Setup.protocolReadout`, `Vegas.sourceReadout`).

Bounds on an actual readout bound the native payoff
(`Vegas.disqualificationBase_mem_Icc`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Payoff

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph) {Parameter : Type}
  (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

variable (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- Disqualification fixes the native exit payoff immediately. Active players
receive their terminal readout utility, or zero while no readout is available. -/
def disqualificationBase : (application setup timeouts leaks).ProtocolState → Player → ℝ
  | none, _ => 0
  | some control, who =>
      if who ∈ control.execution.application.config.disqualified then disqualifiedPayoff who
      else disqualificationReadoutUtility setup parameter utility disqualifiedPayoff
        (sourceReadout setup timeouts leaks (some control)) who

/-- Disqualification fixes exit utility without a source-completion premise. -/
theorem disqualificationBase_of_disqualified
    (control : (application setup timeouts leaks).Control)
    (who : Player) (disqualified : who ∈ control.execution.application.config.disqualified) :
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks (some control)
      who =
      disqualifiedPayoff who := by
  simp only [disqualificationBase, disqualified, ite_true]

/-- Active players use the utility of the actual terminal source readout. -/
theorem disqualificationBase_of_not_disqualified
    (control : (application setup timeouts leaks).Control)
    (who : Player) (active : who ∉ control.execution.application.config.disqualified) :
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks (some control)
      who =
      disqualificationReadoutUtility setup parameter utility disqualifiedPayoff
        (sourceReadout setup timeouts leaks (some control)) who := by
  simp only [disqualificationBase, active, ite_false]

/-- A successful full readout makes native and source exit utility agree. -/
theorem disqualificationBase_eq_readout_of_readout
    (state : (application setup timeouts leaks).ProtocolState)
    (terminal : Config Player L setup.program.terminalCtx)
    (read : sourceReadout setup timeouts leaks state = some terminal) (who : Player) :
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks state who =
      disqualificationReadoutUtility setup parameter utility disqualifiedPayoff
        (sourceReadout setup timeouts leaks state) who := by
  cases state with
  | none => cases read
  | some control =>
      by_cases disqualified : who ∈ control.execution.application.config.disqualified
      · rw [disqualificationBase_of_disqualified setup timeouts parameter utility disqualifiedPayoff
          leaks
          control who disqualified, read]
        symm
        apply disqualificationTerminalUtility_of_disqualified
        change who ∈ terminal.disqualifications.disqualified
        rw [serviceSourceReadout_disqualifications setup setup.informationDependencies
          timeouts.duration
          leaks control
          terminal read]
        exact disqualified
      · exact disqualificationBase_of_not_disqualified setup timeouts parameter utility
          disqualifiedPayoff
          leaks control who disqualified

/-- Submission normalization retains the configuration and its native exit utility. -/
theorem disqualificationBase_normalization (state :
    (application setup timeouts leaks).ProtocolState) :
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
        ((reactiveNormalization timeouts leaks).state state) =
      disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks state := by
  cases state <;> rfl

/-- Bounds on an actual native readout suffice to bound its fixed-exit base utility. -/
theorem disqualificationBase_mem_Icc (lower upper : Player → ℝ)
    (state : (application setup timeouts leaks).ProtocolState)
    (lower_le : ∀ terminal, sourceReadout setup timeouts leaks state = some terminal →
      ∀ who, lower who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (le_upper : ∀ terminal, sourceReadout setup timeouts leaks state = some terminal →
      ∀ who, utility (setup.parameterOutcome parameter terminal) who ≤ upper who)
    (who : Player) :
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks state who ∈
      Set.Icc (min 0 (min (disqualifiedPayoff who) (lower who)))
        (max 0 (max (disqualifiedPayoff who) (upper who))) := by
  cases state with
  | none => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | some control =>
      by_cases disqualified : who ∈ control.execution.application.config.disqualified
      · rw [disqualificationBase_of_disqualified setup timeouts parameter utility disqualifiedPayoff
          leaks
          control who disqualified]
        exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (le_max_left _ _).trans (le_max_right _ _)⟩
      · rw [disqualificationBase_of_not_disqualified setup timeouts parameter utility
          disqualifiedPayoff leaks
          control who disqualified]
        exact disqualificationReadoutUtility_mem_Icc setup parameter utility disqualifiedPayoff
          lower upper
          _ lower_le le_upper who

end Payoff

section Outcome

variable [Fintype Player] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph)
  (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

/-- A native history's optional terminal source configuration and actual
fixed-exit payoff, including disqualifications before a terminal readout is available. -/
def readoutDisqualification
    (final : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History) :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (sourceReadout setup timeouts leaks final.state,
    disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks final.state)

end Outcome

end Vegas
