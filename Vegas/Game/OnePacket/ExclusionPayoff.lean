module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedPreservation
public import Vegas.Game.RevealServicePayoffs
public import Vegas.Pending.ReactiveOnePacketMenu

@[expose] public section

/-! # The exclusion payoff on the supplied runtime

Under exclusion a publicly defaulted player receives a fixed exit
payoff, and every other player its utility of the parameter and public outcome
(`Vegas.SourceProgram.exclusionUtility`). The same payoff is read on terminal
source configurations (`Vegas.exclusionTerminalUtility`), on typed readouts, zero
without one (`Vegas.exclusionReadoutUtility`), and on native protocol states of
the supplied runtime (`Vegas.exclusionBase`). Public default fixes the native
payoff even when the service horizon ends without a terminal readout. The
readout version is the utility on the outcome type shared by the intended game
(`Vegas.SourceProgram.Setup.protocolReadout`) and the runtime
(`Vegas.sourceReadout`).

Bounds on an actual readout bound the native payoff
(`Vegas.exclusionBase_mem_Icc`). No intended history has a public default, so there the
payoff under exclusion is the ordinary one
(`Vegas.SourceProgram.Setup.intended_exclusionReadoutUtility`).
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
  (excludedPayoff : Player → ℝ)

/-- The payoff of a terminal source configuration: public default fixes the
declared exit payoff; active players retain their ordinary valuation. -/
def exclusionTerminalUtility (terminal : Config Player L setup.program.terminalCtx)
    (who : Player) : ℝ :=
  exclusionUtility setup.program excludedPayoff utility (setup.parameterOutcome parameter terminal)
    who

/-- The payoff under exclusion of a typed readout, zero without one. -/
def exclusionReadoutUtility (readout : Option (Config Player L setup.program.terminalCtx))
    (who : Player) : ℝ :=
  readout.elim 0 fun terminal =>
    exclusionTerminalUtility setup parameter utility excludedPayoff terminal who

variable {setup} in
/-- What a history of the program pays when it is over. A player that has failed has its exit
payoff. -/
abbrev programPayoff {omits : Bool} (who : Player) (final : (setup.offeredProtocol omits).History) :
    ℝ :=
  exclusionReadoutUtility setup parameter utility excludedPayoff (setup.protocolReadout final.state)
    who

/-- The full source configuration of a history of the program, and its payoffs. -/
def programReadoutExclusion {omits : Bool} (final : (setup.offeredProtocol omits).History) :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (setup.protocolReadout final.state,
    fun who => programPayoff parameter utility excludedPayoff who final)

/-- A publicly defaulted player receives exactly its declared exit payoff. -/
theorem exclusionTerminalUtility_of_defaulted
    {terminal : Config Player L setup.program.terminalCtx}
    {who : Player}
    (defaulted : who ∈ terminal.defaulted) :
    exclusionTerminalUtility setup parameter utility excludedPayoff terminal who =
      excludedPayoff who :=
  exclusionUtility_of_defaulted setup.program excludedPayoff utility defaulted

/-- An active player retains the ordinary utility of the complete public result. -/
theorem exclusionTerminalUtility_of_not_defaulted
    {terminal : Config Player L setup.program.terminalCtx}
    {who : Player}
    (active : who ∉ terminal.defaulted) :
    exclusionTerminalUtility setup parameter utility excludedPayoff terminal who =
      utility (setup.parameterOutcome parameter terminal) who :=
  exclusionUtility_of_not_defaulted setup.program excludedPayoff utility active

/-- Bounds on the actual readout and exit payoff bound its utility; an absent
readout pays zero and requires no ordinary-utility bound. -/
theorem exclusionReadoutUtility_mem_Icc (lower upper : Player → ℝ)
    (readout : Option (Config Player L setup.program.terminalCtx))
    (lower_le : ∀ terminal, readout = some terminal →
      ∀ who, lower who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (le_upper : ∀ terminal, readout = some terminal →
      ∀ who, utility (setup.parameterOutcome parameter terminal) who ≤ upper who)
    (who : Player) :
    exclusionReadoutUtility setup parameter utility excludedPayoff readout who ∈
      Set.Icc (min 0 (min (excludedPayoff who) (lower who)))
        (max 0 (max (excludedPayoff who) (upper who))) := by
  cases readout with
  | none => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | some terminal =>
      change exclusionUtility setup.program excludedPayoff utility
        (setup.parameterOutcome parameter terminal) who ∈ _
      unfold exclusionUtility
      split
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (le_max_left _ _).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (lower_le _ rfl who)),
          (le_upper _ rfl who).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

variable (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- Public default fixes the native exit payoff immediately. Active players
receive their terminal readout utility, or zero while no readout is available. -/
def exclusionBase : (application setup timeouts leaks).ProtocolState → Player → ℝ
  | none, _ => 0
  | some control, who =>
      if who ∈ control.execution.application.config.defaulted then excludedPayoff who
      else exclusionReadoutUtility setup parameter utility excludedPayoff
        (sourceReadout setup timeouts leaks (some control)) who

/-- Public default fixes exit utility without a source-completion premise. -/
theorem exclusionBase_of_defaulted
    (control : (application setup timeouts leaks).Control)
    (who : Player) (defaulted : who ∈ control.execution.application.config.defaulted) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks (some control) who =
      excludedPayoff who := by
  simp only [exclusionBase, defaulted, ite_true]

/-- Active players use the utility of the actual terminal source readout. -/
theorem exclusionBase_of_not_defaulted
    (control : (application setup timeouts leaks).Control)
    (who : Player) (active : who ∉ control.execution.application.config.defaulted) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks (some control) who =
      exclusionReadoutUtility setup parameter utility excludedPayoff
        (sourceReadout setup timeouts leaks (some control)) who := by
  simp only [exclusionBase, active, ite_false]

/-- A successful full readout makes native and source exit utility agree. -/
theorem exclusionBase_eq_readout_of_readout
    (state : (application setup timeouts leaks).ProtocolState)
    (terminal : Config Player L setup.program.terminalCtx)
    (read : sourceReadout setup timeouts leaks state = some terminal) (who : Player) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks state who =
      exclusionReadoutUtility setup parameter utility excludedPayoff
        (sourceReadout setup timeouts leaks state) who := by
  cases state with
  | none => cases read
  | some control =>
      by_cases defaulted : who ∈ control.execution.application.config.defaulted
      · rw [exclusionBase_of_defaulted setup timeouts parameter utility excludedPayoff leaks
          control who defaulted, read]
        symm
        apply exclusionTerminalUtility_of_defaulted
        change who ∈ terminal.defaults.defaulted
        rw [serviceSourceReadout_defaults setup setup.informationDependencies timeouts.duration
          leaks control
          terminal read]
        exact defaulted
      · exact exclusionBase_of_not_defaulted setup timeouts parameter utility excludedPayoff
          leaks control who defaulted

/-- Submission normalization retains the configuration and its native exit utility. -/
theorem exclusionBase_normalization (state : (application setup timeouts leaks).ProtocolState) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks
        (((reactiveNormalization timeouts) leaks).state state) =
      exclusionBase setup timeouts parameter utility excludedPayoff leaks state := by
  cases state <;> rfl

/-- Bounds on an actual native readout suffice to bound its fixed-exit base utility. -/
theorem exclusionBase_mem_Icc (lower upper : Player → ℝ)
    (state : (application setup timeouts leaks).ProtocolState)
    (lower_le : ∀ terminal, sourceReadout setup timeouts leaks state = some terminal →
      ∀ who, lower who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (le_upper : ∀ terminal, sourceReadout setup timeouts leaks state = some terminal →
      ∀ who, utility (setup.parameterOutcome parameter terminal) who ≤ upper who)
    (who : Player) :
    exclusionBase setup timeouts parameter utility excludedPayoff leaks state who ∈
      Set.Icc (min 0 (min (excludedPayoff who) (lower who)))
        (max 0 (max (excludedPayoff who) (upper who))) := by
  cases state with
  | none => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | some control =>
      by_cases defaulted : who ∈ control.execution.application.config.defaulted
      · rw [exclusionBase_of_defaulted setup timeouts parameter utility excludedPayoff leaks
          control who defaulted]
        exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (le_max_left _ _).trans (le_max_right _ _)⟩
      · rw [exclusionBase_of_not_defaulted setup timeouts parameter utility excludedPayoff leaks
          control who defaulted]
        exact exclusionReadoutUtility_mem_Icc setup parameter utility excludedPayoff lower upper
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
  (excludedPayoff : Player → ℝ)

/-- A native history's optional terminal source configuration and actual
fixed-exit payoff, including defaults before a terminal readout is available. -/
def readoutExclusion
    (final : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History) :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (sourceReadout setup timeouts leaks final.state,
    exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state)

end Outcome

end Vegas

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)

/-- On every intended history the exit utility agrees with the ordinary payoff,
because no player publicly defaults. -/
theorem intended_exclusionReadoutUtility (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) (history : setup.intendedProtocol.History) (who : Player) :
    exclusionReadoutUtility setup parameter utility excludedPayoff
        (setup.protocolReadout history.state) who =
      (setup.protocolReadout history.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who) := by
  cases read : setup.protocolReadout history.state with
  | none => rfl
  | some terminal =>
      exact exclusionTerminalUtility_of_not_defaulted setup parameter utility excludedPayoff
        (setup.not_defaulted_of_intendedState
          (setup.intendedState_trace wellFormed history.trace) who read)

end Vegas.SourceProgram.Setup
