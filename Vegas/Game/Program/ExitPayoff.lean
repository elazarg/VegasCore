module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.IntendedPreservation

@[expose] public section

/-! # What a program pays if a failed player gets a fixed amount

Under exclusion a publicly defaulted player receives a fixed exit payoff, and every other player its
utility of the parameter and public outcome (`Vegas.SourceProgram.exclusionUtility`). The payoff is
read on terminal source configurations (`Vegas.exclusionTerminalUtility`), on typed readouts, zero
without one (`Vegas.exclusionReadoutUtility`), and on histories of the program
(`Vegas.programPayoff`). No intended history has a public default, so there it is the ordinary
payoff (`Vegas.SourceProgram.Setup.intended_exclusionReadoutUtility`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Payoff

variable (setup : Setup (Player := Player) (L := L)) {Parameter : Type}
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

end Payoff

end Vegas

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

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
