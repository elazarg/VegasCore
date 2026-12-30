module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AbstractPreservation

@[expose] public section

/-! # What a program pays if a failed player gets a fixed amount

A disqualified player receives a fixed utility, and every other player its
utility of the parameter and public outcome (`Vegas.SourceProgram.disqualificationUtility`). The
payoff is read on terminal source configurations (`Vegas.disqualificationTerminalUtility`), on
terminal configurations, zero without one (`Vegas.disqualificationConfigUtility`), and on histories
of the program (`Vegas.programPayoff`). No abstract history has a disqualification, so there it is
the ordinary payoff (`Vegas.SourceProgram.Setup.abstract_disqualificationConfigUtility`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Payoff

variable (setup : Setup (Player := Player) (L := L)) {Parameter : Type}
  (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

/-- The payoff of a terminal source configuration: disqualification fixes the
declared disqualification utility; active players retain their ordinary valuation. -/
def disqualificationTerminalUtility (terminal : Config Player L setup.program.terminalCtx)
    (who : Player) : ℝ :=
  disqualificationUtility setup.program disqualifiedPayoff utility
    (setup.parameterOutcome parameter terminal)
    who

/-- The payoff with disqualification of a terminal configuration, zero without one. -/
def disqualificationConfigUtility (read : Option (Config Player L setup.program.terminalCtx))
    (who : Player) : ℝ :=
  read.elim 0 fun terminal =>
    disqualificationTerminalUtility setup parameter utility disqualifiedPayoff terminal who

variable {setup} in
/-- What a history of the program pays when it is over. A player that has failed has its
disqualification payoff. -/
abbrev programPayoff {omits : Bool} (who : Player) (final : (setup.offeredProtocol omits).History) :
    ℝ :=
  disqualificationConfigUtility setup parameter utility disqualifiedPayoff
    (setup.terminalConfig? final.state)
    who

/-- The full source configuration of a history of the program, and its payoffs. -/
def programConfigAndPayoffs {omits : Bool} (final : (setup.offeredProtocol omits).History) :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (setup.terminalConfig? final.state,
    fun who => programPayoff parameter utility disqualifiedPayoff who final)

/-- A disqualified player receives exactly its declared disqualification utility. -/
theorem disqualificationTerminalUtility_of_disqualified
    {terminal : Config Player L setup.program.terminalCtx}
    {who : Player}
    (disqualified : who ∈ terminal.disqualified) :
    disqualificationTerminalUtility setup parameter utility disqualifiedPayoff terminal who =
      disqualifiedPayoff who :=
  disqualificationUtility_of_disqualified setup.program disqualifiedPayoff utility disqualified

/-- An active player retains the ordinary utility of the complete public result. -/
theorem disqualificationTerminalUtility_of_not_disqualified
    {terminal : Config Player L setup.program.terminalCtx}
    {who : Player}
    (active : who ∉ terminal.disqualified) :
    disqualificationTerminalUtility setup parameter utility disqualifiedPayoff terminal who =
      utility (setup.parameterOutcome parameter terminal) who :=
  disqualificationUtility_of_not_disqualified setup.program disqualifiedPayoff utility active

/-- Bounds on the actual terminal configuration and disqualification utility bound its utility; an
absent terminal configuration pays zero and requires no ordinary-utility bound. -/
theorem disqualificationConfigUtility_mem_Icc (lower upper : Player → ℝ)
    (read : Option (Config Player L setup.program.terminalCtx))
    (lower_le : ∀ terminal, read = some terminal →
      ∀ who, lower who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (le_upper : ∀ terminal, read = some terminal →
      ∀ who, utility (setup.parameterOutcome parameter terminal) who ≤ upper who)
    (who : Player) :
    disqualificationConfigUtility setup parameter utility disqualifiedPayoff read who ∈
      Set.Icc (min 0 (min (disqualifiedPayoff who) (lower who)))
        (max 0 (max (disqualifiedPayoff who) (upper who))) := by
  cases read with
  | none => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | some terminal =>
      change disqualificationUtility setup.program disqualifiedPayoff utility
        (setup.parameterOutcome parameter terminal) who ∈ _
      unfold disqualificationUtility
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

/-- On every abstract history the disqualification utility agrees with the ordinary payoff,
because it disqualifies nobody. -/
theorem abstract_disqualificationConfigUtility (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ) (history : setup.abstractProtocol.History) (who : Player) :
    disqualificationConfigUtility setup parameter utility disqualifiedPayoff
        (setup.terminalConfig? history.state) who =
      (setup.terminalConfig? history.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who) := by
  cases read : setup.terminalConfig? history.state with
  | none => rfl
  | some terminal =>
      exact disqualificationTerminalUtility_of_not_disqualified setup parameter utility
        disqualifiedPayoff
        (setup.not_disqualified_of_regularState
          (setup.regularState_trace wellFormed history.trace) who read)

end Vegas.SourceProgram.Setup
