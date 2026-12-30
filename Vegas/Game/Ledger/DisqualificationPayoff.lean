module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.DisqualificationUtility
public import Vegas.Game.Ledger.Payoffs
public import Vegas.Ledger.Audit.OnePacketMenu

@[expose] public section

/-! # The disqualification payoff on the supplied ledger

The payoff of a program in which a failed player gets a fixed amount
(`Vegas.disqualificationConfigUtility`) is read here on ledger protocol states of the supplied
ledger (`Vegas.disqualificationBase`). Disqualification fixes the ledger payoff even when the
horizon ends without a terminal configuration. Both sides share the terminal configuration of the
program (`Vegas.SourceProgram.Setup.terminalConfig?`, `Vegas.sourceConfig?`).

Bounds on an actual terminal configuration bound the ledger payoff
(`Vegas.disqualificationBase_mem_Icc`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Payoff

variable (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph) {Parameter : Type}
  (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

variable (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))

/-- Disqualification fixes the payoff on the ledger immediately. Active players
receive the utility of their terminal configuration, or zero while no terminal configuration is
available.
-/
def disqualificationBase : (application setup deadlines leaks).ProtocolState → Player → ℝ
  | none, _ => 0
  | some control, who =>
      if who ∈ control.execution.application.config.disqualified then disqualifiedPayoff who
      else disqualificationConfigUtility setup parameter utility disqualifiedPayoff
        (sourceConfig? setup deadlines leaks (some control)) who

/-- Disqualification fixes the payoff without a source-completion premise. -/
theorem disqualificationBase_of_disqualified
    (control : (application setup deadlines leaks).Control)
    (who : Player) (disqualified : who ∈ control.execution.application.config.disqualified) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks (some control)
      who =
      disqualifiedPayoff who := by
  simp only [disqualificationBase, disqualified, ite_true]

/-- Active players use the utility of the actual terminal configuration. -/
theorem disqualificationBase_of_not_disqualified
    (control : (application setup deadlines leaks).Control)
    (who : Player) (active : who ∉ control.execution.application.config.disqualified) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks (some control)
      who =
      disqualificationConfigUtility setup parameter utility disqualifiedPayoff
        (sourceConfig? setup deadlines leaks (some control)) who := by
  simp only [disqualificationBase, active, ite_false]

/-- A successful terminal configuration makes ledger and source disqualification utility agree. -/
theorem disqualificationBase_eq_of_sourceConfig
    (state : (application setup deadlines leaks).ProtocolState)
    (terminal : Config Player L setup.program.terminalCtx)
    (read : sourceConfig? setup deadlines leaks state = some terminal) (who : Player) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks state who =
      disqualificationConfigUtility setup parameter utility disqualifiedPayoff
        (sourceConfig? setup deadlines leaks state) who := by
  cases state with
  | none => cases read
  | some control =>
      by_cases disqualified : who ∈ control.execution.application.config.disqualified
      · rw [disqualificationBase_of_disqualified setup deadlines parameter utility
          disqualifiedPayoff leaks
          control who disqualified, read]
        symm
        apply disqualificationTerminalUtility_of_disqualified
        change who ∈ terminal.disqualifications.disqualified
        rw [ledgerSourceConfig?_disqualifications setup setup.programOrderDependencies
          deadlines.duration
          leaks control
          terminal read]
        exact disqualified
      · exact disqualificationBase_of_not_disqualified setup deadlines parameter utility
          disqualifiedPayoff
          leaks control who disqualified

/-- Submission normalization retains the configuration and its ledger disqualification utility. -/
theorem disqualificationBase_normalization (state :
    (application setup deadlines leaks).ProtocolState) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
        ((reactiveNormalization deadlines leaks).state state) =
      disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks state := by
  cases state <;> rfl

/-- Bounds on an actual terminal configuration of the ledger suffice to bound its base utility. -/
theorem disqualificationBase_mem_Icc (lower upper : Player → ℝ)
    (state : (application setup deadlines leaks).ProtocolState)
    (lower_le : ∀ terminal, sourceConfig? setup deadlines leaks state = some terminal →
      ∀ who, lower who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (le_upper : ∀ terminal, sourceConfig? setup deadlines leaks state = some terminal →
      ∀ who, utility (setup.parameterOutcome parameter terminal) who ≤ upper who)
    (who : Player) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks state who ∈
      Set.Icc (min 0 (min (disqualifiedPayoff who) (lower who)))
        (max 0 (max (disqualifiedPayoff who) (upper who))) := by
  cases state with
  | none => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | some control =>
      by_cases disqualified : who ∈ control.execution.application.config.disqualified
      · rw [disqualificationBase_of_disqualified setup deadlines parameter utility
          disqualifiedPayoff leaks
          control who disqualified]
        exact ⟨(min_le_right _ _).trans (min_le_left _ _),
          (le_max_left _ _).trans (le_max_right _ _)⟩
      · rw [disqualificationBase_of_not_disqualified setup deadlines parameter utility
          disqualifiedPayoff leaks
          control who disqualified]
        exact disqualificationConfigUtility_mem_Icc setup parameter utility disqualifiedPayoff
          lower upper
          _ lower_le le_upper who

end Payoff

section Outcome

variable [Fintype Player] (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
  (bounds : MessageBounds setup.programOrderGraph)
  (initial : PMF (application setup deadlines leaks).State) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

/-- A ledger history's optional terminal source configuration and actual
fixed disqualification utility, including disqualifications before a terminal configuration is
available.
-/
def ledgerConfigAndPayoffs
    (final : ((bounds.onePacketMenu deadlines leaks).protocol initial horizon
      builder).History) :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (sourceConfig? setup deadlines leaks final.state,
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks final.state)

end Outcome

end Vegas
