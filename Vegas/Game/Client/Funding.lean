module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Specification

@[expose] public section

/-! # Funding a certified client specification

Observation rates are declared lower bounds and may be negative. Clamping that
bound to zero preserves coverage and makes deposit monotonicity unconditional.
Translating both ordinary and disqualification utilities preserves terminal payoff
differences and the certified deposit.
-/

noncomputable section

namespace Vegas.ClientSpec

open SourceProgram Interaction Ledger GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

/-- Any pointwise larger deposit gives another certified specification for the
same source, ledger and evidence collector. No sign assumption on the old observation-rate
lower bound is needed. The resulting completion may differ off path. -/
def withDeposit (spec : ClientSpec setup deadlines leaks bounds horizon builder
    parameter utility disqualifiedPayoff) (deposit : Player → ℝ)
    (larger : ∀ who, spec.game.deposit who ≤ deposit who) :
    ClientSpec setup deadlines leaks bounds horizon builder
      parameter utility disqualifiedPayoff where
  __ := spec
  game := { spec.game with deposit := deposit }
  observationRate := fun who => max 0 (spec.observationRate who)
  coverage := by
    intro actual who witnessed
    obtain ⟨observed, delivered⟩ := spec.coverage actual who witnessed
    exact ⟨max_le ENNReal.toReal_nonneg observed, delivered⟩
  deposit_nonnegative := fun who => (spec.deposit_nonnegative who).trans (larger who)
  funded := by
    intro compliant deviating who
    refine (spec.funded compliant deviating who).trans ?_
    calc
      spec.observationRate who * spec.deliveryRate who * spec.game.deposit who ≤
          max 0 (spec.observationRate who) * spec.deliveryRate who * spec.game.deposit who :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (spec.delivery_nonnegative who))
          (spec.deposit_nonnegative who)
      _ ≤ max 0 (spec.observationRate who) * spec.deliveryRate who * deposit who :=
        mul_le_mul_of_nonneg_left (larger who)
          (mul_nonneg (le_max_left _ _) (spec.delivery_nonnegative who))

omit [Fintype Player] in
/-- An interval for the ordinary payoffs of terminal configurations gives a sufficient bound on
the base-payoff gain after accounting for disqualification and unfinished play. -/
theorem basePayoffGap_le_of_payoffBounds
    (lower upper : Player → ℝ)
    (bounded : ∀ (source : Config Player L setup.program.terminalCtx) who,
      lower who ≤ utility (setup.parameterOutcome parameter source) who ∧
        utility (setup.parameterOutcome parameter source) who ≤ upper who)
    (compliant deviating : (application setup deadlines leaks).ProtocolState) (who : Player) :
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks deviating who -
      disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks compliant who
      ≤ max 0 (max (disqualifiedPayoff who) (upper who)) -
        min 0 (min (disqualifiedPayoff who) (lower who)) := by
  have boundsAt (state : (application setup deadlines leaks).ProtocolState) :=
    disqualificationBase_mem_Icc setup deadlines parameter utility disqualifiedPayoff leaks lower
      upper
      state (fun source _ i => (bounded source i).1) (fun source _ i => (bounded source i).2) who
  exact sub_le_sub (boundsAt deviating).2 (boundsAt compliant).1

omit [Fintype Player] in
/-- Adding a player-specific constant to ordinary and disqualification utilities adds the
same constant to the base payoff of every legal terminal history. -/
theorem terminal_base_add_constant
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder)
    (constant : Player → ℝ)
    (menu : (application setup deadlines leaks).ResponseMenu)
    (history : (menu.protocol (initialDistribution setup) horizon builder).History)
    (terminal : (menu.protocol (initialDistribution setup) horizon builder).terminal
      history.state) (who : Player) :
    disqualificationBase setup deadlines parameter (fun outcome i => utility outcome i + constant i)
      (fun i => disqualifiedPayoff i + constant i) leaks history.state who =
    disqualificationBase setup deadlines parameter utility disqualifiedPayoff
      leaks history.state who +
      constant who := by
  cases state : history.state with
  | none =>
      rw [state] at terminal
      exact False.elim terminal
  | some control =>
      have trace := menu.toRawTrace (initialDistribution setup) horizon builder history.trace
      rw [state] at trace terminal
      obtain ⟨source, read⟩ := ledgerSourceConfig?_exists_of_terminal setup
        setup.programOrderDependencies deadlines.duration leaks control
        (completes control trace terminal)
      change sourceConfig? setup deadlines leaks (some control) = some source at read
      rw [disqualificationBase_eq_of_sourceConfig setup deadlines parameter
        (fun outcome i => utility outcome i + constant i)
        (fun i => disqualifiedPayoff i + constant i) leaks _ _ read who,
        disqualificationBase_eq_of_sourceConfig setup deadlines parameter utility
          disqualifiedPayoff
          leaks _ _ read who, read]
      simp only [disqualificationConfigUtility, Option.elim_some, disqualificationTerminalUtility,
        disqualificationUtility]
      split <;> rfl

/-- A change of utility origin preserves the certified deposit and audit.
The ordinary utility and fixed disqualification utility receive the same shift, so their
differences across terminal histories are preserved. -/
def addUtilityConstant
    (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter utility
      disqualifiedPayoff) (constant : Player → ℝ) :
    ClientSpec setup deadlines leaks bounds horizon builder parameter
      (fun outcome who => utility outcome who + constant who)
      (fun who => disqualifiedPayoff who + constant who) :=
  { spec with
    game := ⟨spec.game.evidenceCollector, spec.game.deposit⟩
    disqualifiedPayoff_le := fun history source read who =>
      add_le_add_left (spec.disqualifiedPayoff_le history source read who) _
    funded := by
      intro compliant deviating who
      rw [terminal_base_add_constant (parameter := parameter) (utility := utility)
          (disqualifiedPayoff := disqualifiedPayoff) spec.completes constant _ deviating.1
            deviating.2 who,
        terminal_base_add_constant (parameter := parameter) (utility := utility)
          (disqualifiedPayoff := disqualifiedPayoff) spec.completes constant _ compliant.1
            compliant.2 who,
        add_sub_add_right_eq_sub]
      exact spec.funded compliant deviating who }

end Vegas.ClientSpec
