module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.CompilerDeposit

@[expose] public section

/-! # Uniform compiler budgets at a given payoff spread and audit coverage -/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime

/-- A cap that suffices for every source equilibrium when each player's base-payoff gain
is bounded by the given spread and its certified collection rate is the given coverage. -/
def UniformDepositCap (spread coverage cap : ℝ) : Prop :=
  ∀ {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
    {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
    {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler} {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exit : Player → ℝ}
    (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility exit)
    (intended : setup.intendedModel.BehavioralAssessment),
    setup.IntendedSequentialEquilibrium parameter utility intended →
    (∀ who, spec.observationRate who * spec.deliveryRate who = coverage) →
    (∀ (c : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
        horizon scheduler).TerminalHistory)
      (d : ((bounds.rawMenu timeouts leaks).protocol (initialDistribution setup)
        horizon scheduler).TerminalHistory) who,
      exclusionBase setup timeouts parameter utility exit leaks d.1.state who -
        exclusionBase setup timeouts parameter utility exit leaks c.1.state who ≤ spread) →
    ∃ deposit, (∀ who, deposit who ∈ Set.Icc 0 cap) ∧ spec.ImplementsAtDeposit intended deposit

/-- Funding at spread divided by positive coverage suffices on the original evidence service. -/
theorem uniformDepositCap_of_div_le {spread coverage cap : ℝ} (nonnegative : 0 ≤ spread)
    (positive : 0 < coverage) (enough : spread / coverage ≤ cap) :
    UniformDepositCap spread coverage cap := by
  intro Player dec finite L types setup timeouts leaks bounds horizon scheduler Parameter
    parameter utility exit spec intended equilibrium rates gap
  let spec' : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility exit :=
    { spec with
      game := { spec.game with deposit := fun _ => spread / coverage }
      deposit_nonnegative := fun _ => div_nonneg nonnegative positive.le
      funded := fun c d who => (gap c d who).trans_eq
        (by rw [rates, mul_div_cancel₀ _ positive.ne']) }
  obtain ⟨compiled⟩ := intended_raw_sequentialEquilibrium_preserved spec' intended equilibrium
  exact ⟨spec'.game.deposit, fun _ => ⟨div_nonneg nonnegative positive.le, enough⟩,
    compiled.implementsAtDeposit⟩

end Vegas
