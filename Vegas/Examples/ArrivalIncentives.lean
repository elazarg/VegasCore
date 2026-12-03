module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMessageReadout
public import Vegas.Examples.OddsEvens.Setup
public import Vegas.Pending.CountReportObservation
public import GameTheory.Core.Equilibrium
public import GameTheoryExtensions.Analysis.Protocol.OutcomeImplementation
public import GameTheory.Math.Probability.FiniteUniform
public import GameTheory.Math.Probability.ExpectationCommutation

@[expose] public section

/-! # An opaque envelope's arrival as a strategic signal

In a two-binding wager, the presence of a fixed packet at a middle clock can
reveal the first bit before the second binding. The argument concerns every
profile realizing the fair readout, including arbitrary contingent mixing.
The quantitative bound relates prediction advantage to Nash error, distance
from the fair readout, and the increase in expected fees.
-/

noncomputable section

namespace Vegas.Examples.ArrivalIncentives

open Vegas Vegas.Examples Vegas.SourceProgram Interaction
  GameTheory GameTheory.Math.Probability

/-- Either emission has the same signed payload. Only the emission clock
depends on the first binding. The packet takes one tick to arrive. -/
def visible (clock : Nat) (bit : Bool) : Bool :=
  decide ((if bit then 0 else 1) + 1 ≤ clock)

abbrev Player := OddsEvens.Player

/-- The first binding has no signal. The second binding can use any
randomized response as a function of packet presence. -/
abbrev bindingForm (clock : Nat) : GameForm Player where
  sig := { Strategy := fun _ => Bool → PMF Bool, Outcome := Bool × Bool }
  play profile := (profile OddsEvens.even false).bind fun bit =>
    (profile OddsEvens.odd (visible clock bit)).map fun guess => (bit, guess)

def bindingPayoff (result : Bool × Bool) (who : Player) : ℝ :=
  OddsEvens.cash (.success result.1) (.success result.2) who

def fair (player : Player) : (bindingForm 0).sig.Strategy player :=
  fun _ => uniformLaw Bool

/-- The two independent submitted bits are the fair typed readout. -/
def fairReadout : PMF (Bool × Bool) := (bindingForm 0).play fair

private theorem cash_second_average (first : Bool) (who : Player) :
    expect (uniformLaw Bool) (fun second => bindingPayoff (first, second) who) = 100 := by
  cases first <;> cases who <;>
    norm_num [expect_eq_sum, Fintype.sum_bool, toReal_uniformDistribution_apply,
      bindingPayoff, OddsEvens.cash, OddsEvens.even]

theorem fair_value (who : Player) :
    expect fairReadout (bindingPayoff · who) = 100 := by
  simp only [fairReadout, fair, expect_bind_of_finite, expect_map,
    Function.comp_def, cash_second_average, expect_constant]

private theorem odd_value (law : PMF (Bool × Bool)) :
    expect law (bindingPayoff · OddsEvens.odd) =
      74 + 52 * (law.toOuterMeasure {bits | bits.1 ≠ bits.2}).toReal := by
  classical
  have amounts : (bindingPayoff · OddsEvens.odd) = fun bits : Bool × Bool =>
      (74 : ℝ) + 52 * (if bits ∈ ({bits | bits.1 ≠ bits.2} : Set (Bool × Bool)) then 1 else 0) := by
    funext ⟨first, second⟩
    cases first <;> cases second <;>
      norm_num [bindingPayoff, OddsEvens.cash, OddsEvens.odd, OddsEvens.even]
  rw [amounts, expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _),
    expect_constant, expect_const_mul]
  apply congrArg (fun p : ℝ => 74 + 52 * p)
  rw [← expect_indicator law {bits | bits.1 ≠ bits.2}]
  apply congrArg (expect law)
  funext bits
  by_cases unequal : bits.1 ≠ bits.2 <;> simp [unequal]

/-- A legal response with a predictive advantage forces a tradeoff between Nash
error, distance from the fair wager law, and the increase in expected fees.
Each term is evaluated against the same prescribed profile. -/
theorem prediction_advantage_bound
    (target : GameForm Player) [Finite target.sig.Outcome]
    (read : target.sig.Outcome → Bool × Bool) (fee : target.sig.Outcome → Player → ℝ)
    (profile : Profile target.sig) (response : target.sig.Strategy OddsEvens.odd)
    {error distance advantage extraFee : ℝ}
    (nash : IsεNash target (fun result who => bindingPayoff (read result) who - fee result who)
      error profile)
    (close : PMF.WithinTV distance ((target.play profile).map read) fairReadout)
    (predicts : 1 / 2 + advantage ≤ (((target.play
      (Profile.update profile OddsEvens.odd response)).map read).toOuterMeasure
        {bits | bits.1 ≠ bits.2}).toReal)
    (cost : expect (target.play (Profile.update profile OddsEvens.odd response))
        (fee · OddsEvens.odd)
      - expect (target.play profile) (fee · OddsEvens.odd) ≤ extraFee) :
    52 * advantage ≤ error + 52 * distance + extraFee := by
  have compared := target.deviation_readout_gain_le read bindingPayoff fee fairReadout profile
    OddsEvens.odd response 74 52 nash close (by
      rintro ⟨x, y⟩ _
      cases x <;> cases y <;>
        norm_num [bindingPayoff, OddsEvens.cash, OddsEvens.odd, OddsEvens.even])
    (fun law _ => ⟨payoffIntegrable_of_finite law _, payoffIntegrable_of_finite law _⟩)
  dsimp only at compared
  rw [fair_value, odd_value] at compared
  linarith

/-- In any target where a fair readout leaves a legal policy that binds to
the opposite of the rival's bit, every fair implementation has a deviation
gain of 26. Action carriers and histories can vary across such targets. -/
theorem no_fair_implementation_of_opposite_response (target : GameForm Player)
    [Finite target.sig.Outcome] (readout : target.sig.Outcome → Bool × Bool) {error : ℝ}
    (small : error < 26)
    (opposite : ∀ profile, (target.play profile).map readout = fairReadout →
      ∃ response : target.sig.Strategy OddsEvens.odd,
        ∀ final ∈ (target.play (Profile.update profile OddsEvens.odd response)).support,
          (readout final).2 = !(readout final).1) :
    ¬ ∃ profile, (target.play profile).map readout = fairReadout ∧
      IsεNash target (fun final => bindingPayoff (readout final)) error profile := by
  apply target.no_nash_implementation_of_deviation readout fairReadout bindingPayoff error
  intro profile exactLaw
  obtain ⟨response, wins⟩ := opposite profile exactLaw
  refine ⟨OddsEvens.odd, response, ?_⟩
  have paid (bit : Bool) : bindingPayoff (bit, !bit) OddsEvens.odd = 126 := by
    cases bit <;> norm_num [bindingPayoff, OddsEvens.cash, OddsEvens.odd, OddsEvens.even]
  let execution := target.play (Profile.update profile OddsEvens.odd response)
  have payoff : expect (execution.map readout) (bindingPayoff · OddsEvens.odd) = 126 := by
    rw [expect_map, ← expect_constant execution 126]
    apply expect_congr_on_support
    intro final supported
    have guess := wins final supported
    rcases view : readout final with ⟨first, second⟩
    simp only [view] at guess
    change bindingPayoff (readout final) OddsEvens.odd = 126
    simpa only [view, guess] using paid first
  change expect fairReadout (bindingPayoff · OddsEvens.odd) + error <
    expect (execution.map readout) (bindingPayoff · OddsEvens.odd)
  rw [fair_value, payoff]
  linarith

local notation "Publication" => PublicationResult Bool

end Vegas.Examples.ArrivalIncentives
