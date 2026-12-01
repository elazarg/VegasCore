module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.TimedDelivery
public import GameTheory.Core.Equilibrium
public import GameTheoryExtensions.Analysis.Protocol.OutcomeImplementation
public import GameTheoryExtensions.Analysis.SignalRefinement
public import GameTheory.Math.Probability.FiniteUniform
public import GameTheory.Math.Probability.ExpectationCommutation

@[expose] public section

/-! # An opaque envelope's arrival as a strategic signal

In a two-binding wager, the presence of a fixed packet at a middle clock can
reveal the first bit before the second binding. The argument concerns every
profile realizing the fair readout, including arbitrary contingent mixing.
At publication the same signal can be harmless, since successful publication
strictly dominates failure at all continuation beliefs.
-/

noncomputable section

namespace Vegas.Examples.ArrivalIncentives

open Vegas Vegas.Examples Vegas.SourceProgram Interaction
  GameTheory GameTheory.Math.Probability

/-- Either emission has the same signed payload. Only the emission clock
depends on the first binding. The packet takes one tick to arrive. -/
def visible (clock : Nat) (bit : Bool) : Bool :=
  decide ((if bit then 0 else 1) + 1 ≤ clock)

/-- The experiment's Boolean signal is the presence of a fixed envelope
in the actual timed archive operation. -/
theorem visible_eq_delivered {Player : Type}
    (app : ReactiveApplication Player) (clock : app.PublicObservation → Nat)
    (bit : Bool) (now : Nat) (record : app.TrafficRecord)
    (sent : clock record.observation = if bit then 0 else 1) :
    (!(app.deliveredPackets clock (fun (_ : Unit) _ => 1) () now [record]).isEmpty) =
      visible now bit := by
  by_cases arrivals : (if bit then 0 else 1) + 1 ≤ now
  · simp [ReactiveApplication.deliveredPackets, sent, visible, arrivals]; omega
  · simp [ReactiveApplication.deliveredPackets, sent, visible, arrivals]; omega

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

private theorem visible_zero (bit : Bool) : visible 0 bit = false := by
  cases bit <;> decide

private theorem visible_middle (bit : Bool) : visible 1 bit = bit := by
  cases bit <;> decide

private theorem cash_first_average (second : Bool) (who : Player) :
    expect (uniformLaw Bool) (fun first => bindingPayoff (first, second) who) = 100 := by
  cases second <;> cases who <;>
    norm_num [expect_eq_sum, Fintype.sum_bool, toReal_uniformDistribution_apply,
      bindingPayoff, OddsEvens.cash, OddsEvens.even]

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

/-- With the callback before either delivery, the fair profile is Nash. -/
theorem fair_nash_before_delivery :
    IsNash (bindingForm 0) (euPreference bindingPayoff) fair := by
  let _ : Finite (bindingForm 0).sig.Outcome := inferInstanceAs (Finite (Bool × Bool))
  rw [isNash_iff]
  intro who alternative
  rw [euPreference_iff _ _ _ _ (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _)]
  change expect ((bindingForm 0).play (Profile.update fair who alternative))
    (bindingPayoff · who) ≤ expect fairReadout (bindingPayoff · who)
  rw [fair_value]
  cases who with
  | false =>
    simp only [bindingForm, OddsEvens.even, OddsEvens.odd, Profile.update_same,
      Profile.update_of_ne _ _ (by decide : true ≠ false), fair, expect_bind_of_finite,
      expect_map, Function.comp_def, cash_second_average, expect_constant, le_refl]
  | true =>
    simp only [bindingForm, OddsEvens.even, OddsEvens.odd, Profile.update_same,
      Profile.update_of_ne _ _ (by decide : false ≠ true), fair, visible_zero,
      expect_bind_of_finite, expect_map, Function.comp_def]
    rw [expect_comm _ _ _ (payoffIntegrable_of_finite _ _)]
    simp only [cash_first_average, expect_constant, le_refl]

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

private theorem actionable_at_middle (profile : Profile (bindingForm 1).sig) :
    ∃ response : (bindingForm 1).sig.Strategy OddsEvens.odd,
      ∀ final ∈ ((bindingForm 1).play (Profile.update profile OddsEvens.odd response)).support,
        final.2 = !final.1 := by
  let respond : (bindingForm 1).sig.Strategy OddsEvens.odd :=
    fun received => PMF.pure (!received)
  refine ⟨respond, fun final reached => ?_⟩
  simp only [bindingForm, OddsEvens.even, OddsEvens.odd, Profile.update_same,
    Profile.update_of_ne _ _ (by decide : false ≠ true), visible_middle, respond,
    PMF.pure_map, PMF.support_bind, PMF.support_pure, Set.mem_iUnion₂, Set.mem_singleton_iff]
    at reached
  obtain ⟨bit, _, rfl⟩ := reached
  rfl

/-- At the clock between deliveries the second binder can implement the
opposite response with a policy using the delivered signal. -/
theorem no_nash_implements_fair_at_middle :
    ¬ ∃ profile : Profile (bindingForm 1).sig,
      IsNash (bindingForm 1) (euPreference bindingPayoff) profile ∧
      (bindingForm 1).play profile = fairReadout := by
  let _ : Finite (bindingForm 1).sig.Outcome := inferInstanceAs (Finite (Bool × Bool))
  have impossible := no_fair_implementation_of_opposite_response (bindingForm 1) id
    (error := 0) (by norm_num) (fun profile _ => actionable_at_middle profile)
  rintro ⟨profile, nash, exactLaw⟩
  exact impossible ⟨profile, (PMF.map_id _).trans exactLaw,
    (isNash_iff_isεNash_zero (bindingForm 1) bindingPayoff).mp nash⟩

local notation "Publication" => PublicationResult Bool

/-- Read the opener's own publication first, then the other owner's. -/
def publicationPayoff (who : Player) (result : Publication × Publication) : ℝ :=
  if who = OddsEvens.even then OddsEvens.cash result.1 result.2 who
  else OddsEvens.cash result.2 result.1 who

def publicationLaw {Signal : Type} (bit : Bool) (other : Signal → Bool → PMF Publication)
    (seen : Signal) (opening : Bool) : PMF (Publication × Publication) :=
  (other seen opening).map fun result =>
    (if opening then .success bit else .failure, result)

/-- At an authentic protected opening, every additional signal is locally
harmless. The two actions can induce wholly different peer publication
laws. The claim permits every randomized signal-dependent replacement. -/
theorem opening_optimal_with_any_visibility {Signal : Type} (signals : PMF Signal)
    (who : Player) (bit : Bool) (other : Signal → Bool → PMF Publication)
    (replacement : Signal → PMF Bool) :
    (IncentiveComparison.signalComparison signals
      (fun seen policy => policy.bind (publicationLaw bit other seen)) (PMF.pure true)
      replacement).Holds (publicationPayoff who) := by
  apply (IncentiveComparison.all_randomizedSignalComparisons_hold_iff signals
    (publicationLaw bit other) (PMF.pure true) (publicationPayoff who)).mpr _ replacement
  intro seen _ alternative
  rw [IncentiveComparison.holds_iff, PMF.pure_bind]
  cases alternative with
  | true => exact le_rfl
  | false =>
    simp only [publicationLaw, expect_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte]
    have won (result : Publication) : 74 ≤ publicationPayoff who (.success bit, result) := by
      cases who <;> cases bit <;> cases result <;>
        norm_num [publicationPayoff, OddsEvens.cash, OddsEvens.even] <;>
          split_ifs <;> norm_num
    have lost (result : Publication) : publicationPayoff who (.failure, result) = 0 := by
      cases who <;> cases result <;> simp [publicationPayoff, OddsEvens.cash, OddsEvens.even]
    rw [show (fun result => publicationPayoff who (.failure, result)) = fun _ => 0 from
      funext lost, expect_constant]
    have dominated := expect_mono (μ := other seen true)
      (f := fun _ => (0 : ℝ)) (g := fun result => publicationPayoff who (.success bit, result))
      (fun result _ => (by norm_num : (0 : ℝ) ≤ 74).trans (won result))
      (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _)
    simpa only [expect_constant] using dominated

end Vegas.Examples.ArrivalIncentives
